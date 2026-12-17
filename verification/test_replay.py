"""Test verification and failure paths with synthetic objects. Never launch Lean."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay as r


class SmallProject(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.project = self.out / "source"
        for folder in ("source/Maths", "objects", "logs", "records", "staging"):
            (self.out / folder).mkdir(parents=True)
        self.data = self.project / "data"
        self.data.write_bytes(b"certificate\n")
        self.graph = {}
        for name, deps in {"A": [], "B": ["A"], "C": ["A"], "D": ["B", "C"]}.items():
            module = "Maths." + name
            p = self.project / r.rel(module)
            p.write_bytes(name.encode())
            inputs = {"../data": r.sha(self.data)} if name == "A" else {}
            self.graph[module] = dict(src=r.sha(p), inputs=inputs, imports=["Maths." + k for k in deps])
        self.runner = r.Replay(self.project, self.out, self.graph, ["compiler", "checker"], [], {})
        self.calls = []

    def fake(self, args, cwd, env, stream):
        self.calls.append(args)
        self.assertEqual(env["LEAN_NUM_THREADS"], "1")
        self.assertEqual(env["LEAN_PATH"], str(self.runner.lib))
        if args[0] == "compiler":
            self.assertEqual(args[1:4], ["-DautoImplicit=false", "-DwarningAsError=true", "-o"])
            self.assertEqual(cwd, self.project)
            args[4].write_bytes((cwd / args[5]).read_bytes() * 10)
        else:
            self.assertEqual(args[:2], ["checker", "-v"])
            self.assertEqual(cwd, self.runner.lib)
            self.assertTrue((cwd / r.rel(args[2], ".olean")).is_file())
            stream.write(("replaying " + args[2] + "\n").encode())

    def build(self, budget=100, run=None):
        with patch.object(r, "invoke", run or self.fake), patch.object(r, "available", return_value=None), \
                redirect_stdout(StringIO()):
            return self.runner.build(1, budget * r.GIB)

    def test_complete_and_resume(self):
        done = self.build()
        self.assertEqual(len(self.calls), 8)
        self.assertEqual({c[2] for c in self.calls if c[0] == "checker"}, self.graph.keys())
        self.assertEqual(r.estimate(self.runner.closure["Maths.D"], done), 15 * r.GIB + 30)
        self.assertEqual(self.build(), done)
        self.assertEqual(len(self.calls), 8)

    def test_low_budget_stops_before_launch(self):
        with self.assertRaisesRegex(RuntimeError, "Blocked"):
            self.build(14)
        self.assertFalse(self.calls)

    def test_no_new_output_cannot_reuse_stale_object(self):
        self.runner.files("Maths.A")[0].parent.mkdir()
        self.runner.files("Maths.A")[0].write_bytes(b"old")
        with self.assertRaisesRegex(ValueError, "single new object"):
            self.build(run=lambda *args: None)

    def test_checker_failure_has_no_receipt_and_can_resume(self):
        def fail(args, *rest):
            if args[0] == "checker":
                raise RuntimeError("checker failed")
            self.fake(args, *rest)
        with self.assertRaisesRegex(RuntimeError, "checker failed"):
            self.build(run=fail)
        self.assertFalse(self.runner.files("Maths.A")[2].exists())
        self.assertEqual(len(self.build()), 4)

    def test_source_change(self):
        (self.project / r.rel("Maths.A")).write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "Source changed"):
            self.build()

    def test_input_change(self):
        self.build()
        self.data.write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "Input changed"):
            self.runner.verify(True)

    def test_escape_checkout(self):
        with self.assertRaisesRegex(ValueError, "Invalid input"):
            r.inside(self.project, Path(__file__).resolve())

    def test_bad_object(self):
        self.build()
        self.runner.files("Maths.B")[0].write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "Receipt mismatch"):
            self.build()

    def test_unexpected_sidecar(self):
        self.build()
        (self.runner.lib / "Maths/B.olean.private").write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "Unexpected object"):
            self.runner.verify(False)

    def test_missing_receipt(self):
        self.build()
        self.runner.files("Maths.A")[2].unlink()
        with self.assertRaisesRegex(ValueError, "Missing receipt"):
            self.runner.verify(True)
        with self.assertRaisesRegex(ValueError, "Missing import"):
            self.runner.verify(False)

    def test_wrong_direct_dependency(self):
        self.build()
        record = self.runner.files("Maths.D")[2]
        data = json.loads(record.read_bytes())
        data["imports"]["Maths.B"] = "wrong"
        record.write_bytes(r.encode(data))
        with self.assertRaisesRegex(ValueError, "Receipt mismatch"):
            self.runner.verify(True)

    def test_log_rejections(self):
        for bad in ("", "replaying Maths.B\n", "PANIC\nreplaying Maths.A\n",
                    "AUDIT stray: [sorryAx]\nreplaying Maths.A\n",
                    "Maths/A.lean:1:0: warning: diagnostic\nreplaying Maths.A\n",
                    "warning: declaration uses sorry\nreplaying Maths.A\n",
                    "replaying Maths.A\nreplaying Maths.A\n", "error: fatal\nreplaying Maths.A\n"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                r.validate_log("Maths.A", bad)

    def test_stray_evidence(self):
        self.build()
        for rel in ("records/unknown.json", "logs/unknown.txt"):
            path = self.out / rel
            path.write_text("bad")
            with self.assertRaisesRegex(ValueError, "Unexpected evidence"):
                self.runner.verify(True)
            path.unlink()

    def test_final_audits(self):
        prefix = "Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly."
        names = "classification criterion_suffices edge_deletion required end_to_end valid_rows".split()
        text = "".join(f"AUDIT {prefix}{name}: [propext, Classical.choice, Quot.sound]\n"
                       for name in names) + "replaying " + r.TARGET + "\n"
        self.assertEqual(r.validate_log(r.TARGET, text), 0)
        for bad in (text.replace("propext", "sorryAx", 1), text.split("\n", 1)[1],
                    text.replace("edge_deletion", "classification")):
            with self.assertRaisesRegex(ValueError, "Final axiom audit"):
                r.validate_log(r.TARGET, bad)


if __name__ == "__main__":
    unittest.main()
