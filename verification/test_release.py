"""Exercise the installer and the two audit parsers on small examples."""
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import install_inputs as installer
import readers

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_kernel import checked_modules


class Inputs(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name).resolve()
        self.root = self.directory / "checkout"
        self.root.mkdir()
        self.name = "research/six-species-classification/one.tsv"
        self.file = self.root / self.name
        self.data = b"12345"
        self.row = {"path": self.name, "bytes": "5", "sha256": installer.sha(self.data)}
        self.normal = self.name, self.data

    def install(self, items, bad_digest=False):
        archive = self.directory / "one.zip"
        with zipfile.ZipFile(archive, "w") as z, warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Duplicate name:")
            for name, data in items:
                z.writestr(name, data)
        digest = "0" * 64 if bad_digest else installer.sha(archive.read_bytes())
        record = dict(name=archive.name, bytes=archive.stat().st_size, sha256=digest)
        with patch.object(installer, "archives", return_value=[record]), patch.object(installer, "ROOT", self.root):
            for write in (False, True):
                installer.validate(self.directory, {self.name: self.row}, write=write)

    def test_repeat_preserves_file(self):
        self.install([self.normal])
        before = self.file.stat()
        self.install([self.normal])
        self.assertEqual(self.file.stat().st_ino, before.st_ino)
        self.assertEqual(self.file.read_bytes(), self.data)

    def test_no_overwrite(self):
        self.file.parent.mkdir(parents=True)
        self.file.write_bytes(b"other")
        with self.assertRaises(AssertionError):
            self.install([self.normal])
        self.assertEqual(self.file.read_bytes(), b"other")

    def test_fail_before_installing(self):
        symlink = zipfile.ZipInfo(self.name)
        symlink.external_attr = (stat.S_IFLNK | 0o644) << 16
        for items in ([], [self.normal, self.normal], [self.normal, ("../bad", self.data)],
                      [(self.name, b"x")], [(self.name, b"xxxxx")], [(symlink, self.data)]):
            with self.subTest(items=items), self.assertRaises(ValueError):
                self.install(items)
            self.assertFalse(self.file.exists())
        with self.assertRaises(ValueError):
            self.install([self.normal], bad_digest=True)
        self.assertFalse(self.file.exists())


class Audits(unittest.TestCase):
    def test_prefix(self):
        report = "replaying Maths.Child\nreplaying Maths\n"
        names = ["Maths", "Maths.Child"]
        self.assertEqual(checked_modules(names, report), names)
        for bad in (report + report, report + "replaying Maths.Extra\n", "replaying Maths\n"):
            with self.assertRaises(ValueError):
                checked_modules(names, bad)

    def test_wrapped_array(self):
        good = "AUDIT long_error: [propext,\n Classical.choice,\n Quot.sound]\n"
        end = ("AUDIT PASSED: 537348 declarations, including 480186 theorem declarations; "
               "standard axioms only.\nreplaying AuditClassification\n")
        with self.assertRaisesRegex(ValueError, "Incomplete theorem audit"):
            readers.audit(good + end)
        for bad in (good + good, good.replace("propext", "sorryAx"), good.replace("propext", "Quot.sound")):
            with self.assertRaisesRegex(ValueError, "Unexpected audit entry|AUDIT long_error"):
                readers.audit(bad + end)

    def test_exact_inventory(self):
        end = ("AUDIT PASSED: 3 declarations, including 2 theorem declarations; "
               "standard axioms only.\nreplaying AuditClassification\n")
        pin = readers.digest(readers.encode({"A": [], "B": ["Quot.sound", "propext"]}))
        report = "AUDIT B: [propext,\n Quot.sound]\nAUDIT A: []\n" + end
        with patch.object(readers, "TOTALS", (3, 2)), patch.object(readers, "INVENTORY", pin):
            readers.audit(report)
            for bad in (report.replace("A: []", "C: []"),
                        report.replace("A: []", "A: [Classical.choice]"),
                        report.replace("propext,\n ", ""),
                        report.replace("3 declarations", "4 declarations"),
                        report.replace("replaying AuditClassification", "")):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    readers.audit(bad)

    def test_untrusted_reference(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "AuditClassification.txt"
            path.write_bytes(b"unverified report")
            with self.assertRaisesRegex(ValueError, "Wrong release audit"):
                readers.verify_reference(path)


if __name__ == "__main__":
    unittest.main()
