#!/usr/bin/env bash
set -euo pipefail
python3 scripts/check_definition_lock.py
python3 scripts/check_obstruction_status.py
python3 scripts/check_sources.py --self-test
python3 scripts/check_sources.py
lake build
lake env lean Maths/Audit.lean
python3 scripts/check_negative_controls.py
python3 scripts/check_sources.py
