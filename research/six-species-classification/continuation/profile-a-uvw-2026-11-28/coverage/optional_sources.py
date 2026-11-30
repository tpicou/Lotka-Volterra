"""Strict uw/vw/uvw source-pool local gate; no whole-class verdict."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import optional_certificate_common as common
KEYS=common.KEYS
METHOD='profile-a-uvw-source-pool'
def bindings():return common.bindings('source-pool')
def eligible(key,active,record):return common.eligible('source-pool',key,active,record)
def verify():return common.verify('source-pool')
def excludes(key,active,record):return common.excludes('source-pool',key,active,record)
