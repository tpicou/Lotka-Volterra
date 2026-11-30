"""Strict uw/vw/uvw source23/39 gate; only three observed families admitted."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import optional_certificate_common as common
KEYS=common.KEYS
METHOD='profile-a-uvw-source39'
def bindings():return common.bindings('source39')
def eligible(key,active,record):return common.eligible('source39',key,active,record)
def verify():return common.verify('source39')
def excludes(key,active,record):return common.excludes('source39',key,active,record)
