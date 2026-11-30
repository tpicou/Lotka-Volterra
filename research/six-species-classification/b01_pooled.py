"""Bind B01 pooled mixtures to pooled_no_saturation and ypooled_no_saturation."""
from functools import lru_cache

from downward_gate import bind_profile, physical_selection, relabel


# Literal normalized matrix from BulkDistinctDefinitions, growthX and growthXY.
# Optional letters carry positive coefficients when present; a is zero here.
TEMPLATE = ("-00tn-", "0-y0+0", "0m-0++", "00--0-", "0--+-0", "+p0+x-")
Y_PROFILES = {
    (0x1CECA9420, 0xA028020): "nty",
    (0x2CD9B0810, 0x5900800): "ny",
    (0x5CECA9420, 0xA028020): "ntxy",
    (0x6CD9B0810, 0x5900800): "nxy",
}

PROFILES = {
    (0x1CBC72A10, 0x9020A00): "mnpt",
    (0x1CDC28C10, 0x9028800): "np",
    (0x1CDC68910, 0x9028800): "mnt",
    (0x1CDC68C10, 0x9028800): "npt",
    (0x1CDD12C20, 0xC0412000): "mnp",
    (0x1ECD12C20, 0xC0412000): "mpx",
    (0x2E6C72620, 0x240010600): "mptx",
    (0x366C58C20, 0x240018400): "ptx",
    (0x4E598A520, 0x440100500): "mpt",
    (0x5CBC72A10, 0x9020A00): "mnptx",
    (0x5CDC28C10, 0x9028800): "npx",
    (0x5CDC68910, 0x9028800): "mntx",
    (0x5CDC68C10, 0x9028800): "nptx",
    (0x5CEC28420, 0xA028020): "nx",
    (0x5CECA8420, 0xA028020): "ntx",
    (0x6CD930A10, 0x5900800): "mnx",
    (0x747D22C10, 0x3822000): "mnpx",
}


@lru_cache(None)
def bindings():
    if PROFILES.keys() & Y_PROFILES.keys():
        raise ValueError("B01 class belongs to two theorem domains")
    result = {}
    for key, present in (PROFILES | Y_PROFILES).items():
        # growthX has no y entry. The y theorem requires a = m = p = 0.
        allowed = "ntxy" if key in Y_PROFILES else "mntpx"
        if set(present) - set(allowed):
            raise ValueError(f"Optional inputs exceed the B01 theorem domain for {key}")
        rows = ["".join(("+" if ch in present else "0") if ch in "mntpxy" else ch
                        for ch in row) for row in TEMPLATE]
        result[key] = bind_profile(key, rows)
    return result


def excludes(key, active, root, fast, *, y_input=False):
    """Derive every physical and growth hypothesis from the current root."""
    if key not in (Y_PROFILES if y_input else PROFILES):
        return False
    record = fast.active_record(active, root)
    displayed = physical_selection(key, active, record, bindings())
    if displayed is None:
        return False
    faces = set(displayed)
    if y_input:
        # These certificates use face 26 itself and exactly one terminal.
        # The other terminal has zero weight, discharging the joint guard gT.
        if faces not in ({26, 28, 37, 44, 49}, {26, 28, 37, 44, 51}):
            return False
    elif not ({28, 37} <= faces and faces & {26, 27} and faces & {50, 51}
            and faces <= {26, 27, 28, 37, 44, 50, 51}):
        return False
    perm = bindings()[key]

    def grows(rec, face, species):
        return bool(rec[1][perm[species]] & (1 << relabel(face, perm)))

    if not grows(record, 28, 0) or not grows(record, 37, 3):
        return False
    if 44 in faces and not grows(record, 44, 4):
        return False
    if 26 not in faces:
        # Deleting population 0 from the physical point at 27 produces a
        # physical point at 26 (physicalX26_of_27). active_record uses only
        # resident feasibility here; the mixture still has zero mass on 26.
        augmented = tuple(sorted((*active, relabel(26, perm))))
        record = fast.active_record(augmented, root)
        if physical_selection(key, augmented, record, bindings()) is None:
            return False
    return grows(record, 26, 5)


def check_guards():
    """Exercise the scope/strict-sign checks separately from each proposed cut."""
    class Records:
        def __init__(self, records):
            self.records = records

        def active_record(self, active, root):
            return self.records.get(tuple(active))

    def exercise(key, literal, y_input):
        perm = bindings()[key]
        def coordinates(faces):
            return tuple(sorted(relabel(s, perm) for s in faces))

        def record(faces):
            active = coordinates(faces)
            high = [0] * 6
            for s in active:
                for i in range(6):
                    if s & (1 << i):
                        high[i] |= 1 << (s ^ (1 << i))
            for face, species in ((26, 5), (28, 0), (37, 3), (44, 4)):
                if face in faces:
                    high[perm[species]] |= 1 << relabel(face, perm)
            return sum(1 << s for s in active), high, [0] * 6

        active = coordinates(literal)
        records = {active: record(literal)}
        augmented = coordinates(literal | {26})
        records[augmented] = record(literal | {26})

        def accepts(table):
            return excludes(key, active, None, Records(table), y_input=y_input)

        if not accepts(records) or excludes(key, active, None, Records(records), y_input=not y_input):
            raise ValueError("B01 scope or input-family control failed")
        for face, species in ((26, 5), (28, 0), (37, 3), (44, 4)):
            if face != 26 and face not in literal:
                continue
            target = augmented if face == 26 else active
            scope, high, low = records[target]
            high = high.copy()
            high[perm[species]] &= ~(1 << relabel(face, perm))
            if accepts({**records, target: (scope, high, low)}):
                raise ValueError(f"B01 accepted missing strict growth at {(face, species)}")
        scope, high, low = records[active]
        if accepts({**records, active: (scope ^ (1 << active[0]), high, low)}):
            raise ValueError("B01 accepted a missing physical face")
        if 26 not in literal and accepts({active: records[active]}):
            raise ValueError("B01 accepted a missing implied face-26 record")
        if y_input:
            two = coordinates(literal | {49, 51})
            if excludes(key, two, None, Records({two: record(literal | {49, 51})}), y_input=True):
                raise ValueError("B01 accepted the unsupported joint terminal guard")

    for key in PROFILES:
        exercise(key, {26, 28, 37, 44, 50}, False)
        exercise(key, {27, 28, 37, 51}, False)
    for key in Y_PROFILES:
        for terminal in (49, 51):
            exercise(key, {26, 28, 37, 44, terminal}, True)
