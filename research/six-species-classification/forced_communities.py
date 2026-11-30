"""Necessary intermediate communities with fixed or generic local guards.

The two local implications, including their same-component paths, are proved
in FORCED-COMMUNITIES.md. This module changes no growth signs and adds no
selected community: it only adds feasible, same-component communities at
which the original optimizing price must be at least beta.
"""
from copy import deepcopy

from check_priced_moments import obligations as ordinary_obligations, require
from check_priced_refinements import validate_scope_field
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from priced_moments import fixed_query
from row_dual import parse_scope_field
from generic_forced_communities import forced_scope as generic_forced_scope

KEY = (0x66290a420, 0x602008020)
PATTERN = '-0000+/0-+0-0/00-+00/00--0-/0+00--/-00++-'


def forced_scope(pattern, active, root):
    """Add only communities justified by the two fixed-pattern implications."""
    require(pattern == PATTERN, 'Forced-community rule used for another pattern')
    scope, high, low = root
    physical = scope | sum(1 << support for support in active)
    # Removing species1 from14 leaves its resident2,3 subsystem unchanged.
    # The omitted resident has positive invasion growth at12; growth0,5
    # are unchanged. Thus41 ->12 ->14 inserts12 in the same component.
    if (all(physical >> support & 1 for support in (41, 14))
            and high[2] >> 41 & 1
            and all(low[i] >> 14 & 1 for i in (0, 5))):
        scope |= 1 << 12
        physical |= 1 << 12
    # At12 let growth1=p>0 and growth4=r>0. The added pair has normalized
    # interaction matrix[-1,-c;g,-1], c,g>0. Positive30 gives p-cr>0.
    # Hence both12 ->14 ->30 and12 ->28 ->30 are strict-gain paths.
    if (all(physical >> support & 1 for support in (12, 30))
            and all(high[i] >> 12 & 1 for i in (1, 4))):
        scope |= (1 << 14) | (1 << 28)
    return scope, high, low


def obligations(key, field, manifest):
    """Use the ordinary full-coverage validator, replacing exactly tagged cuts."""
    require(type(manifest) is dict and set(manifest) ==
            {'support_hex', 'negative_hex', 'excluded_roots', 'roots'}, 'Unexpected manifest fields')
    require((manifest['support_hex'], manifest['negative_hex']) == (f'{key[0]:x}', f'{key[1]:x}'),
            'Noncanonical manifest key')
    validate_scope_field(field)
    removed = manifest['excluded_roots']
    require(type(removed) is list and all(type(index) is int and index >= 0 for index in removed)
            and removed == sorted(set(removed)), 'Malformed excluded roots')
    branches = manifest['roots']
    require(type(branches) is list and all(type(branch) is dict and set(branch) == {'index', 'cuts'}
            for branch in branches), 'Unexpected root branch fields')
    for branch in branches:
        require(type(branch['index']) is int and type(branch['cuts']) is list, 'Malformed root branch')
        for cut in branch['cuts']:
            require(type(cut) is dict and set(cut) == {'supports', 'method'}, 'Unexpected fixed-support fields')
            require(type(cut['supports']) is list and type(cut['method']) is str, 'Malformed fixed-support cut')
    ordinary = deepcopy(manifest)
    forced = {}
    for branch in ordinary['roots']:
        for cut in branch['cuts']:
            if cut['method'] in ('forced-columns', 'generic-forced-columns'):
                tag = branch['index'], tuple(cut['supports'])
                require(tag not in forced, 'Duplicated forced-community exclusion')
                require(cut['method'] != 'forced-columns' or key == KEY,
                        'Fixed-pattern forced exclusion used for another pattern')
                forced[tag] = cut['method']
                cut['method'] = 'columns'
    require(forced, 'The forced-community manifest has no forced exclusion')
    pattern = pattern_from_masks(*key)
    fast = FastRules(pattern)
    records = parse_scope_field(field)
    for method, index, active, query in ordinary_obligations(key, field, ordinary):
        tag = index, active
        if method == 'columns' and tag in forced:
            scope, high, low = records[index]
            propagated = fast.signs.propagate(high, low)
            require(propagated is not None, 'Contradictory forced-community root')
            original = (scope, *map(tuple, propagated))
            selected = fast.active_record(active, original)
            require(selected is not None, 'Contradictory forced-community selection')
            method = forced.pop(tag)
            if method == 'forced-columns':
                augmented = forced_scope(pattern, active, selected)
            else:
                augmented, derivation = generic_forced_scope(pattern, active, selected)
                require(derivation, 'Generic forced exclusion has no derivation')
            require(augmented[0] != selected[0], 'Forced exclusion adds no community')
            query = fixed_query(pattern, active, augmented, columns=True)
        yield method, index, active, query
    require(not forced, 'Unused forced-community exclusions')
