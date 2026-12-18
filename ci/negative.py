"""Positive controls and tests that corrupted certificates fail."""
from copy import deepcopy
from check import load, verify, need, threshold


def rejects(a, base, modify):
    trial = deepcopy(base)
    modify(trial)
    try:
        verify(a, trial)
    except ValueError:
        return
    raise RuntimeError(f'corrupt certificate accepted for {a}')


def check(a):
    base = load(a)
    need(verify(a, base) > threshold(a), 'positive control')
    key = next(k for k in base['weights'] if k.startswith('spread:'))
    rejects(a, base, lambda t: t.update(lower=t['lower']+1))
    rejects(a, base, lambda t: t['minima'].update(T=t['minima']['T']+1))
    rejects(a, base, lambda t: t['weights'].update({key: -1}))
    rejects(a, base, lambda t: t['weights'].clear())
    rejects(a, base, lambda t: t['weights'].update(F=10**14))
    rejects(a, base, lambda t: t['weights'].update({'spread:1:12': 1}))


if __name__ == '__main__':
    for a in [*range(12, 17), 'dense']:
        check(a)
    print('Six positive checks passed. All 36 corrupt certificates rejected.')
