"""Check the nested-pair hypotheses and the exact reweighting identities."""
from exact_polynomials import Ring
from nested_balance import balance_pair


def verify_nested_balance():
    pattern = "-0-++-/0-000+/+0-0+-/0-0---/000+-0/0-+++-"
    active = (24, 28, 37, 38, 42)
    scope = sum(1 << s for s in active)
    positive = (0, 0, 0, 0, 0, 1 << 28)
    zero = (0,) * 6
    if balance_pair(pattern, active, (scope, positive, zero)) != (24, 28, 2, 5):
        raise ValueError("Lost the H10 balance pair")
    # Each test removes a hypothesis of the weight shift.
    tests = [
        (pattern, active, (scope, zero, positive)),
        (pattern, active, (scope ^ (1 << 28), positive, zero)),
        (pattern, (24, 28, 37, 38, 10), (scope | (1 << 10), positive, zero)),
        (pattern.replace("0-0---", "0-+---"), active, (scope, positive, zero)),
        (pattern.replace("0-000+", "0-+00+"), active, (scope, positive, zero)),
        (pattern.replace("0-+++-", "0-0++-"), active, (scope, positive, zero)),
    ]
    if any(balance_pair(*args) is not None for args in tests):
        raise ValueError("Accepted a broken nested pair")

    # Receiver growth at the two faces is -a and b. Clear the denominator a+b.
    ring = Ring(("a", "b", "u", "v", "x", "step"))
    a, b, u, v, x, step = map(ring.variable, ring.names)
    shift = u*a - v*b
    lower = u*(a+b) - shift
    upper = v*(a+b) + shift
    identities = (
        lower - (u+v)*b,
        upper - (u+v)*a,
        -a*lower + b*upper,
        -a*x*lower + b*(x+step)*upper - (u+v)*a*b*step,
    )
    if any(poly.terms for poly in identities):
        raise ValueError("Nested balance polynomial identity failed")


if __name__ == "__main__":
    verify_nested_balance()
    print("Verified nested balance guards and four polynomial identities.")
