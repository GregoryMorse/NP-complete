"""Small functional Boolean relations shared with Hamiltonian port gadgets."""


def exact_one_or(a, b, z, u, v, w):
    """Three exact-one triples, unique z=a OR b and slack u,v,w."""
    return ((a, -z, u), (b, -z, v), (u, v, w))


def exact_one_or_values(a, b):
    z = a or b
    u = z and not a
    v = z and not b
    return z, u, v, not (u or v)


def nae_or(a, b, z, false):
    """With false=0, these three NAE triples define z=a OR b."""
    return ((a, b, -z), (-a, z, false), (-b, z, false))
