"""Initial conditions. Each takes a Grid and returns physical velocity (3, n, n, n)."""


def taylor_green(grid):
    """3D Taylor-Green vortex (Brachet et al. 1983). Energy 1/8, enstrophy 3/8."""
    xp = grid.xp
    x, y, z = grid.x
    return xp.stack([
        xp.sin(x) * xp.cos(y) * xp.cos(z),
        -xp.cos(x) * xp.sin(y) * xp.cos(z),
        xp.zeros_like(x),
    ])


def taylor_green_2d(grid):
    """2D Taylor-Green cell. Exact NS solution: decays as exp(-2 nu t). Used in tests."""
    xp = grid.xp
    x, y, _ = grid.x
    return xp.stack([
        xp.sin(x) * xp.cos(y),
        -xp.cos(x) * xp.sin(y),
        xp.zeros_like(x),
    ])


INITIAL_CONDITIONS = {
    "taylor-green": taylor_green,
    "taylor-green-2d": taylor_green_2d,
}
