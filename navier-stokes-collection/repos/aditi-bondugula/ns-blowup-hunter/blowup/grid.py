"""Periodic spectral grid on [0, 2*pi)^3 with real FFTs and 2/3-rule dealiasing.

Fields are stored as arrays of shape (3, n, n, n) in physical space and
(3, n, n, n//2 + 1) in Fourier space.
"""
import numpy as np


def get_backend(gpu=False):
    """Return the array module: numpy on CPU, cupy on GPU (same API)."""
    if gpu:
        import cupy  # optional dependency, only needed for --gpu
        return cupy
    return np


class Grid:
    def __init__(self, n, xp=np):
        if n % 2:
            raise ValueError("n must be even")
        self.n = n
        self.xp = xp

        k = xp.fft.fftfreq(n, 1.0 / n)
        kz = xp.fft.rfftfreq(n, 1.0 / n)
        kx3, ky3, kz3 = xp.meshgrid(k, k, kz, indexing="ij")
        self.k = xp.stack([kx3, ky3, kz3])
        self.k2 = kx3**2 + ky3**2 + kz3**2
        self.k2_safe = xp.where(self.k2 == 0, 1.0, self.k2)  # avoid 0/0 at the mean mode

        # 2/3 rule: zero every mode with any |k_i| >= n/3
        cut = n / 3.0
        self.dealias = (xp.abs(kx3) < cut) & (xp.abs(ky3) < cut) & (xp.abs(kz3) < cut)
        self.kmax = int(np.ceil(cut)) - 1  # largest retained wavenumber

        x = xp.arange(n) * (2 * np.pi / n)
        self.x = xp.stack(xp.meshgrid(x, x, x, indexing="ij"))

    def fft(self, f):
        return self.xp.fft.rfftn(f, axes=(-3, -2, -1))

    def ifft(self, fh):
        return self.xp.fft.irfftn(fh, s=(self.n,) * 3, axes=(-3, -2, -1))

    def project(self, fh):
        """Leray projection: remove the gradient part so the field is divergence-free."""
        k_dot_f = (self.k * fh).sum(axis=0)
        return fh - self.k * k_dot_f / self.k2_safe

    def curl(self, uh):
        k, xp = self.k, self.xp
        return 1j * xp.stack([
            k[1] * uh[2] - k[2] * uh[1],
            k[2] * uh[0] - k[0] * uh[2],
            k[0] * uh[1] - k[1] * uh[0],
        ])

    def divergence(self, uh):
        return 1j * (self.k * uh).sum(axis=0)
