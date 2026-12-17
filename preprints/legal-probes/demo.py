"""Verify the published raw SiLU map and exercise a two-error decoder. Needs NumPy."""
import numpy as np
from itertools import combinations
from verify import BITS, EVEN, MODES, actual_integer_rows, read

BASE = [0] + EVEN + BITS
WALSH = np.array([[(-1)**((i&x).bit_count()) for x in range(64)] for i in range(64)])
AXES = WALSH[BITS].T


def ground_map():
    """30 by 64, columns indexed by cube points. Measures signed masses."""
    terms, weights, scale = read()
    out = []
    for g, directions in zip(terms, weights):
        values = sum(c*WALSH[m] for m,c in g.items()) / sum(map(abs,g.values()))
        f = np.asarray(directions) @ AXES.T / scale
        out.append(values * f / (1+np.exp(-f)))
    return np.vstack(out)


def instrument():
    rows, den = actual_integer_rows()
    A = np.asarray(rows)/np.asarray(den)[:,None]
    raw = ground_map()
    # A unit Walsh moment is represented by a Walsh character divided by 64.
    by_mode = raw @ WALSH.T / 64
    assert np.max(np.abs(A-by_mode[:,MODES])) < 5e-15
    return raw, by_mode[:,BASE], A


class Decoder:
    """Least Euclidean residual over all two-row exclusions. Float64."""
    def __init__(self, A):
        self.A = np.asarray(A, dtype=float)
        n = len(A)
        self.pairs = list(combinations(range(n),2))
        self.keep = np.array([[j for j in range(n) if j not in P] for P in self.pairs])
        self.inv = np.linalg.pinv(A[self.keep])

    def recover(self, trusted, new, trusted_part):
        # Remove the known even and degree-one contributions.
        obs = np.asarray(new) - trusted_part @ np.asarray(trusted)
        kept = obs[self.keep]
        candidates = (self.inv @ kept[...,None])[...,0]
        residual = (self.A[self.keep] @ candidates[...,None])[...,0] - kept
        i = int(np.argmin(np.linalg.norm(residual,axis=1)))
        return candidates[i], self.pairs[i]


def replay():
    raw, C, A = instrument()
    decode = Decoder(A)
    rng = np.random.default_rng(20261216)
    max_err = 0.0
    max_noise = 0.0
    for step,pair in enumerate(decode.pairs):
        # Alternate signed measures and ordinary probability distributions.
        mu = rng.standard_normal(64) if step % 2 else rng.exponential(size=64)
        mu /= np.abs(mu).sum()
        moments = WALSH @ mu
        y = raw @ mu
        if step > 1:
            y[list(pair)] += np.array([1.0,-0.25])
        elif step == 1:
            y[pair[0]] += 0.5
        v, _ = decode.recover(moments[BASE], y, C)
        max_err = max(max_err, float(np.max(np.abs(v-moments[MODES]))))
        y += rng.uniform(-1e-7,1e-7,len(y))
        v, _ = decode.recover(moments[BASE], y, C)
        max_noise = max(max_noise, float(np.max(np.abs(v-moments[MODES]))))
    assert max_err < 1e-9
    print("Checked all 64 input modes against the explicit nonlinear measurements.")
    print("Clean/single/double history trials:", len(decode.pairs))
    print("Maximum float64 moment error, exact good rows:", format(max_err,'.6g'))
    print("Maximum float64 moment error, seeded +/-1e-7 on good rows:", format(max_noise,'.6g'))
    # Every pair as the actual fault set, one common dense vector.
    x = rng.normal(size=len(MODES))
    known = rng.normal(size=len(BASE))
    y = A @ x + C @ known
    for pair in decode.pairs:
        got = y.copy()
        got[list(pair)] += [0.75,-1.25]
        v, found = decode.recover(known, got, C)
        assert found == pair and np.max(np.abs(v-x)) < 1e-9
    print("All 435 distinct double faults located and corrected on a dense vector.")


if __name__=="__main__":
    replay()
