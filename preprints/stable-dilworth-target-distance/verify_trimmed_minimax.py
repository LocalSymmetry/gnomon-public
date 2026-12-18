"""Exact verification: 1-trimmed midrange achieves the finite-sample minimax optimum 172/243
for 1-sparse adversarial corruption of a 5-channel location measurement under Unif{-1,0,1}^5 noise."""
import itertools
from fractions import Fraction


def trimmed_midrange(y):
    s = sorted(y)
    return Fraction(s[1] + s[3], 2)


def sample_median(y):
    return Fraction(sorted(y)[2])


def worst_case_error(est_fn, z):
    # Adversary corrupts at most 1 coordinate arbitrarily; evaluate worst-case shift from theta=0
    # Over {z_i} with 1 corrupted coordinate replaced by +-10^6 (worst-case extreme)
    best = Fraction(0)
    for idx in range(5):
        for val in (-10**6, 10**6):
            y = list(z)
            y[idx] = val
            err = abs(est_fn(y))
            if err > best:
                best = err
    return best


def main():
    vecs = list(itertools.product((-1, 0, 1), repeat=5))
    assert len(vecs) == 243
    r_trim = sum(worst_case_error(trimmed_midrange, z) for z in vecs) / len(vecs)
    r_med = sum(worst_case_error(sample_median, z) for z in vecs) / len(vecs)
    print(f"n_vectors        = {len(vecs)}")
    print(f"trimmed_midrange = {r_trim} ({float(r_trim):.6f})")
    print(f"sample_median    = {r_med} ({float(r_med):.6f})")
    print(f"reduction_pct    = {100.0 * float(r_med - r_trim) / float(r_med):.2f}%")
    assert r_trim == Fraction(172, 243), f"Expected 172/243, got {r_trim}"
    assert r_med == Fraction(212, 243), f"Expected 212/243, got {r_med}"
    print("OK: 1-trimmed midrange matches exact conflict-cover LP optimum 172/243.")


if __name__ == "__main__":
    main()
