# One corrupted aggregate, corrected by two ReLU layers

Use the trusted measurements to subtract the known contributions from the new readings. The result is $y=At+\alpha e_i$ with $t$ the missing Walsh moments. Let $C$ be a check matrix satisfying $CA=0$, with nonzero pairwise nonparallel columns $h_i$. A full check matrix has these properties if the measurement code has minimum distance at least three. The syndrome $s=Cy$ lies on one of those lines, or is zero.

For the 28-row design in [Gates.md](Gates.md), the extra rows expressed in the first 26 coordinates form a two-row matrix $Z$. Use $C=[-Z\ I_2]$. For the 31-row design, use each of the five binary mask bits as a row of $C$. The checks are linear combinations of the constant and sign characters and vanish on the omitted all-positive mask, so they still annihilate the punctured bank. Their columns are the distinct nonzero binary five-vectors.

Pick a linear functional $p_i$ with $p_i(h_i)=1$ by reading one largest-magnitude coordinate and dividing by its signed value. Put $T_i s=s-h_i p_i(s)$ and drop the coordinate that is identically zero. Choose
$$L_i > \max_{j\ne i} |p_i(h_j)|/\|T_i h_j\|_1.$$
Denominators are nonzero by the line condition. A fixed circuit with signed affine skips computes
$$
r_i(s)=[p_i(s)-L_i\|T_i s\|_1]_+
       -[-p_i(s)-L_i\|T_i s\|_1]_+ .
$$
At $s=\alpha h_i$ this gives $\alpha$, and at every other line both hinges are zero. At zero all coordinates vanish. Thus $r(Cy)$ equals the actual corruption, including its sign and location. Subtract it from $y$ and apply any fixed left inverse of $A$. An absolute value is the sum of two hinges, so this uses **two ReLU stages** after the aggregate, with a linear output. No data-dependent search, training or live least-squares fit is needed. The construction works for any real linear measurement code with distance at least three and a full check matrix.

The provided [compiler and checks](decoder.py) use a factor 1.125 on the slope ratios and a precomputed pseudoinverse. The unoptimized count is $2nr$ scalar hinges for $n$ readings and $r$ checks with affine skips. That is 112 at 28 and 310 at 31. Theoretical arithmetic is real. The [parameter file](decoder.json) stores floating approximations. Residual inputs follow **measurement row order**. The old coordinates and the recovered outputs each use increasing six-bit Walsh mask order with the low bit corresponding to the first sign. The old coordinates are the 38 masks with even cardinality or exactly one bit set. Each of the 26 outputs is an odd mask of cardinality three or five. The signed density on a cube with uniform reference has moment $\mathbb E[T(x)\chi_A(x)]$. A probability mass function must be summed directly, without dividing by 64 a second time.

| Bank | Tests at each precision | Maximum error in float64 | Maximum error in float32 | Maximum float32 error with additional perturbations |
|---|---:|---:|---:|---:|
| 28 | 2,128 | $4.59\cdot10^{-12}$ | 0.0010431 | 0.01578 |
| 31 | 2,356 | $5.16\cdot10^{-13}$ | 0.0000876 | 0.000752 |

Each run uses the 26 axes and 12 dense examples, all outlier positions and both signs of a unit outlier. The stress test also adds a seeded uniform perturbation of magnitude at most $10^{-6}$ to each residual. Errors are maximum absolute errors over recovered coefficients. Last digits depend on the arithmetic library. These are replay results. The worst-case least-squares inequality in Gates.md applies to a **different decoder**. This circuit does not certify membership of the old data or correct errors in it. A second arbitrary error can defeat it.

The 31-row option is a sensible default when the three more measurements and extra gates are affordable. The 28-row version demonstrates the minimum reading count. In a clean system omit the two special rows and use a fixed linear inverse of the first 26. To use a common late prompt on a law, combine its old and repaired moment vectors and contract with the task's Walsh coefficients. A dot product of two continuously variable inputs requires multiplication, quantization or approximation if the runtime permits ReLUs alone.
