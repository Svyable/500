# Centered Walsh tilt for trifferent codes

Girardi, Della Fiore, Lami and Dalai's [December 12 preprint](https://zenodo.org/records/25136973) proves an eventual bound \(T(n)\le (3/2)^n e^{-10^{-10}n}\) in its main text. Its supplement states the exact bound from \(n\ge10^{12}\) as `Trifferent.T_le_explicit`, using Lean 4.37.0-rc2. The paper's footnote reports a substantially stronger constant without the proof. This is not a new best claimed rate.

## Certified here

[CenteredKernel.lean](CenteredKernel.lean) proves the three-symbol signed expansion and the coefficient-mass bound below, plus exact rational exponent margins for a simple retuning. It does not import or redistribute the supplement. The four declarations were checked on Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with warnings fatal and only the standard logical axioms. No end-to-end retuned rate theorem is claimed in Lean.

## Written composition

Write \(a=e^t\ge1\). Identify letters with nonzero vectors in \(\mathbf F_2^2\) and factor each distance weight:
\[
 a^{[x\ne y]}=\frac{1+3a}{4}-\frac{a-1}{4}
    \sum_{j=0}^{2}\chi_j(x)\chi_j(y).
\]
Here each of the three nontrivial Walsh characters is positive at one letter and negative at the other two. The absolute coefficient mass is \((3a-1)/2\). For two factors sharing the first letter and centered by \(a^{-1}\), the mass is at most \(a^2\), since
\[
a^3-\bigl((3a-1)/2\bigr)^2=(a-1)^2(4a-1)/4.
\]
Taking tensor products gives separable terms bounded in absolute value by one, with coefficient mass at most \(e^{2nt}\). Thus the preprint's signed-triple estimate in its displayed random-restriction identity incurs \(2R\), in place of \(5R\), in the off-diagonal exponent.

The rest uses the preprint's quantitative proof with \(L=530\), \(\tau=23/20000000\), \(\delta=10^{-9}\), and \(R=2\lfloor \tau n/2\rfloor\). Let \(U=2L\tau\), \(v=4L\tau\), and \(w=2\tau+v/2+v^2/8\). For the centered off-diagonal moment use its slope bound \(a<0.242\) and MGF remainder \(u^2/8\le Uu/8\). For diagonal moments use \(\log(27/16)\ge22/43\) and its cosh estimate. The strict limiting exponent margins proved by `retuning_margins` put both diagonal contributions and the off-diagonal contribution below the lower exponential rate \(-2\delta\). The argument yields \(10^{-9}\) eventually on paper, ten times the saving in the main text, not stronger than the footnote's reported result. No threshold or priority claim.

## Signed tensor transfer

`triple_transfer` takes an arbitrary finite weighted list of triples.
Suppose every product of three independent sign functions on the
three entries has weighted sum of absolute value at most B. Inserting
the centered distance kernel on any coordinate set J raises this bound
to at most a^(2|J|) B for a ≥ 1, even with the signs still present.
The proof applies `pair_step` twice per coordinate and divides by a.
It requires no independence of the random variables indexing the triples.

The remaining rate argument requires a signed-triple bound for the
specific restriction measure and the diagonal and off-diagonal moment
comparison. No exponential bound on code size follows here alone.
