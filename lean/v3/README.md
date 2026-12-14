# Trinomial factors of binary polynomials, version 3

This project formalizes [hexagon:2611.00674v3](https://hexagonmath.org/2611.00674v3) ([PDF](../../paper/v3.pdf) · [LaTeX](../../paper/v3.tex)).

Theorem 1 concerns two monic real polynomials with nonnegative coefficients. If their product has only zeroes and ones as coefficients and one factor has exactly three nonzero terms, then both factors have only zeroes and ones as coefficients. The theorem allows arbitrary exponents, arbitrary cofactor degree and factors divisible by powers of $X$.

The [probability theorem](Trinomial/Probability.lean) applies on any probability space. Suppose two independent integer-valued random variables have finite support and their sum is uniform on its support. If either support has three points, each variable is uniform on its own support. Support here consists of the integers with positive mass.

## Build and check

Run these commands in this directory with Elan and bubblewrap installed.

```sh
lake exe cache get $(sed -n 's/^public import \(Mathlib\..*\)$/\1/p' Challenge.lean Trinomial/*.lean | sort -u)
lake build
lake comparator --config comparator.json
```

The first command downloads the mathlib modules used by this project and their dependencies. A full `lake exe cache get` also works. To repeat the comparison with all five additional checkers bundled with Lean, run `lake comparator --config comparator.json --paranoid`.

The project pins Lean and mathlib to `v4.35.0-rc2`. All project modules are local to this directory. The [manifest](lake-manifest.json) contains only external Git dependencies.

[Challenge.lean](Challenge.lean) states both results using only mathlib imports. The two deliberate `sorry` placeholders there let Comparator check the statements independently. [Solution.lean](Solution.lean) supplies the proofs. The names and three permitted axioms are in [comparator.json](comparator.json). To inspect the proof dependencies directly, run

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Trinomial.Projection.divided_difference
#print axioms Trinomial.Projection.norm_quotient
#print axioms Trinomial.Projection.monomial_projection
#print axioms Trinomial.FractionalCase.norm_and_progression
#print axioms Trinomial.Series.rigidity
#print axioms UnfairTrinomial.trinomial_factor
#print axioms UnfairTrinomial.uniform_of_independent_random_variables
LEAN
```

## Palomar

[PALOMAR-2026-11-20-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000022&version=1) covers only the [version 2 Fourier proof](https://hexagonmath.org/2611.00674v2) in `lean/v2`. [Palomar requires automated updates](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#9-updates-and-permanent-identifiers) to retain the project and configuration paths. For this separate proof, select a new registration at a public commit containing the following files.

| Field | Repository-relative path |
| --- | --- |
| Project | `lean/v3` |
| Comparator | `lean/v3/comparator.json` |
| Metadata | `lean/v3/formalization.yaml` |

## Reading the proof

Start with [FractionalCase.impossible](Trinomial/Trinomial.lean). A hypothetical fractional coefficient produces an integral divisor of the binary product. Reflecting this divisor gives a second binary polynomial. The two polynomials force the norm of the fractional coefficient to be a nonzero integer of absolute value less than one.

| Manuscript | Main Lean declarations | Argument |
| --- | --- | --- |
| §1 | [theorem_of_no_fractional_case](Trinomial/Normalization.lean) | Shift the supports, handle the integral case, and orient the trinomial so that $0<r<s=m-r$. |
| §1 | [binary_reflect_factor](Trinomial/Reversal.lean) | Reflection preserves both the sum and the sum of squares of the integer coefficients. Their equality forces binarity. |
| §2, (2) | [Projection.divided_difference](Trinomial/Projection.lean) | For any polynomial of degree at most $d$, the last coordinate of its divided difference is its degree-$d$ coefficient. |
| §2, (2)–(3) | [Projection.norm_quotient and Projection.monomial_projection](Trinomial/Projection.lean), [FractionalCase.norm_and_progression](Trinomial/Support.lean) | First take $f=M$ to obtain $H$. Then take $f(z)=z^{d-1-h}$ to obtain $L(t^{d-1-h}b_{hr})=1$. |
| §2, (3)–(4) | [FractionalCase.rows](Trinomial/Support.lean), [reflect_normFactor](Trinomial/Reversal.lean) | Positivity gives the two progressions of ones. Reflection exchanges $r$ and $s$ in the norm factor. |
| §2, (5) | [norm_obstruction](Trinomial/Norm.lean), [Series.intermediate](Trinomial/Reciprocal.lean) | The two possible patterns of intermediate coefficients both contradict integrality of the norm. It suffices to prove the congruence for $1/G$. |
| §3, (6)–(7) | [FractionalCase.rows](Trinomial/Support.lean), [Series.difference_eq, Series.peel and Series.gap](Trinomial/Expansion.lean) | Establish the support bounds and expand $D$. The gaps at $s-\ell r$ make every term after $\lambda_{k+1}$ vanish in both columns. |
| §3, (8)–(11) | [Series.low and Series.at_m](Trinomial/Series.lean), [Series.First](Trinomial/Comparison.lean), [Columns.exclude](Trinomial/Columns.lean) | The first column fixes the sign of $\lambda_k$. The second eliminates $\lambda_{k+1}$ and gives incompatible bounds. |
| §3, Lemma 2 | [Series.rigidity](Trinomial/Rigidity.lean) | For every real formal power series $F$ satisfying the lemma's hypotheses, prove $X^d\mid 1-\varepsilon X-F$. |
| Probability | [uniform_factors_of_convolution](Trinomial/FiniteLaws.lean), [uniform_of_independent_random_variables](Trinomial/Probability.lean) | Translation and rescaling turn finite convolution into polynomial multiplication. Independence identifies the law of the sum. |

## From the manuscript to Lean

**One projection.** In [FractionalCase.norm_and_progression](Trinomial/Support.lean), `P` denotes the manuscript's product $C$, and $\ell=d-1$. [Projection.last_coordinate](Trinomial/Projection.lean) fixes $L$ once. To work in $\mathbb Z[X]$, Lean multiplies (2) by $X^{\ell r}$. In the identity below, `substitute m r d f` is the polynomial $X^{dr} f(U/X^r)$ and `project L` applies $L$ coefficientwise.

$$
\bigl(X^{dr} f(U/X^r)\bigr)L(B) - X^{dr} L(f(t)B)
= X^{\ell r} ([z^d]f) C.
$$

For $f=M$, the identity gives $NL(B)=X^{\ell r}C$, so $C=NH$ and $L(B)=X^{\ell r}H$. For $f(z)=z^{\ell-h}$ it gives $L(t^{\ell-h}B)=X^{hr}U^{\ell-h}H$. The coefficient at $hr$ is one because $U(0)=H(0)=1$.

**Two columns.** In [the proof of Lemma 2](Trinomial/Rigidity.lean), `lam i` is $[z^i](1-\varepsilon z-F)$. [Series.peel](Trinomial/Expansion.lean) separates the term of index $i$ in (7) from all terms with higher index. In [the four entries of (9)](Trinomial/Comparison.lean), `a` and `b` are $\lambda_k$ and $\lambda_{k+1}$. The upper left entry gives $\lambda_k=-D_{kr}\in\mathbb Z$. The second coefficient cancels before the final comparison in the integers.

## Provenance

Alessandro Baravelli used OpenAI Codex (GPT-6.3 Astra) to develop the divided-difference argument and coefficient comparison, prepare the manuscript and write and test the Lean formalization.

The project includes local copies of the statements and of the normalization and probability arguments adapted from v2. It builds independently of both earlier projects. The argument excluding a fractional middle coefficient uses no Fourier bound or polynomial approximation. [formalization.yaml](formalization.yaml) records the sources, earlier formalizations, automation and review status. The repository uses the [Apache 2.0 licence](../../LICENSE).
