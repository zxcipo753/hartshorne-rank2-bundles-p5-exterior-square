# Exterior Squares and Rank-Two Bundles on Projective Four-Space and Five-Space

**Qian Peng** (corresponding author) and **Peiwei Wu**  
December 13, 2026

The preprint studies rank-two vector bundles over an algebraically closed field of characteristic zero. For a bundle $F$ on projective four-space, write $M=H^1_*F$ and $L=H^2_*F$. Over the homogeneous coordinate ring $S$ the central identity is

$$
\ell(\operatorname{Sym}^2_S M)
=7\ell(L)+\ell(\bigwedge^2_S L).
$$

The graded refinement gives an injection from a shifted dual of the alternating part of self-Tor. On projective five-space a rank-two bundle $E$ splits if all linear forms kill $N=H^2_*E$, with no assumption on its first cohomology. For nonsplit $E$, every quotient $N/xN$ by a nonzero linear form has length at least four and cannot be a shifted cyclic Artinian complete intersection.

If $L$ is nonzero and graded free over a common homogeneous Artinian complete intersection, the five equation degrees coincide and there are exactly two identical shifts. The resulting bundles and all their finite pullbacks fail to extend to projective five-space. This includes the Horrocks--Mumford example.

The paper also gives a classification-free proof of the stable small-Chern-class exclusions, regularity bounds without a stability hypothesis, and the exact index periods in dimensions four through seven. The unrestricted splitting question remains open. The bounds on normalized second Chern classes require stability.

## Build the manuscript

Run this command in the repository root with Tectonic installed.

```sh
tectonic main.tex
```

The bibliography is included in the source. The output is `main.pdf`.

## Check the finite calculations

Python 3.8 or later is sufficient. The verifier uses only the standard library.

```sh
python3 -W error -I -B verify_hartshorne_p5.py
```

A successful run prints `PASS` and exits with status zero. The checks cover the index periods, functor identities on finite ranges, signed Koszul matrices, generator distributions, complete-intersection degree and column equations, the cyclic monad and sample pullback presentations, spectrum and Beilinson tables, and regularity tests. For 312 independent skew pairs, including the coordinate pencil, the script checks that the projected matrix kills the identity tensor and has rank eight. Each of 167 named negative controls changes a certificate field and tests the resulting diagnostic. The proofs of the geometric statements and infinite ranges are in [the manuscript](main.tex).

## Citation and license

[Citation metadata](CITATION.cff) lists the authors and their identifiers. The work is released under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
