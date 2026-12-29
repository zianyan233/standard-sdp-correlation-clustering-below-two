# A gap below two for the standard SDP for correlation clustering

[Zenodo DOI](https://doi.org/10.5281/zenodo.25738265)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Cao et al., STOC 2024, unnumbered question between Theorems 1 and 2](https://arxiv.org/pdf/2404.17509#page=4). The manuscript proves OPT ≤ (399/200) SDP for minimum disagreements on every unweighted complete signed graph. The SDP uses nonnegative unit-vector inner products and triangle inequalities. Lean checks the local-to-global reduction, not the whole theorem.

[Cao 等 STOC 2024，定理 1 与 2 间无编号问题](https://arxiv.org/pdf/2404.17509#page=4)。对任意无权完全有符号图，论文证明最少分歧数不超过带非负内积、单位向量及三角约束的标准 SDP 值的 399/200 倍。Lean 核验局部到全局归约，并非全定理。

## Verification

Lean 4.36.0 with local Mathlib: Key.lean, 16 standard-axiom checks. Pivot.standardReduction takes amplitude bounds, endpoint inequalities and finite subset moment laws as inputs. The paper constructs the Gaussian law. Two integer Bernstein implementations verify the scalar lemma over closed boxes, not sampled lengths. Run sh verify.sh in the supplied environment.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Cao, Cohen-Addad, Lee, Li, Newman and Vogl, STOC 2024, pp. 1605–1616, unnumbered question between Theorems 1 and 2](https://doi.org/10.1145/3618260.3649749)
- [Author full version, p. 4 and Appendix A, pp. 44–45](https://arxiv.org/pdf/2404.17509#page=44)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
