[GAT Stacks Lean](../README.md) · [Complex Geometry in Stacks](https://ricciflow.org/sitemap/#complex-geometry) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Complex Geometry

[Results in Lean](results.md) · Holomorphic functions, Modular forms, The Green operator, Compact Riemann surfaces, Fourier coefficients.

Taking the determinant of the holomorphic tangent bundle produces a line bundle. Its curvature records the trace of the original curvature.

## Curvature of the anticanonical connection

**Selected results formalized in Lean**  
Bennett Chow, with Codex assistance

For a Hermitian metric with parallel complex structure, the induced Levi–Civita connection on the anticanonical bundle has curvature equal to multiplication by −i times the Ricci form. The separate exactness argument assumes the degree-two comparison of classes.

[GitHub repository](../projects/Anticanonical/README.md) · [Source in Lean](../projects/Anticanonical/RicciFlow/Geometry/Kahler/AnticanonicalRicciForm.lean#L101) · [Earlier work](../projects/Anticanonical/README.md#earlier-work)

## [Yau’s theorem on prescribing the volume form](https://ricciflow.org/threetheorems/complex-geometry/canonical-kahler-metrics/calabi-conjecture.html#yau-theorem)

**Complete Lean formalization**

Jiatong Yang and Jinfeng Xu

Calabi proved uniqueness and Yau proved existence. For a smooth log density whose exponential has the prescribed total integral, [the formal theorem](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L49-L55) produces a smooth Kähler potential unique up to an additive constant. The [prescribed Ricci form theorem](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L81-L87) starts with the cohomology condition on the closed real (1,1)-form.

[GitHub repository](https://github.com/wxkj99/calabi-yau) · [Paper](https://doi.org/10.1002/cpa.3160310304) · [Theorem in Lean](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L49-L55) · [Proof guide](https://ricciflow.org/threetheorems/foundations/kahler-ricci-flow/calabi-yau.html#yau-lean) · [Verify locally](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/README.md#building) · [Subject reading](https://ricciflow.org/threetheorems/complex-geometry/canonical-kahler-metrics/calabi-conjecture.html#lean-volume) · [Code credits](https://ricciflow.org/acknowledgments/#elliptic-code)

Yang and Xu’s [source notes](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/NOTICE) identify the code adapted from DifferentialGeometry. We thank Yuan Liao, Jack McCarthy and Ziyang Qin for the [tensor product bundle](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Tensor/Product/Bundle.lean), Heather Macbeth and Jack McCarthy for [bundles of alternating maps](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Tensor/Alternating/Bundle/Defs.lean), and Yury Kudryashov and Jack McCarthy for [differential forms](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Tensor/Exterior/Basic.lean). Scott Armstrong and Julia Kempe’s [DeGiorgi project](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7) supplied Euclidean Sobolev theory and elliptic coefficients through DifferentialGeometry. We also thank the Lean and Mathlib communities.
