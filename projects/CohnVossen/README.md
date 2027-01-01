[GAT Stacks Lean](../../README.md) · [Riemannian Geometry](../../riemannian-geometry/README.md) · [Source credits](../CREDITS.md)

# Total curvature of a positively curved surface

**Complete Lean formalization**

Bennett Chow and Peng Lu (volume dichotomy project)

A complete connected noncompact smooth surface without boundary and with strictly positive Gaussian curvature has total Gaussian curvature at most 2π. The formal proof bounds the integral of scalar curvature by 4π. On a surface scalar curvature is twice Gaussian curvature. This is the strictly positive case of the Cohn–Vossen inequality. The general statement in Stacks permits changes of sign.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/CohnVossen) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/CohnVossen/RicciFlow/VolumeDichotomy/CohnVossen.lean#L272-L279) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#positive-proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#positive-curvature)

The [formal statement](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/CohnVossen/RicciFlow/VolumeDichotomy/PublishedCohnVossen.lean#L28-L39) measures the mass of scalar curvature on the entire surface. The proof puts each compact subset inside a totally convex disk. Gauss–Bonnet gives the bound on such disks, and positivity lets the bound pass to the entire surface.

The project records an official elaboration and kernel replay of the theorem on Lean 4.35.0-rc3. It reports only the axioms `Classical.choice`, `Quot.sound` and `propext`. The hashes of the [statement](RicciFlow/VolumeDichotomy/PublishedCohnVossen.lean) and [proof](RicciFlow/VolumeDichotomy/CohnVossen.lean) in [this edition](SHA256SUMS) agree with that record.

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [completeness for pullback metrics](RicciFlow/VolumeDichotomy/BusemannSliceFactor.lean#L8).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
