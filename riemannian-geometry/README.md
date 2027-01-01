[GAT Stacks Lean](../README.md) · [Riemannian Geometry in Stacks](https://ricciflow.org/sitemap/#riemannian-geometry) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Riemannian Geometry

[Results in Lean](results.md) · Free spaces and tensor products, Alternating maps and differential forms, The scalar Poisson equation.

## Lean sources

Curvature bounds control both global topology and the size of singular sets in limits.

### The Bonnet–Myers theorem

**Complete Lean formalization**

Ziyang Qin, with the DifferentialGeometry and Mathlib contributors

On a complete connected Riemannian manifold without boundary of dimension at least two, a uniform positive lower bound for Ricci curvature bounds the diameter. The manifold is compact and its fundamental group is finite. The [sine calculation by the GAT Stacks contributors](https://ricciflow.org/threetheorems/lean-proofs/bonnet-myers-sine.html#length) starts with the index sum.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/10ddf1ae376ca4679fbeca5631e37de9f1a32342) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/DifferentialGeometry/Geometry/Comparison/BonnetMyers/Diameter.lean#L577-L602) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/foundations/bonnet-myers/#run-lean) · [Compactness in Lean](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/DifferentialGeometry/Geometry/Comparison/BonnetMyers/Compactness.lean#L146-L157) · [Fundamental group in Lean](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/DifferentialGeometry/Geometry/Comparison/BonnetMyers/FundamentalGroup.lean#L165-L181)

### Total curvature of a positively curved surface

**Complete Lean formalization**

Bennett Chow and Peng Lu (volume dichotomy project)

A complete connected noncompact smooth surface without boundary and with strictly positive Gaussian curvature has total Gaussian curvature at most 2π. The formal proof bounds the integral of scalar curvature by 4π. On a surface scalar curvature is twice Gaussian curvature. This is the strictly positive case of the Cohn–Vossen inequality. The general statement in Stacks permits changes of sign.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/CohnVossen) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/CohnVossen/RicciFlow/VolumeDichotomy/CohnVossen.lean#L272-L279) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#positive-proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/foundations/gauss-bonnet/cohn-vossen.html#positive-curvature) · [Earlier work](../projects/CohnVossen/README.md#earlier-work)

### The Gromov–Ruh almost flat manifolds theorem

**Complete Lean formalization**

Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

A nonempty closed connected smooth manifold is diffeomorphic to an infranilmanifold if and only if it admits almost flat metrics for every positive tolerance. In one direction it suffices to take one metric below the threshold for the dimension. In the other, the same affine quotient supplies metrics for all tolerances.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AlmostFlat) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AlmostFlat/RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L80-L92) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#equivalence) · [Verify locally](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#run) · [Statement in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/#converse) · [Earlier work](../projects/AlmostFlat/README.md#earlier-work)

### Almost flat manifolds in all dimensions

**Complete Lean formalization**

Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

This shorter selection includes the zero- and one-dimensional cases. A nonempty closed connected smooth manifold is diffeomorphic to an infranilmanifold if and only if it admits almost flat metrics for every positive tolerance. In one direction it suffices to take one metric below the threshold for the dimension. In the other, the same affine quotient supplies metrics for all tolerances.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Ale) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Ale/RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L80-L92) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#equivalence) · [Verify locally](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#run) · [Statement in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/#converse) · [Earlier work](../projects/Ale/README.md#earlier-work)

### Regularity of Ricci limits

**Selected results formalized in Lean**  
CheegerColdingNaber contributors

The sources develop estimates used to distinguish regular points of a limit space from its singular set.

[GitHub repository](../projects/RicciLimits/README.md) · [Source in Lean](../projects/RicciLimits/CheegerColdingNaber.lean) · [Earlier work](../projects/RicciLimits/README.md#earlier-work)

### Codimension four for Ricci limits

**Selected results formalized in Lean**  
RicciFlow and CheegerColdingNaber contributors

Under the noncollapsing and two-sided Ricci bounds of Cheeger and Naber, the singular set in an n-dimensional limit has Hausdorff dimension at most n − 4. The critical integral estimate is a separate problem.

[GitHub repository](../projects/Comparison/README.md) · [Source in Lean](../projects/Comparison/RicciFlow/CheegerNaber2015/EffectiveRegularity/Minkowski/OriginalLimit.lean#L15) · [Earlier work](../projects/Comparison/README.md#earlier-work)

### Rectifiability of singular sets

**Work in progress**  
RicciFlow and CheegerColdingNaber contributors

Cheeger, Jiang and Naber study singular strata of noncollapsed limits with Ricci curvature bounded below. This source contains foundations and statements. All eight main targets remain open in this edition.

[GitHub repository](../projects/CJN/README.md) · [Source in Lean](../projects/CJN/RicciFlow/CheegerJiangNaber/Headlines.lean) · [Earlier work](../projects/CJN/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)
