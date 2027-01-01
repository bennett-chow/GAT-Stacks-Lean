[GAT Stacks Lean](../README.md) · [Riemannian Geometry in Stacks](https://ricciflow.org/sitemap/#riemannian-geometry) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Riemannian Geometry

## Lean sources

Curvature bounds control both global topology and the size of singular sets in limits.

### Total curvature of a positively curved surface

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

A complete connected noncompact surface with strictly positive Gaussian curvature has total Gaussian curvature at most 2π. The result concerns the whole surface.

[GitHub repository](../projects/CohnVossen/README.md) · [Source in Lean](../projects/CohnVossen/RicciFlow/VolumeDichotomy/CohnVossen.lean#L272) · [Earlier work](../projects/CohnVossen/README.md#earlier-work)

### The Gromov–Ruh almost flat manifolds theorem

**Selected results formalized in Lean**  
Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

If the sectional curvature of a closed connected manifold is bounded in absolute value by K and K times the squared diameter is sufficiently small in its dimension, the manifold is diffeomorphic to an infranilmanifold.

[GitHub repository](../projects/AlmostFlat/README.md) · [Source in Lean](../projects/AlmostFlat/RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L60) · [Earlier work](../projects/AlmostFlat/README.md#earlier-work)

### Almost flat manifolds in all dimensions

**Selected results formalized in Lean**  
Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

The shorter source selection puts the low-dimensional cases and the general classification together. The converse supplies almost flat metrics on closed infranilmanifolds.

[GitHub repository](../projects/Ale/README.md) · [Source in Lean](../projects/Ale/RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L60) · [Earlier work](../projects/Ale/README.md#earlier-work)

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
