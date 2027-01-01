[GAT Stacks Lean](../README.md) · [Ricci Solitons in Stacks](https://ricciflow.org/sitemap/#ricci-solitons) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Ricci Solitons

[Results in Lean](results.md) · Shrinking solitons.

## Lean sources

The volume of large balls detects the geometry of a noncompact soliton far from its center.

### The three-dimensional Bryant soliton

[Pavel Deecalov’s formalization](../ricci-flow/theorems.md#steady-bryant) identifies a complete, nonflat, spatially noncollapsed steady gradient soliton in dimension three with the Bryant model, up to scale and diffeomorphism.

### The asymptotic volume ratio of a shrinker

**Complete Lean formalization**

Bennett Chow and Peng Lu (volume dichotomy project)

On a complete connected noncompact four-dimensional gradient shrinking Ricci soliton in the stated normalization, the volume of a ball divided by the fourth power of its radius has a finite limit independent of the center. Stacks divides this limit by the volume of the Euclidean unit ball. This is the existence theorem of Bennett Chow, Peng Lu and Bo Yang. The positivity criterion is a separate result.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR) · [Paper](https://arxiv.org/pdf/1101.3563#page=2) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR/RicciFlow/VolumeDichotomy/ChowLuYangAVR.lean#L133-L155) · [Proof guide](https://ricciflow.org/threetheorems/foundations/ricci-solitons/asymptotic-volume.html#proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/foundations/ricci-solitons/asymptotic-volume.html#lean-four-dimensional-limit) · [Earlier work](../projects/AVR/README.md#earlier-work)

### Vanishing of the volume ratio

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

For a complete connected nonflat four-dimensional gradient shrinker with nonnegative Ricci curvature, the Carrillo–Ni argument gives zero asymptotic volume ratio.

[GitHub repository](../projects/CarrilloNi/README.md) · [Source in Lean](../projects/CarrilloNi/RicciFlow/VolumeDichotomy/CarrilloNiFourDimensional.lean#L49) · [Earlier work](../projects/CarrilloNi/README.md#earlier-work)

### Excluding a cylindrical case

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

This part of the zero-volume-ratio argument isolates the cylindrical alternative. The geometric hypotheses for the exclusion must be checked at the application.

[GitHub repository](../projects/Cylinder/README.md) · [Source in Lean](../projects/Cylinder/RicciFlow/VolumeDichotomy/ZeroAVRCylinderExclusion.lean) · [Earlier work](../projects/Cylinder/README.md#earlier-work)

### Mass on a regular time slice

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

The argument uses compact subsets of a regular slice to control the mass there. The source records the required slice hypotheses.

[GitHub repository](../projects/RegularSlice/README.md) · [Source in Lean](../projects/RegularSlice/RicciFlow/VolumeDichotomy/RegularSliceCompactMass.lean) · [Earlier work](../projects/RegularSlice/README.md#earlier-work)

### Curvature of the ambient shrinker

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

The soliton equation relates derivatives of curvature to the potential. This is one ingredient of the volume argument.

[GitHub repository](../projects/Ambient/README.md) · [Source in Lean](../projects/Ambient/RicciFlow/VolumeDichotomy/AmbientSolitonCurvature.lean) · [Earlier work](../projects/Ambient/README.md#earlier-work)

### Splitting and scalar curvature

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

The source treats the scalar-curvature average in a three-fold splitting argument. The splitting hypotheses are part of the input.

[GitHub repository](../projects/Split/README.md) · [Source in Lean](../projects/Split/RicciFlow/VolumeDichotomy/ClosedThreeSplitScalarMean.lean) · [Earlier work](../projects/Split/README.md#earlier-work)

### Sublevel sets and asymptotic volume

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

The project studies sublevel flux, volume asymptotics and model energy bounds. The direct Fang–Li curvature-radius estimate remains open in this edition.

[GitHub repository](../projects/Shrinkers/README.md) · [Source in Lean](../projects/Shrinkers/RicciFlow/Geometry/Metric/RicciSoliton/AsymptoticVolume.lean) · [Earlier work](../projects/Shrinkers/README.md#earlier-work)

### Volume growth of four-dimensional shrinking singularity models

**Conditional Lean result**  
Bennett Chow and Peng Lu

For a connected complete noncompact four-dimensional gradient shrinker arising as a classical singularity model of a closed Ricci flow, the volume ratio is positive and finite or volume grows at most quadratically. The proof assumes Bamler’s Proposition 17.1.

[GitHub repository](../projects/Volume/README.md) · [Source in Lean](../projects/Volume/RicciFlow/VolumeDichotomy/ClassicalDichotomyInTheOriginalShrinkerScale.lean#L40) · [Earlier work](../projects/Volume/README.md#earlier-work)

### Two-radius rigidity

**Selected results formalized in Lean**  
Bennett Chow and the project contributors

For a biaxial soliton with the specified smooth bolt and differentiated conical end, the argument identifies the metric and normalized potential with those of Feldman, Ilmanen and Knopf. The chart and end conditions are inputs.

[GitHub repository](../projects/AC4/README.md) · [Source in Lean](../projects/AC4/TwoRadius.lean#L56) · [Earlier work](../projects/AC4/README.md#earlier-work)

### Uniqueness of the four-dimensional Bryant soliton

**Conditional Lean result**  
Bennett Chow and Peng Lu

The spherical-end argument assumes positive mass rigidity in the smooth and isolated-orbifold cases. The rigidity input is still required.

[GitHub repository](../projects/Bryant/README.md) · [Source in Lean](../projects/Bryant/RicciFlow/Geometry/Metric/RicciSoliton/Bryant/Four/FromPositiveMass.lean) · [Earlier work](../projects/Bryant/README.md#earlier-work)

### Curvature growth of four-dimensional solitons

**Statements only**  
RicciFlow contributors

Chow, Freedman, Shin and Zhang study bounded curvature in the steady case and at most quadratic growth in the shrinking case. Both targets are statements in this edition.

[GitHub repository](../projects/CFSZ/README.md) · [Source in Lean](../projects/CFSZ/RicciFlow/CFSZ/Specifications.lean) · [Earlier work](../projects/CFSZ/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)
