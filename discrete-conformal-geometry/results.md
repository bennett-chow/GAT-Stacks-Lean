[GAT Stacks Lean](../README.md) · [Discrete Conformal Geometry](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-discrete-conformal-geometry)

# Discrete Conformal Geometry in Lean

A triangle turns lengths into angles. In the Euclidean plane the cosine law computes an angle from three lengths. In the upper half-plane the distance formula first converts the coordinates of the vertices into hyperbolic lengths.

## Lengths and angles

<a name="lean-euclidean-cosine-law"></a>

### [The Euclidean cosine law](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/euclidean-geometry.html#euclidean-cosine-law)

**Complete Lean formalization**

Mathlib · Joseph Myers and Manuel Candales

Use the included angle at the middle point. Cycling the three points gives the other two identities.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Triangle.lean#L239) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/euclidean-geometry.html#lean-euclidean-cosine-law)

- [`dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Triangle.lean#L239) in `Triangle.lean`

<a name="lean-euclidean-sine-law"></a>

### [The sine law and the circumradius](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/euclidean-geometry.html#euclidean-sine-law)

**Selected results formalized in Lean**

Mathlib · Joseph Myers

Dividing a side length by the sine of the opposite angle gives the diameter of the circumcircle.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L542) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/euclidean-geometry.html#lean-euclidean-sine-law)

- [`dist_div_sin_angle_eq_two_mul_circumradius`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L542) in `Sphere.lean`

<a name="lean-half-distance"></a>

### [Distance in the upper half-plane](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/hyperbolic-models.html#half-distance)

**Complete Lean formalization**

Mathlib · Yury Kudryashov

The hyperbolic cosine of the distance is one plus the squared Euclidean separation divided by twice the product of the heights.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L66) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/hyperbolic-models.html#lean-half-distance)

- [`cosh_dist`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean#L66) in `Metric.lean`

<a name="lean-heron"></a>

### [Heron’s formula for area](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/incircle.html#heron)

**Selected results formalized in Lean**

Mathlib · Weiyi Wang and Matt Kempster

The square root of the product of the semiperimeter and its three differences with the sides gives the triangle’s area.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L79) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/discrete-conformal-geometry/triangles/incircle.html#lean-heron)

- [`volume_eq_sqrt_mul_sub_mul_sub_mul_sub`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L79) in `Triangle.lean`
- [`_root_.EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L56) in `Triangle.lean`

## Earlier work

We credit the authors named in the linked Mathlib modules and the contributors who ported and maintained them. Each link fixes the source revision.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### mathlib4

```sh
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout --detach a62ec20e90380ba17a25f5695b933b08b582db6b
lake exe cache get
lake build +Mathlib.Geometry.Euclidean.Triangle
lake build +Mathlib.Geometry.Euclidean.Angle.Sphere
lake build +Mathlib.Analysis.Complex.UpperHalfPlane.Metric
lake build +Mathlib.Geometry.Euclidean.Volume.Triangle
```
