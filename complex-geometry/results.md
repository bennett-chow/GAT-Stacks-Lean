[GAT Stacks Lean](../README.md) · [Complex Geometry](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-complex-geometry)

# Complex Geometry in Lean

How much of a holomorphic function is determined by its values on a circle? Cauchy’s formula gives an interior value. On a compact Riemann surface, Serre duality describes the obstruction to solving the inhomogeneous Cauchy–Riemann equation.

## Holomorphic functions

<a name="lean-cauchy-integral-formula"></a>

### [Cauchy’s integral formula on a disk](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#cauchy-integral-formula)

**Complete Lean formalization**

Mathlib · Yury Kudryashov

Holomorphy on the disk and continuity on its closure suffice. Integrating around the circle recovers the value at any interior point.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/CauchyIntegral.lean#L570) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#lean-cauchy-integral-formula)

- [`_root_.DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/CauchyIntegral.lean#L570) in `CauchyIntegral.lean`

<a name="lean-liouville-theorem"></a>

### [Liouville’s theorem](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#liouville-theorem)

**Complete Lean formalization**

Mathlib · Yury Kudryashov

A single bound on the range of an entire function forces all its values to agree.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Liouville.lean#L113) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#lean-liouville-theorem)

- [`isConst_of_isBounded`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Liouville.lean#L113) in `Liouville.lean`

<a name="lean-identity-theorem"></a>

### [The identity theorem](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#identity-theorem)

**Complete Lean formalization**

Mathlib · Vincent Beffara and Stefan Kebekus, with Yury Kudryashov

Holomorphic functions on an open set are analytic. On a connected domain, agreement arbitrarily close to a limit point, away from the point itself, implies agreement everywhere.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L234) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#lean-identity-theorem)

- [`eqOn_of_preconnected_of_frequently_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L234) in `IsolatedZeros.lean`
- [`_root_.DifferentiableOn.analyticOnNhd`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/CauchyIntegral.lean#L726) in `CauchyIntegral.lean`

<a name="lean-maximum-modulus"></a>

### [The maximum modulus principle](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#maximum-modulus)

**Selected results formalized in Lean**

Mathlib · Yury Kudryashov, Vincent Beffara and Stefan Kebekus

At an interior local maximum of the modulus, Lean proves constancy on a neighborhood. The identity theorem extends this equality across the domain.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/AbsMax.lean#L351) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/elementary-complex-analysis.html#lean-maximum-modulus)

- [`eventually_eq_of_isLocalMax_norm`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/AbsMax.lean#L351) in `AbsMax.lean`
- [`eqOn_of_preconnected_of_frequently_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L234) in `IsolatedZeros.lean`
- [`_root_.DifferentiableOn.analyticOnNhd`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/CauchyIntegral.lean#L726) in `CauchyIntegral.lean`

<a name="lean-schwarz-lemma"></a>

### [The Schwarz lemma](https://ricciflow.org/threetheorems/complex-geometry/foundations/schwarz-pick.html#schwarz-lemma)

**Complete Lean formalization**

Mathlib · Yury Kudryashov

For a disk map fixing zero, both the norm and the derivative bounds are sharp. The extended difference quotient gives the derivative at zero and the ordinary ratio elsewhere. Equality at either kind of point forces a rotation.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Schwarz.lean#L233) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/schwarz-pick.html#lean-schwarz-lemma)

- [`norm_le_norm_of_mapsTo_ball`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Schwarz.lean#L233) in `Schwarz.lean`
- [`norm_deriv_le_one_of_mapsTo_ball`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Schwarz.lean#L260) in `Schwarz.lean`
- [`affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Complex/Schwarz.lean#L330) in `Schwarz.lean`

## Modular forms

<a name="lean-eisenstein-fourier-formula"></a>

### [The Fourier series of the lattice sum](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/fourier-series-of-weierstrass-lattice-sums.html#eisenstein-fourier-formula)

**Complete Lean formalization**

Mathlib · Chris Birkbeck

In even weight at least four, collecting equal Fourier modes produces the divisor sums. The Lean weight is twice the index used in the reading.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean#L218) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/fourier-series-of-weierstrass-lattice-sums.html#lean-eisenstein-fourier-formula)

- [`tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean#L218) in `QExpansion.lean`

<a name="lean-delta-formula"></a>

### [The zeros of the modular discriminant](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/zeros-of-the-modular-discriminant.html#delta-formula)

**Complete Lean formalization**

Mathlib · Chris Birkbeck

The formula in the graded ring identifies the discriminant. Its values in the upper half-plane are nonzero and its expansion at the cusp has order one.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L120) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/zeros-of-the-modular-discriminant.html#lean-delta-formula)

- [`discriminant_eq_E₄_cube_sub_E₆_sq_graded`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L120) in `GradedRing.lean`
- [`discriminant_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/Discriminant.lean#L120) in `Discriminant.lean`
- [`discriminant_qExpansion_order`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L120) in `DimensionFormula.lean`

<a name="lean-cusp-division"></a>

### [Division by the modular discriminant](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/zeros-of-the-modular-discriminant.html#cusp-division)

**Complete Lean formalization**

Mathlib · Chris Birkbeck

Dividing a cusp form by the discriminant lowers its weight by twelve. In weight twelve every cusp form is a scalar multiple of the discriminant.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L62) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/zeros-of-the-modular-discriminant.html#lean-cusp-division)

- [`discriminantEquiv`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L62) in `DimensionFormula.lean`
- [`cuspForm_eq_discriminant_mul`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L108) in `DimensionFormula.lean`
- [`CuspForm.rank_eq_one_of_weight_eq_twelve`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L161) in `DimensionFormula.lean`
- [`CuspForm.exists_smul_discriminant_of_weight_eq_twelve`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L165) in `DimensionFormula.lean`

<a name="lean-graded-ring"></a>

### [The graded ring of level-one modular forms](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/modular-forms-generated-by-eisenstein-series.html#graded-ring)

**Complete Lean formalization**

Mathlib · Chris Birkbeck

Evaluation at the weight-four and weight-six Eisenstein series gives an algebra isomorphism. Injectivity rules out a polynomial relation.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L367) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/complex-algebraic-geometry/modular-forms-generated-by-eisenstein-series.html#lean-graded-ring)

- [`mvPolynomialEquiv`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L367) in `GradedRing.lean`
- [`mvPolynomialEquiv_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L372) in `GradedRing.lean`
- [`algebraicIndependent_E₄_E₆`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L360) in `GradedRing.lean`

## The Green operator

<a name="lean-green-operator"></a>

### [The Green operator on smooth forms](https://ricciflow.org/threetheorems/complex-geometry/kahler-geometry/hodge-green-operator.html#green-operator)

**Selected results formalized in Lean**

Ayush Khaitan, with the IndexTheory and DifferentialGeometry contributors

In either order, composing the Laplacian and the Green operator subtracts the harmonic projection from a smooth form.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms) · [Results in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/SmoothHodgeGreen.lean#L132) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/kahler-geometry/hodge-green-operator.html#lean-green-operator)

- [`metricHodgeLaplacian_green`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/SmoothHodgeGreen.lean#L132) in `SmoothHodgeGreen.lean`
- [`smoothHodgeGreen_laplacian`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/SmoothHodgeGreen.lean#L146) in `SmoothHodgeGreen.lean`
- [`smoothHodgeGreen_unique`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/SmoothHodgeGreen.lean#L264) in `SmoothHodgeGreen.lean`

## Compact Riemann surfaces

<a name="lean-serre-duality"></a>

### [Serre duality on a curve](https://ricciflow.org/threetheorems/complex-geometry/holomorphic-vector-bundles/serre-duality-on-curves.html#serre-duality)

**Complete Lean formalization**

Claude, operated by Züri Bar Yochay at Tarab AI

For the dual bundle twisted by the canonical line, the integral pairing identifies the first cohomology with the dual of the space of sections. Reversing the two one-forms changes the sign and leaves the vanishing criterion unchanged.

[GitHub repository](https://github.com/tarab-ai/geomlib/tree/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d) · [Theorem in Lean](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/SerreDuality.lean#L570) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geomlib-curves) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/holomorphic-vector-bundles/serre-duality-on-curves.html#lean-serre-duality)

- [`serreDuality`](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/SerreDuality.lean#L570) in `SerreDuality.lean`
- [`serreDuality_mk`](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/SerreDuality.lean#L574) in `SerreDuality.lean`
- [`ker_integralPairing`](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/SerreDuality.lean#L554) in `SerreDuality.lean`

<a name="lean-riemann-roch"></a>

### [Riemann–Roch for line bundles](https://ricciflow.org/threetheorems/complex-geometry/holomorphic-vector-bundles/riemann-roch-on-curves.html#riemann-roch)

**Complete Lean formalization**

Claude, operated by Züri Bar Yochay at Tarab AI

Take the Serre partner to be the bundle of homomorphisms into the canonical line. The genus here is the complex dimension of the space of holomorphic one-forms.

[GitHub repository](https://github.com/tarab-ai/geomlib/tree/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d) · [Theorem in Lean](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/LineBundle.lean#L640) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geomlib-curves) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/holomorphic-vector-bundles/riemann-roch-on-curves.html#lean-riemann-roch)

- [`finrank_sections_sub_eq_degree`](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/LineBundle.lean#L640) in `LineBundle.lean`
- [`finrank_cohomologyOne`](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/Geomlib/Hodge/SerreDuality.lean#L580) in `SerreDuality.lean`

## Fourier coefficients

<a name="lean-fourier-uniqueness"></a>

### [Fourier coefficients on a real torus](https://ricciflow.org/threetheorems/complex-geometry/foundations/fourier-uniqueness.html#fourier-uniqueness)

**Selected results formalized in Lean**

Mathlib · David Loeffler

The Fourier series of a square-integrable function converges in mean square. Passing from a continuous function to its square-integrable class preserves its coefficients. The reading proves uniform convergence for the stated averages.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L288) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/complex-geometry/foundations/fourier-uniqueness.html#lean-fourier-uniqueness)

- [`hasSum_mFourier_series_L2`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L288) in `AddCircleMulti.lean`
- [`mFourierCoeff_toLp`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L314) in `AddCircleMulti.lean`

## Earlier work

We credit the authors named in the linked Mathlib modules and the contributors who ported and maintained them. Each link fixes the source revision.

The [Forms project](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/README.md) describes Ayush Khaitan’s construction of the Hodge operators and the contributions of the IndexTheory, DifferentialGeometry and Mathlib communities.

The [Geomlib authorship statement](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/README.md) identifies Claude as the author and Züri Bar Yochay as the operator. Geomlib builds on Mathlib.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### mathlib4

```sh
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout --detach a62ec20e90380ba17a25f5695b933b08b582db6b
lake exe cache get
lake build +Mathlib.Analysis.Complex.CauchyIntegral
lake build +Mathlib.Analysis.Complex.Liouville
lake build +Mathlib.Analysis.Analytic.IsolatedZeros
lake build +Mathlib.Analysis.Complex.AbsMax
lake build +Mathlib.Analysis.Complex.Schwarz
lake build +Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
lake build +Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
lake build +Mathlib.NumberTheory.ModularForms.Discriminant
lake build +Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
lake build +Mathlib.Analysis.Fourier.AddCircleMulti
```

### Forms

The [source edition](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/README.md) includes the source hashes and dependency information.

```sh
git clone https://github.com/bennett-chow/GAT-Stacks-Lean.git
cd GAT-Stacks-Lean
git checkout --detach 846d224ca8169c2bec0afbc5000ed096e340b6f0
cd projects/Forms
lake build +IndexTheory.Hodge.SmoothHodgeGreen
```

### geomlib

Geomlib uses SHA-256 Git objects. Use a Git version that supports this repository format and follow the [project setup](https://github.com/tarab-ai/geomlib/blob/ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d/README.md#use).

```sh
git clone https://github.com/tarab-ai/geomlib.git
cd geomlib
git checkout --detach ec3ec0b687a92836b23a3ae8128fc96bdc8e4a6b128c46ff1703e8ba39f1ef5d
lake exe cache get
lake build +Geomlib.Hodge.SerreDuality
lake build +Geomlib.Hodge.LineBundle
```
