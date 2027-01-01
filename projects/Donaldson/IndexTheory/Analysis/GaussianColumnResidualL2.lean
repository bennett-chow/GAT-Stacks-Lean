import IndexTheory.Analysis.SmoothFormL2Bounds
import IndexTheory.Analysis.GaussianColumnEvolution

/-! # L² forcing bounds of a Gaussian column from pointwise residual bounds

The forcing `F s = gaussianColumnResidualForm g o d e he β N s` of a Gaussian column of
two-forms is, as a raw section, the residual of the pointwise heat operator
`L σ x = rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
  metricTwoFormCurvaturePotential g x (σ x)`: `F s q = P' s q - L (P s) q`, where `P s` is
the column and `P' s` its time derivative. This file turns pointwise exterior-metric bounds
of that raw residual and of its images under the pointwise operator into the two L² forcing
hypotheses of the column remainder engine `exists_twoFormHeat_column_remainder_bound`.

## Main results

* `gaussianColumnResidualForm_apply_eq_raw`, `gaussianColumnResidualForm_coe_eq_raw`: the
  forcing is the raw residual `P' s - L (P s)`, pointwise and as a raw section.
* `gaussianColumnDerivForm_apply_eq_deriv`, `gaussianColumnResidualForm_coe_eq_heatResidual`:
  at positive times the derivative form is the time derivative of `bundleGaussianPolynomial`
  and the raw section of the forcing is the left-hand side of the geometric residual
  identities (function form of `gaussianColumnResidualForm_apply_eq_heatResidual`).
* `smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise`,
  `smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise`,
  `smoothFormToAlternatingL2_shiftedHodge_sq_norm_le_of_pointwise_iterates`: pointwise
  bounds for the iterates of the pointwise operators on the raw section of a smooth
  two-form bound the L² classes of the corresponding powers of the Hodge Laplacian.
* `gaussianColumnResidualForm_L2_bounds_of_pointwise`: the two L² forcing bounds from
  pointwise bounds of the raw residual and of its second shifted iterate.
* `gaussianColumnResidualForm_L2_bounds_of_pointwise_iterates`: the same from pointwise
  bounds of the raw residual and of its first three iterates under the pointwise heat
  operator. -/

noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {m : ℕ}

/-- At a positive time the derivative form of the Gaussian column is the time derivative
of the bundle Gaussian polynomial in the fixed fibre. -/
theorem gaussianColumnDerivForm_apply_eq_deriv (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M m) (N : ℕ) {s : ℝ}
    (hs : 0 < s) (q : M) :
    gaussianColumnDerivForm d e he β N s q =
      deriv (fun r => bundleGaussianPolynomial d e (fun j y => β j y) N r q) s :=
  (hasDerivAt_gaussianColumnForm d e he β N hs q).deriv.symm

section Pairing

variable [FiniteDimensional ℝ E]

/-- The exterior metric does not see a sign `(-1)^j`. -/
private theorem metricExteriorInnerAt_neg_one_pow_smul {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (j : ℕ)
    (v : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x ((-1 : ℝ) ^ j • v) ((-1 : ℝ) ^ j • v) =
      metricExteriorInnerAt g x v v := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

end Pairing

section TwoForm

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The forcing is the raw residual.** Pointwise, the forcing of the Gaussian column is
the time derivative of the column minus the pointwise heat operator
`rawBundleConnLap - K` applied to the raw section of the column. -/
theorem gaussianColumnResidualForm_apply_eq_raw (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) (q : M) :
    gaussianColumnResidualForm g o d e he β N s q =
      gaussianColumnDerivForm d e he β N s q -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (fun y => gaussianColumnForm d e he β N s y) q -
          metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q)) := by
  rw [gaussianColumnResidualForm, DifferentialForm.add_apply,
    metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, ← sub_eq_add_neg]

/-- **The forcing is the raw residual, function form.** The raw section of the forcing of
the Gaussian column is the raw residual of the pointwise heat operator. -/
theorem gaussianColumnResidualForm_coe_eq_raw (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (d : ℝ) (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (s : ℝ) :
    (fun y => gaussianColumnResidualForm g o d e he β N s y) =
      fun q => gaussianColumnDerivForm d e he β N s q -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (fun y => gaussianColumnForm d e he β N s y) q -
          metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q)) :=
  funext fun q => gaussianColumnResidualForm_apply_eq_raw g o d e he β N s q

/-- **The forcing is the heat residual, function form.** At a positive time the raw section
of the forcing of the Gaussian column is exactly the left-hand side of the geometric
residual identities of the bundle Gaussian polynomial (function form of
`gaussianColumnResidualForm_apply_eq_heatResidual`). -/
theorem gaussianColumnResidualForm_coe_eq_heatResidual
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) {s : ℝ}
    (hs : 0 < s) :
    (fun y => gaussianColumnResidualForm g o d e he β N s y) =
      fun q => deriv (fun r => bundleGaussianPolynomial d e (fun j y => β j y) N r q) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d e (fun j y => β j y) N s) q -
          metricTwoFormCurvaturePotential g q
            (bundleGaussianPolynomial d e (fun j y => β j y) N s q)) :=
  funext fun q => by
    have h := gaussianColumnResidualForm_apply_eq_raw g o d e he β N s q
    rw [gaussianColumnDerivForm_apply_eq_deriv d e he β N hs q] at h
    exact h

/-- Expansion of the square of a shifted endomorphism. -/
private theorem shifted_sq_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (c : ℝ) (v : V) :
    ((T + c • (LinearMap.id : V →ₗ[ℝ] V)) ^ 2) v =
      (T ^ 2) v + (2 * c) • T v + c ^ 2 • v := by
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  module

/-- Triangle inequality for a three-term combination with a common bound. -/
private theorem norm_shifted_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c B : ℝ} (hc : 0 ≤ c) {a b w : V} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖a + (2 * c) • b + c ^ 2 • w‖ ≤ (1 + c) ^ 2 * B := by
  have h2c : (0 : ℝ) ≤ 2 * c := mul_nonneg zero_le_two hc
  calc ‖a + (2 * c) • b + c ^ 2 • w‖ ≤ ‖a‖ + ‖(2 * c) • b‖ + ‖c ^ 2 • w‖ := norm_add₃_le
    _ = ‖a‖ + 2 * c * ‖b‖ + c ^ 2 * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h2c, Real.norm_of_nonneg (sq_nonneg c)]
    _ ≤ B + 2 * c * B + c ^ 2 * B :=
      add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb h2c))
        (mul_le_mul_of_nonneg_left hw (sq_nonneg c))
    _ = (1 + c) ^ 2 * B := by ring

variable [CompactSpace M]

/-- **Shifted powers.** A pointwise exterior-metric bound for the `j`-th iterate of the
shifted pointwise operator `σ ↦ c σ - (rawBundleConnLap σ - K σ)` on the raw section `ρ`
of a smooth two-form `α` bounds the L² class of `(Δ + c)^j α`. -/
theorem smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ x, metricExteriorInnerAt g x
        (((fun σ y => c • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[j]) ρ x)
        (((fun σ y => c • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α)‖ ^ 2 ≤
      2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C := by
  obtain rfl : (fun y => α y) = ρ := funext hρ
  have h := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g
    (((metricHodgeLaplacianTwoForm g o +
      c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) C
    (fun x => by
      rw [metricHodgeLaplacianTwoForm_add_smul_pow_apply g o c j α x]
      exact hC x)
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  exact h

/-- **Unshifted powers.** A pointwise exterior-metric bound for the `j`-th iterate of the
pointwise heat operator `rawBundleConnLap - K` on the raw section `ρ` of a smooth two-form
`α` bounds the L² class of `Δ^j α`. -/
theorem smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (j : ℕ)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ x, metricExteriorInnerAt g x
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) α)‖ ^ 2 ≤
      2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C := by
  obtain rfl : (fun y => α y) = ρ := funext hρ
  have h := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g
    ((metricHodgeLaplacianTwoForm g o ^ j) α) C
    (fun x => by
      rw [metricHodgeLaplacianTwoForm_pow_apply g o j α x,
        metricExteriorInnerAt_neg_one_pow_smul]
      exact hC x)
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  exact h

/-- **Second shifted power from the unshifted iterates.** If the first three iterates of
the pointwise heat operator `rawBundleConnLap - K` on the raw section `ρ` of a smooth
two-form `α` are pointwise bounded by `C` in the exterior metric, then the L² class of
`(Δ + c)² α` is bounded by `(1 + c)² √(2 vol(M) C)`, for every shift `c ≥ 0`. -/
theorem smoothFormToAlternatingL2_shiftedHodge_sq_norm_le_of_pointwise_iterates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) {c : ℝ} (hc : 0 ≤ c)
    (α : DifferentialForm I M 2) (ρ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hρ : ∀ x, α x = ρ x) (C : ℝ)
    (hC : ∀ j ≤ 2, ∀ x, metricExteriorInnerAt g x
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[j]) ρ x) ≤ C) :
    ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacianTwoForm g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ≤
      (1 + c) ^ 2 *
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C) := by
  have hB (j : ℕ) (hj : j ≤ 2) :
      ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) α)‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * C) :=
    Real.le_sqrt_of_sq_le
      (smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise g o j α ρ hρ C (hC j hj))
  have h0 := hB 0 (Nat.zero_le 2)
  have h1 := hB 1 one_le_two
  have h2 := hB 2 le_rfl
  rw [pow_zero, Module.End.one_apply] at h0
  rw [pow_one] at h1
  rw [shifted_sq_apply, map_add, map_add, map_smul, map_smul]
  exact norm_shifted_sq_le hc h2 h1 h0

/-- **L² forcing bounds from pointwise bounds.** Let `R s = P' s - L (P s)` be the raw
residual of the Gaussian column. If on `0 < s ≤ 1` the residual is pointwise `≤ A₁ s⁴` in
the squared exterior metric and its second iterate under the shifted pointwise operator
`σ ↦ c₀ σ - L σ`, `c₀ = ‖K‖ + 1`, is pointwise `≤ A₁`, then the forcing satisfies the two
L² hypotheses of the column remainder engine with `A = √(2 vol(M) A₁)`. -/
theorem gaussianColumnResidualForm_L2_bounds_of_pointwise
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) (A₁ : ℝ)
    (h0 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q)))
        (gaussianColumnDerivForm d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) ≤
          A₁ * s ^ 4)
    (h2 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) q)
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) q) ≤
          A₁) :
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm g o d e he β N s)‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) *
          s ^ 2) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm g o d e he β N s))‖ ≤
        Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h := smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise g o
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) 0
      (gaussianColumnResidualForm g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw g o d e he β N s) (A₁ * s ^ 4) (h0 s hs)
    rw [pow_zero, Module.End.one_apply] at h
    have h' : ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm g o d e he β N s)‖ ^ 2 ≤
        2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁ * (s ^ 2) ^ 2 :=
      h.trans_eq (by ring)
    have h'' := Real.le_sqrt_of_sq_le h'
    rw [Real.sqrt_mul' _ (sq_nonneg (s ^ 2)), Real.sqrt_sq (sq_nonneg s)] at h''
    exact h''
  · exact Real.le_sqrt_of_sq_le
      (smoothFormToAlternatingL2_shiftedHodge_pow_norm_sq_le_of_pointwise g o
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) 2
        (gaussianColumnResidualForm g o d e he β N s) _
        (gaussianColumnResidualForm_apply_eq_raw g o d e he β N s) A₁ (h2 s hs))

/-- **L² forcing bounds from pointwise bounds of the unshifted iterates.** Let
`R s = P' s - L (P s)` be the raw residual of the Gaussian column and
`L = rawBundleConnLap - K` the pointwise heat operator. If on `0 < s ≤ 1` the residual is
pointwise `≤ A₁ s⁴` in the squared exterior metric and its iterates `L^[j] (R s)`,
`j ≤ 2`, are pointwise `≤ A₁`, then the forcing satisfies the two L² hypotheses of the
column remainder engine with `A = (‖K‖ + 2)² √(2 vol(M) A₁)`. -/
theorem gaussianColumnResidualForm_L2_bounds_of_pointwise_iterates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ) (A₁ : ℝ)
    (h0 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q)))
        (gaussianColumnDerivForm d e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm d e he β N s y) q -
            metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) ≤
          A₁ * s ^ 4)
    (hL : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ j ≤ 2, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y))^[j])
          (fun q => gaussianColumnDerivForm d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) q)
        (((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y))^[j])
          (fun q => gaussianColumnDerivForm d e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm d e he β N s y) q -
              metricTwoFormCurvaturePotential g q (gaussianColumnForm d e he β N s q))) q) ≤
          A₁) :
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm g o d e he β N s)‖ ≤
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 *
          Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) *
          s ^ 2) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖smoothFormToAlternatingL2 g 2 (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm g o d e he β N s))‖ ≤
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 *
          Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁)) := by
  have hK : (0 : ℝ) ≤ ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 := by positivity
  have hone : (1 : ℝ) ≤ (‖alternatingL2TwoFormCurvaturePotential g‖ + 2) ^ 2 :=
    one_le_pow₀ (by linarith)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h := smoothFormToAlternatingL2_hodge_pow_norm_sq_le_of_pointwise g o 0
      (gaussianColumnResidualForm g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw g o d e he β N s) (A₁ * s ^ 4) (h0 s hs)
    rw [pow_zero, Module.End.one_apply] at h
    have h' : ‖smoothFormToAlternatingL2 g 2 (gaussianColumnResidualForm g o d e he β N s)‖ ^ 2 ≤
        2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁ * (s ^ 2) ^ 2 :=
      h.trans_eq (by ring)
    have h'' := Real.le_sqrt_of_sq_le h'
    rw [Real.sqrt_mul' _ (sq_nonneg (s ^ 2)), Real.sqrt_sq (sq_nonneg s)] at h''
    have hnn : 0 ≤ Real.sqrt
        (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * A₁) * s ^ 2 :=
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg s)
    exact h''.trans ((le_mul_of_one_le_left hnn hone).trans_eq (mul_assoc _ _ _).symm)
  · have h := smoothFormToAlternatingL2_shiftedHodge_sq_norm_le_of_pointwise_iterates g o hK
      (gaussianColumnResidualForm g o d e he β N s) _
      (gaussianColumnResidualForm_apply_eq_raw g o d e he β N s) A₁ (hL s hs)
    have hc : (1 : ℝ) + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) =
        ‖alternatingL2TwoFormCurvaturePotential g‖ + 2 := by ring
    rw [hc] at h
    exact h

end TwoForm

end IndexTheory.Analysis
