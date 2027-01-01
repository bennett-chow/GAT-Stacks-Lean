import IndexTheory.Analysis.TwoFormHeatKernel3
import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Analysis.TwoFormHeatColumnRemainder
import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Analysis.HodgeLaplacianTwoFormL2

/-!
# Heat-column remainder bounds for two-forms on closed three-manifolds

Three-dimensional versions of the Sobolev, pointwise and Duhamel bounds for the two-form heat
semigroup, the pointwise identity of the two-form Hodge Laplacian with the connection Laplacian
minus curvature, convergence of the heat flow to its initial data, and the heat-column remainder
bound.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

section PortL2Hodge3
open DifferentialGeometry.Integral.L2
namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Every actual smooth two-form belongs to the operator domain. -/
theorem smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 α ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α),
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α⟩

/-- On actual smooth forms the realization is the differential Hodge Laplacian. -/
theorem hodgeLaplacianTwoFormL2_smoothFormToAlternatingL23
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    hodgeLaplacianTwoFormL2 g
        ⟨smoothFormToAlternatingL2 g 2 α,
          smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o α⟩ =
      smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α) := by
  let f := smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)
  have hcore : twoFormCurvatureShiftedResolvent g f = smoothFormToAlternatingL2 g 2 α :=
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
  have h := hodgeLaplacianTwoFormL2_apply_resolvent g f
  have harg :
      (⟨twoFormCurvatureShiftedResolvent g f,
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨smoothFormToAlternatingL2 g 2 α,
        smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o α⟩ :=
    Subtype.ext hcore
  rw [harg, hcore] at h
  rw [h]
  simp only [f, map_add, map_smul, add_sub_cancel_right]

end Analysis

end PortL2Hodge3

section PortTwoFormHeatSobolevBounds
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis
private theorem semigroup_pow_TwoFormHeatSobolevBounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : BoundedC0Semigroup X) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    S s ^ n = S (n * s) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, S.apply_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', ih]
    have he : ((n + 1 : ℕ) : ℝ) * s = s + n * s := by push_cast; ring
    rw [he, S.apply_add s (n * s) hs (mul_nonneg (Nat.cast_nonneg n) hs)]
    rfl

private theorem diagonal_sub_repr_TwoFormHeatSobolevBounds {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ι ℝ X)
    (S D : X →L[ℝ] X) (r : ι → ℝ) (c t : ℝ)
    (hS : ∀ f i, b.repr (S f) i = Real.exp (-(r i - c) * t) * b.repr f i)
    (hD : ∀ f i, b.repr (D f) i = (-(r i - c) * Real.exp (-(r i - c) * t)) * b.repr f i)
    (f : X) (i : ι) :
    b.repr ((c • S - D) f) i = r i * Real.exp (-(r i - c) * t) * b.repr f i := by
  change b.repr (c • S f - D f) i = _
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hS, hD]
  ring

private theorem diagonal_product_TwoFormHeatSobolevBounds {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ι ℝ X)
    (R B S : X →L[ℝ] X) (r w : ι → ℝ)
    (hR : ∀ f i, b.repr (R f) i = r i * b.repr f i)
    (hB : ∀ f i, b.repr (B f) i = (r i)⁻¹ * w i * b.repr f i)
    (hS : ∀ f i, b.repr (S f) i = w i * b.repr f i)
    (hr : ∀ i, r i ≠ 0) : R * B = S := by
  ext f
  apply b.repr.injective
  ext i
  change b.repr (R (B f)) i = b.repr (S f) i
  rw [hR, hB, hS, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hr i), one_mul]

private theorem shifted_derivative_norm_TwoFormHeatSobolevBounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S D : X →L[ℝ] X) (c d : ℝ) (hc : 0 ≤ c)
    (hS : ‖S‖ ≤ 1) (hD : ‖D‖ ≤ d) : ‖c • S - D‖ ≤ c + d := by
  calc
    _ ≤ ‖c • S‖ + ‖D‖ := norm_sub_le _ _
    _ = c * ‖S‖ + ‖D‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * 1 + d := add_le_add (mul_le_mul_of_nonneg_left hS hc) hD
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private def inverseHeatFactor_TwoFormHeatSobolevBounds (s : ℝ) (hs : 0 < s) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup3 g o s -
    twoFormHeatSemigroupDeriv3 g o s hs

private theorem inverseHeatFactor_repr_TwoFormHeatSobolevBounds (s : ℝ) (hs : 0 < s)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Module.End.Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (Module.End.eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr (inverseHeatFactor_TwoFormHeatSobolevBounds g o s hs f) i =
      (i.1 : ℝ)⁻¹ * Real.exp
        (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact diagonal_sub_repr_TwoFormHeatSobolevBounds (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormHeatSemigroup3 g o s) (twoFormHeatSemigroupDeriv3 g o s hs)
    (fun j => (j.1 : ℝ)⁻¹) (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) s
    (twoFormHeatSemigroup_repr_apply3 g o hs.le)
    (abstractSpectralSemigroupDeriv_repr_apply
      (twoFormCurvatureShiftedResolventEigenbasis g)
      (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
      (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o j.1.property)
      hs) f i

private theorem resolvent_mul_inverseHeatFactor_TwoFormHeatSobolevBounds (s : ℝ) (hs : 0 < s) :
    twoFormCurvatureShiftedResolvent g * inverseHeatFactor_TwoFormHeatSobolevBounds g o s hs =
      twoFormHeatSemigroup3 g o s := by
  exact diagonal_product_TwoFormHeatSobolevBounds (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (inverseHeatFactor_TwoFormHeatSobolevBounds g o s hs)
    (twoFormHeatSemigroup3 g o s) (fun i => (i.1 : ℝ))
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s))
    (twoFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr_TwoFormHeatSobolevBounds g o s hs)
    (twoFormHeatSemigroup_repr_apply3 g o hs.le)
    (fun i => ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))

private theorem resolvent_commute_inverseHeatFactor_TwoFormHeatSobolevBounds (s : ℝ) (hs : 0 < s) :
    Commute (twoFormCurvatureShiftedResolvent g) (inverseHeatFactor_TwoFormHeatSobolevBounds g o s hs) :=
  (twoFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply _ _
    (fun i => (i.1 : ℝ))
    (fun i => (i.1 : ℝ)⁻¹ * Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s))
    (twoFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr_TwoFormHeatSobolevBounds g o s hs)

private theorem inverseHeatFactor_opNorm_le_TwoFormHeatSobolevBounds (s : ℝ) (hs : 0 < s) :
    ‖inverseHeatFactor_TwoFormHeatSobolevBounds g o s hs‖ ≤
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) + 1 / s := by
  let : NormedAddCommGroup (TensorL2 0 2 g) := inferInstance
  let : NormedSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : InnerProductSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 2).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 2).range := inferInstance
  have hd : ‖twoFormHeatSemigroupDeriv3 g o s hs‖ ≤ 1 / (Real.exp 1 * s) :=
    abstractSpectralSemigroupDerivCLM_opNorm_le _ _ s hs
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hd' : ‖twoFormHeatSemigroupDeriv3 g o s hs‖ ≤ 1 / s :=
    hd.trans (one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le he))
  exact shifted_derivative_norm_TwoFormHeatSobolevBounds (twoFormHeatSemigroup3 g o s)
    (twoFormHeatSemigroupDeriv3 g o s hs) _ _
    (add_nonneg (alternatingL2TwoFormCurvaturePotential g).opNorm_nonneg zero_le_one)
    ((twoFormHeatSemigroup3 g o).opNorm_le_one s hs.le) hd'

private theorem heat_power_factorization_TwoFormHeatSobolevBounds (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (twoFormCurvatureShiftedResolvent g ^ n) *
      (inverseHeatFactor_TwoFormHeatSobolevBounds g o (t / n) (div_pos ht (by exact_mod_cast hn)) ^ n) =
        twoFormHeatSemigroup3 g o t := by
  have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hn)
  rw [← (resolvent_commute_inverseHeatFactor_TwoFormHeatSobolevBounds g o (t / n) hs).mul_pow,
    resolvent_mul_inverseHeatFactor_TwoFormHeatSobolevBounds, semigroup_pow_TwoFormHeatSobolevBounds _ hs.le]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- At each finite even Sobolev order, actual heat flow has a uniform
small-time bound with rate t⁻ⁿ. The constants depend on the metric and order,
not on the time or the alternating L² input. -/
theorem exists_twoFormHeatSemigroup_sobolev_bound3 (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ f : (tensorL2AlternatingProjection g 2).range,
        ∃ u : TensorHs g 0 2 ((2 * n : ℕ) : ℝ),
          tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
            (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
              (twoFormHeatSemigroup3 g o t f : TensorL2 0 2 g) ∧
          ‖u‖ ≤ (C / t ^ n) * ‖f‖ := by
  let : NormedAddCommGroup (TensorL2 0 2 g) := inferInstance
  let : NormedSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : InnerProductSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 2).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 2).range := inferInstance
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let A := twoFormCurvatureShiftedResolventPowerHs g n
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  by_cases hn : n = 0
  · subst n
    refine ⟨‖A‖, A.opNorm_nonneg, fun t ht _ f => ⟨A (twoFormHeatSemigroup3 g o t f), ?_, ?_⟩⟩
    · simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
        twoFormCurvatureShiftedResolventPowerHs_toL2 g 0 (twoFormHeatSemigroup3 g o t f)
    · simpa only [pow_zero, div_one] using
        (A.le_opNorm (twoFormHeatSemigroup3 g o t f)).trans
          (mul_le_mul_of_nonneg_left ((twoFormHeatSemigroup3 g o).norm_apply_le ht.le f) A.opNorm_nonneg)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨‖A‖ * (c + n) ^ n, by positivity, fun t ht ht1 f => ?_⟩
    have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hnpos)
    let B := inverseHeatFactor_TwoFormHeatSobolevBounds g o (t / n) hs
    refine ⟨A ((B ^ n) f), ?_, ?_⟩
    · rw [twoFormCurvatureShiftedResolventPowerHs_toL2]
      exact congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
        (tensorL2AlternatingProjection g 2).range => (L f : TensorL2 0 2 g))
        (heat_power_factorization_TwoFormHeatSobolevBounds g o n hnpos ht)
    · have hB : ‖B‖ ≤ (c + n) / t := by
        apply (inverseHeatFactor_opNorm_le_TwoFormHeatSobolevBounds g o (t / n) hs).trans
        have hc : 0 ≤ c := by dsimp [c]; positivity
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        rw [one_div_div]
        apply (le_div_iff₀ ht).mpr
        have hct := mul_le_mul_of_nonneg_left ht1 hc
        field_simp
        nlinarith
      calc
        _ ≤ ‖A‖ * ‖(B ^ n) f‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (‖B ^ n‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((B ^ n).le_opNorm f) A.opNorm_nonneg
        _ ≤ ‖A‖ * (‖B‖ ^ n * ‖f‖) := by gcongr; exact norm_pow_le' B hnpos
        _ ≤ ‖A‖ * (((c + n) / t) ^ n * ‖f‖) := by gcongr
        _ = _ := by rw [div_pow]; ring

end Analysis

end PortTwoFormHeatSobolevBounds


section PortTwoFormHeatSmoothInputBound
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- Powers of the actual resolvent invert the corresponding shifted Hodge
operator powers on every smooth form. -/
theorem twoFormCurvatureShiftedResolvent_pow_smoothForm3 (n : ℕ) (α : DifferentialForm I M 2) :
    (twoFormCurvatureShiftedResolvent g ^ n)
      (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)) =
      smoothFormToAlternatingL2 g 2 α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ']
    change (twoFormCurvatureShiftedResolvent g ^ n)
      (twoFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 2
          (metricHodgeLaplacian3Two g o
              (((metricHodgeLaplacian3Two g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α) +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (((metricHodgeLaplacian3Two g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)))) = _
    rw [twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two]
    exact ih

/-- Every even Sobolev norm of heat flow from a smooth form is uniformly
bounded for all nonnegative times by a fixed shifted Hodge derivative of
that same initial form. There is no singular factor at time zero. -/
theorem exists_twoFormHeatSemigroup_smoothInput_sobolev_bound3 (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ α : DifferentialForm I M 2,
      ∃ u : TensorHs g 0 2 ((2 * n : ℕ) : ℝ),
        tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
          (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
          (twoFormHeatSemigroup3 g o t (smoothFormToAlternatingL2 g 2 α) : TensorL2 0 2 g) ∧
        ‖u‖ ≤ C * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let A := twoFormCurvatureShiftedResolventPowerHs g n
  refine ⟨‖A‖, A.opNorm_nonneg, fun t ht α => ?_⟩
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacian3Two g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  refine ⟨A (twoFormHeatSemigroup3 g o t z), ?_, ?_⟩
  · rw [twoFormCurvatureShiftedResolventPowerHs_toL2]
    have hcomm := (twoFormHeatSemigroup_commute_resolvent3 g o ht).symm.pow_left n
    have he := congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range => L z) hcomm.eq
    change (twoFormCurvatureShiftedResolvent g ^ n) (twoFormHeatSemigroup3 g o t z) =
      twoFormHeatSemigroup3 g o t ((twoFormCurvatureShiftedResolvent g ^ n) z) at he
    rw [he, twoFormCurvatureShiftedResolvent_pow_smoothForm3]
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((twoFormHeatSemigroup3 g o).norm_apply_le ht z) A.opNorm_nonneg)

end Analysis

end PortTwoFormHeatSmoothInputBound


section PortTwoFormHeatPointwiseBounds
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

include o in
private theorem pointwise_tensor_hs4_TwoFormHeatPointwiseBounds [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq g 0 2 x (S.toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 2 4 S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 2
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 4
  refine ⟨C₀ * C₁, by positivity, fun S x => ?_⟩
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj := hjet S
  change (∑ j ∈ Finset.range 5, ‖iteratedCovGrad g 0 2 j S‖) ≤
    C₁ * ‖ccTensorToHs g 2 4 S‖ at hj
  have hj' : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖) ≤
      C₁ * ‖ccTensorToHs g 2 4 S‖ := by
    apply le_trans ?_ hj
    conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖ ^ 2) ≤
      (C₁ * ‖ccTensorToHs g 2 4 S‖) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj' 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * ‖ccTensorToHs g 2 4 S‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 3 ≤ 4 by norm_num)) (fun _ _ _ => sq_nonneg _)).trans hsum)
        (sq_nonneg _))
    _ = _ := by ring

/-- For small positive times, heat flow has a t⁻² pointwise tensor-norm
bound, uniform over the entire manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)).toSection x) ≤
            (C / t ^ 2) ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4_TwoFormHeatPointwiseBounds g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_twoFormHeatSemigroup_sobolev_bound3 g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht ht1 f x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht ht1 f
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)
  have hrepr : ccTensorToHs g 2 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o t ht f)
  have hp := hpoint S x
  rw [hrepr] at hp
  calc
    _ ≤ C₀ ^ 2 * ((C₁ / t ^ 2) * ‖f‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))
    _ = _ := by ring

/-- Heat flow from a smooth form has a pointwise bound independent of positive
time, controlled by two powers of the actual shifted Hodge Laplacian of that
same initial form. -/
theorem exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t)
      (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4_TwoFormHeatPointwiseBounds g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_twoFormHeatSemigroup_smoothInput_sobolev_bound3 g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht α x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht.le α
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht
    (smoothFormToAlternatingL2 g 2 α))
  have hrepr : ccTensorToHs g 2 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o t ht _)
  have hp := hpoint S x
  rw [hrepr] at hp
  exact (hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))).trans_eq (by ring)

end Analysis

end PortTwoFormHeatPointwiseBounds


section PortTwoFormHeatDuhamelBounds
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis
private theorem metric_integral_bound_TwoFormHeatDuhamelBounds {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V)
    (f : ℝ → V) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hf : IntervalIntegrable f volume 0 t)
    (hb : ∀ s ∈ Set.Ioc 0 t, D.inner (f s) (f s) ≤ B ^ 2) :
    D.inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤ (B * t) ^ 2 := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (v : V) : D.inner v v = ‖e v‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hc : e (∫ s in 0..t, f s) = ∫ s in 0..t, e (f s) :=
    (e.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm
  rw [hn, hc]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := B) (f := fun s => e (f s)) (by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact (sq_le_sq₀ (norm_nonneg _) hB).mp (by simpa only [hn] using hb s hs))
  simpa only [sub_zero, abs_of_nonneg ht] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form_TwoFormHeatDuhamelBounds (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      (twoFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    twoFormMetricData_inner, heval]
  rfl

/-- The Duhamel correction is O(t), uniformly in the output point, when the
same smooth forcing has an O(s²) L² bound and a uniform fourth-order shifted
Hodge bound. This estimate does not assert that a geometric parametrix supplies
these forcing bounds or identify the correction with a kernel remainder. -/
theorem exists_twoFormHeat_duhamel_fiberNormSq_bound3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (F : ℝ → DifferentialForm I M 2)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (F s))‖ ≤ A) → ∀ x : M,
      let f := fun s => if hs : 0 < t - s then
        smoothTwoFormHeatSemigroup3 g o (t - s) hs (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0
      IntervalIntegrable f volume 0 t →
      (twoFormMetricData g x).inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound3 g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound3 g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun A hA F t ht ht1 hF hLF x hf => ?_⟩
  apply metric_integral_bound_TwoFormHeatDuhamelBounds (twoFormMetricData g x) _ ht.le
    (mul_nonneg (add_nonneg hC₀ hC₁) hA) hf
  intro s hs
  by_cases hst : s < t
  · have hr : 0 < t - s := sub_pos.mpr hst
    rw [dite_eq_left hr]
    rw [← tensor_fiber_form_TwoFormHeatDuhamelBounds]
    have hs0 : 0 ≤ s := hs.1.le
    have hr1 : t - s ≤ 1 := by linarith [hs.1]
    by_cases hsmall : s ≤ t - s
    · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 2 (F s)) x
      have hb := hF s ⟨hs.1, hst⟩
      have hratio : (C₀ / (t - s) ^ 2) * (A * s ^ 2) ≤ C₀ * A := by
        have hsquare := pow_le_pow_left₀ hs0 hsmall 2
        calc
          _ = (C₀ * A) * (s ^ 2 / (t - s) ^ 2) := by ring
          _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (sq_pos_of_pos hr)).mpr hsquare) (mul_nonneg hC₀ hA)
          _ = _ := mul_one _
      calc
        _ ≤ (C₀ / (t - s) ^ 2) ^ 2 * (A * s ^ 2) ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = ((C₀ / (t - s) ^ 2) * (A * s ^ 2)) ^ 2 := by ring
        _ ≤ (C₀ * A) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₀ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hA) 2
    · have hbase := hlate (t - s) hr (F s) x
      have hb := hLF s ⟨hs.1, hst⟩
      calc
        _ ≤ C₁ ^ 2 * A ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = (C₁ * A) ^ 2 := by ring
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₁ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA) 2
  · have he : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    rw [dite_eq_right (show ¬ (0 : ℝ) < t - t by linarith)]
    simpa only [MetricFiberData.inner, map_zero, LinearMap.zero_apply] using
      (sq_nonneg ((C₀ + C₁) * A))

end Analysis

end PortTwoFormHeatDuhamelBounds


section PortHodgeLaplacianConnectionBridge
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private theorem neg_neg_one_pow_smul_HodgeLaplacianConnectionBridge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (j : ℕ) (T : V) : -((-1 : ℝ) ^ j • T) = (-1 : ℝ) ^ (j + 1) • T := by
  rw [pow_succ, mul_neg_one, neg_smul]

private theorem shifted_sq_expand_HodgeLaplacianConnectionBridge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (A B w : V) :
    (-1 : ℝ) ^ 2 • A + c • -B + c • (-B + c • w) = A - (2 * c) • B + c ^ 2 • w := by
  module

/-- **Pointwise Weitzenböck bridge.** The Hodge Laplacian of a smooth two-form is, at
every point, minus the bundle connection Laplacian of the alternating Levi-Civita
connection plus the curvature potential. -/
theorem metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M) :
    metricHodgeLaplacian3Two g o α x =
      -(rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
        metricTwoFormCurvaturePotential g x (α x)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 2 => T x v)
    (metricHodgeLaplacian3Two_weitzenbock g o α)
  change metricHodgeLaplacian3Two g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        metricTwoFormCurvaturePotential g x (α x) v at hw
  have hr := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_multilinear_eq_roughLap0SField g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x)
  have hc := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_alternating_toContinuousMultilinearMap g (LeviCivita g) 2 α x)
  change rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x v =
    rawBundleConnLap g ((LeviCivita g).multilinear 2)
      (fun y => (α y).toContinuousMultilinearMap) x v at hc
  change rawBundleConnLap g ((LeviCivita g).multilinear 2)
      (fun y => (α y).toContinuousMultilinearMap) x v =
    roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v at hr
  change _ = -(rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x v -
    metricTwoFormCurvaturePotential g x (α x) v)
  rw [hw, hc, hr]
  ring

/-- The pointwise heat operator `rawBundleConnLap - K` applied to the raw section of a
smooth two-form is minus the Hodge Laplacian of that form. -/
theorem rawBundleConnLap_sub_potential_eq_neg_metricHodgeLaplacianTwoForm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
        metricTwoFormCurvaturePotential g x (α x) =
      -(metricHodgeLaplacian3Two g o α x) := by
  rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3, neg_neg]

/-- **Iterates, function form.** The raw section of a power of the shifted Hodge
Laplacian `Δ + c` on a smooth two-form is the corresponding iterate of the shifted
pointwise operator `σ ↦ c σ - (rawBundleConnLap σ - K σ)` on its raw section. -/
theorem metricHodgeLaplacianTwoForm_add_smul_pow_coe3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) :
    (fun x => (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) x) =
      ((fun σ y => c • σ y -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[j]) (fun y => α y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext x
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, DifferentialForm.add_apply, DifferentialForm.smul_apply,
      metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3, neg_add_eq_sub]

/-- **Iterates.** Powers of the shifted Hodge Laplacian `Δ + c` on smooth two-forms are,
pointwise, the iterates of the shifted pointwise operator
`σ ↦ c σ - (rawBundleConnLap σ - K σ)` used by the heat-parametrix development. -/
theorem metricHodgeLaplacianTwoForm_add_smul_pow_apply3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ) (j : ℕ)
    (α : DifferentialForm I M 2) (x : M) :
    (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j) α) x =
      ((fun σ y => c • σ y -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[j]) (fun y => α y) x :=
  congrFun (metricHodgeLaplacianTwoForm_add_smul_pow_coe3 g o c j α) x

/-- **Iterates without shift, function form.** Iterating the pointwise heat operator
`rawBundleConnLap - K` on the raw section of a smooth two-form gives the raw section of
`(-1)^j` times the corresponding power of the Hodge Laplacian. -/
theorem iterate_rawBundleConnLap_sub_potential_coe3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (j : ℕ)
    (α : DifferentialForm I M 2) :
    ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
        metricTwoFormCurvaturePotential g y (σ y))^[j]) (fun y => α y) =
      fun x => ((-1 : ℝ) ^ j • (metricHodgeLaplacian3Two g o ^ j) α) x := by
  induction j with
  | zero =>
    funext x
    simp only [pow_zero, one_smul, Module.End.one_apply, Function.iterate_zero, id_eq]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    refine (rawBundleConnLap_sub_potential_eq_neg_metricHodgeLaplacianTwoForm3 g o _ x).trans ?_
    rw [map_smul, pow_succ' (metricHodgeLaplacian3Two g o) j, Module.End.mul_apply,
      DifferentialForm.smul_apply, DifferentialForm.smul_apply]
    exact neg_neg_one_pow_smul_HodgeLaplacianConnectionBridge j _

/-- **Iterates without shift.** Powers of the Hodge Laplacian on smooth two-forms are,
pointwise, `(-1)^j` times the iterates of the pointwise heat operator
`rawBundleConnLap - K`. -/
theorem metricHodgeLaplacianTwoForm_pow_apply3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (j : ℕ)
    (α : DifferentialForm I M 2) (x : M) :
    ((metricHodgeLaplacian3Two g o ^ j) α) x =
      (-1 : ℝ) ^ j • ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
        metricTwoFormCurvaturePotential g y (σ y))^[j]) (fun y => α y) x := by
  have h := congrFun (iterate_rawBundleConnLap_sub_potential_coe3 g o j α) x
  have hs : (-1 : ℝ) ^ j • ((-1 : ℝ) ^ j • (metricHodgeLaplacian3Two g o ^ j) α) =
      (metricHodgeLaplacian3Two g o ^ j) α := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [h]
  exact (congrArg (fun β : DifferentialForm I M 2 => β x) hs).symm

/-- **Second power of the shifted Hodge Laplacian.** Pointwise expansion of
`(Δ + c)²` on a smooth two-form in the iterates of the pointwise heat operator
`L = rawBundleConnLap - K`: it is `L² α - 2c L α + c² α`. -/
theorem metricHodgeLaplacianTwoForm_add_smul_sq_apply3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : ℝ)
    (α : DifferentialForm I M 2) (x : M) :
    (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) x =
      ((fun σ y => rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y))^[2]) (fun y => α y) x -
        (2 * c) • (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
          metricTwoFormCurvaturePotential g x (α x)) +
        c ^ 2 • α x := by
  have h2 := metricHodgeLaplacianTwoForm_pow_apply3 g o 2 α x
  have h1 := metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub3 g o α x
  rw [pow_two (metricHodgeLaplacian3Two g o), Module.End.mul_apply] at h2
  have hΛ : (((metricHodgeLaplacian3Two g o +
        c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) x =
      metricHodgeLaplacian3Two g o (metricHodgeLaplacian3Two g o α) x +
        c • metricHodgeLaplacian3Two g o α x +
        c • (metricHodgeLaplacian3Two g o α x + c • α x) := by
    simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, DifferentialForm.add_apply,
      DifferentialForm.smul_apply]
  rw [hΛ, h2, h1]
  exact shifted_sq_expand_HodgeLaplacianConnectionBridge c _ _ _

end PortHodgeLaplacianConnectionBridge


section PortTwoFormHeatInitialConvergence
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
variable [NeZero (Module.finrank ℝ E)]

private theorem smooth_initial_resolvent_lift_TwoFormHeatInitialConvergence (n : ℕ) (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolventPowerHs g n
      (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)) =
      ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α) := by
  apply tensorHsToL2_injective (by positivity)
  rw [twoFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs,
    twoFormCurvatureShiftedResolvent_pow_smoothForm3]
  rfl

private theorem smooth_heat_resolvent_lift_TwoFormHeatInitialConvergence (n : ℕ) (α : DifferentialForm I M 2)
    (t : ℝ) (ht : 0 < t) :
    twoFormCurvatureShiftedResolventPowerHs g n
      (twoFormHeatSemigroup3 g o t (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α))) =
      ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
        (smoothFormToTensor g
          (smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α))) := by
  apply tensorHsToL2_injective (by positivity)
  rw [twoFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs]
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacian3Two g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  have hcomm := (twoFormHeatSemigroup_commute_resolvent3 g o ht.le).symm.pow_left n
  have he := congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range => L z) hcomm.eq
  change (twoFormCurvatureShiftedResolvent g ^ n) (twoFormHeatSemigroup3 g o t z) =
    twoFormHeatSemigroup3 g o t ((twoFormCurvatureShiftedResolvent g ^ n) z) at he
  rw [twoFormCurvatureShiftedResolvent_pow_smoothForm3] at he
  exact (congrArg Subtype.val he).trans
    (congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o t ht
      (smoothFormToAlternatingL2 g 2 α))).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat flow from a smooth two-form converges to that same form in every
nonnegative even Sobolev order as positive time tends to zero. The extension at
nonpositive times is the initial form and does not change the one-sided limit. -/
theorem tendsto_smoothTwoFormHeatSemigroup_toHs_zero3 (n : ℕ)
    (α : DifferentialForm I M 2) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    Filter.Tendsto (fun t : ℝ => if ht : 0 < t then
        ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
          (smoothFormToTensor g
            (smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α)))
      else ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacian3Two g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  have hS : Filter.Tendsto (fun t => twoFormHeatSemigroup3 g o t z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
    have h := ((twoFormHeatSemigroup3 g o).continuousOn_apply z 0 (by simp)).tendsto
    rw [(twoFormHeatSemigroup3 g o).apply_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hA := ((twoFormCurvatureShiftedResolventPowerHs g n).continuous.tendsto z).comp hS
  rw [smooth_initial_resolvent_lift_TwoFormHeatInitialConvergence g o n α] at hA
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [dite_eq_left ht']
  exact smooth_heat_resolvent_lift_TwoFormHeatInitialConvergence g o n α t ht'

end Analysis

end PortTwoFormHeatInitialConvergence


section PortTwoFormHeatInitialJetConvergence
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
variable [NeZero (Module.finrank ℝ E)]

include o in
private theorem covariant_jet_sobolev_bound_TwoFormHeatInitialJetConvergence (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq g 0 (2 + n) x ((iteratedCovGrad g 0 2 n S).toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (2 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (2 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 2 n 3
  refine ⟨C₀ * C₁ * C₂, by positivity, fun S x => ?_⟩
  let D := iteratedCovGrad g 0 2 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖) ≤
      C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖) :=
    (hjet D).trans (mul_le_mul_of_nonneg_left (hgrad S) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 3 ≤ 4 by norm_num)) (fun _ _ _ => sq_nonneg _)).trans hsum)
        (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of heat flow from a smooth two-form tends
uniformly to the corresponding derivative of that same initial form. This
uses the actual metric norm, uniformly over the entire compact manifold. -/
theorem tendstoUniformly_twoFormHeat_covariantDerivative_zero3 (n : ℕ)
    (α : DifferentialForm I M 2) :
    TendstoUniformly (fun t : ℝ => fun x : M => if ht : 0 < t then
        riemannianFiberNormSq g 0 (2 + n) x
          ((iteratedCovGrad g 0 2 n (smoothFormToTensor g
            (smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α) - α))).toSection x)
      else 0) (fun _ => 0) (nhdsWithin 0 (Set.Ioi 0)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let σ : ℝ := ((2 * (n + 2) : ℕ) : ℝ)
  let τ : ℝ := ((3 + n : ℕ) : ℝ)
  have hτσ : τ ≤ σ := by dsimp [τ, σ]; exact_mod_cast (by omega : 3 + n ≤ 2 * (n + 2))
  let A : TensorHs g 0 2 σ →L[ℝ] TensorHs g 0 2 τ := tensorHsInclusion hτσ
  let u₀ := ccTensorToHs g 2 σ (smoothFormToTensor g α)
  let u : ℝ → TensorHs g 0 2 σ := fun t => if ht : 0 < t then
    ccTensorToHs g 2 σ (smoothFormToTensor g
      (smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α))) else u₀
  have hu : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u₀) :=
    tendsto_smoothTwoFormHeatSemigroup_toHs_zero3 g o (n + 2) α
  have hdiff : Filter.Tendsto (fun t => A (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using (A.continuous.tendsto (u₀ - u₀)).comp
      (hu.sub tendsto_const_nhds)
  obtain ⟨C, _, hbound⟩ := covariant_jet_sobolev_bound_TwoFormHeatInitialJetConvergence g o n
  have hmajor : Filter.Tendsto (fun t => C ^ 2 * ‖A (u t - u₀)‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hdiff.norm.pow 2).const_mul (C ^ 2)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmajor.eventually (eventually_lt_nhds hε), self_mem_nhdsWithin] with t ht hpos
  have hpos' : 0 < t := hpos
  intro x
  rw [dite_eq_left hpos', dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (riemannianFiberNormSq_nonneg g 0 (2 + n) x _)]
  have he : A (u t - u₀) = ccTensorToHs g 2 τ (smoothFormToTensor g
      (smoothTwoFormHeatSemigroup3 g o t hpos' (smoothFormToAlternatingL2 g 2 α) - α)) := by
    rw [map_sub]
    dsimp only [A, u, u₀]
    rw [dite_eq_left hpos', tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs]
    exact (map_sub ((ccToHsLin g 2 τ).comp (smoothFormToTensor g)) _ _).symm
  exact (hbound _ x).trans_lt (by simpa only [he] using ht)

end Analysis

end PortTwoFormHeatInitialJetConvergence


section PortTwoFormHeatColumnRemainder
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis

/-- A scalar function on `(0,t)` with bounded derivative and one-sided limits at
both ends moves by at most the bound times the length of the interval. -/
private theorem abs_sub_le_of_deriv_bound_TwoFormHeatColumnRemainder {Φ Φ' : ℝ → ℝ} {t B a b : ℝ}
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Φ (Φ' s) s)
    (hb : ∀ s ∈ Set.Ioo 0 t, |Φ' s| ≤ B) (ht : 0 < t)
    (h0 : Filter.Tendsto Φ (𝓝[>] 0) (𝓝 a))
    (h1 : Filter.Tendsto Φ (𝓝[<] t) (𝓝 b)) :
    |b - a| ≤ B * t := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (t / 2) ⟨by linarith, by linarith⟩)
  have hstep : ∀ ε s₁, 0 < ε → ε ≤ s₁ → s₁ < t → |Φ s₁ - Φ ε| ≤ B * t := by
    intro ε s₁ hε hεs hs
    have hsub : Set.Icc ε s₁ ⊆ Set.Ioo 0 t :=
      fun r hr => ⟨hε.trans_le hr.1, hr.2.trans_lt hs⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ) (f' := Φ')
      (a := ε) (b := s₁) (C := B)
      (fun r hr => (hd r (hsub hr)).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        exact hb r (hsub (Set.Ico_subset_Icc_self hr)))
      s₁ (Set.right_mem_Icc.mpr hεs)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hmid : ∀ s₁ ∈ Set.Ioo 0 t, |Φ s₁ - a| ≤ B * t := by
    intro s₁ hs
    have hlim : Filter.Tendsto (fun ε => |Φ s₁ - Φ ε|) (𝓝[>] 0) (𝓝 |Φ s₁ - a|) :=
      (tendsto_const_nhds.sub h0).abs
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    exact hstep ε s₁ hε.1 hε.2.le hs.2
  have hlim : Filter.Tendsto (fun s => |Φ s - a|) (𝓝[<] t) (𝓝 |b - a|) :=
    (h1.sub tendsto_const_nhds).abs
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hmid s hs

private theorem le_sq_of_le_sqrt_mul_TwoFormHeatColumnRemainder {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (h : q ≤ Real.sqrt q * K) : q ≤ K ^ 2 := by
  have hr := Real.sqrt_nonneg q
  have hsq := Real.sq_sqrt hq
  by_cases hle : Real.sqrt q ≤ K
  · calc
      q = Real.sqrt q ^ 2 := hsq.symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ hr hle 2
  · have hlt : K < Real.sqrt q := lt_of_not_ge hle
    have hmul : Real.sqrt q * K < Real.sqrt q * Real.sqrt q :=
      mul_lt_mul_of_pos_left hlt (hK.trans_lt hlt)
    nlinarith

private theorem metric_inner_add_le_TwoFormHeatColumnRemainder {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (a b : V) :
    D.inner (a + b) (a + b) ≤ 2 * D.inner a a + 2 * D.inner b b := by
  have h := D.inner_nonneg (a - b)
  have hs := D.inner_comm a b
  simp only [MetricFiberData.inner, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at h hs ⊢
  linarith

private theorem metric_abs_inner_le_TwoFormHeatColumnRemainder {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : D.inner v v ≤ a ^ 2)
    (hw : D.inner w w ≤ b ^ 2) : |D.inner v w| ≤ a * b := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hva : ‖e v‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) ha).mp (by rw [← hn]; exact hv)
  have hwb : ‖e w‖ ≤ b := (sq_le_sq₀ (norm_nonneg _) hb).mp (by rw [← hn]; exact hw)
  rw [← he, MetricFiberData.ofInnerProductSpace_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hva hwb (norm_nonneg _) ha)

private theorem tendsto_of_metric_inner_tendsto_zero_TwoFormHeatColumnRemainder {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*}
    {l : Filter ι} (G : ι → V) (p : V)
    (h : Filter.Tendsto (fun i => D.inner (G i - p) (G i - p)) l (𝓝 0)) :
    Filter.Tendsto G l (𝓝 p) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have h1 : Filter.Tendsto (fun i => ‖e (G i - p)‖) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun i => ?_
    change Real.sqrt (D.inner (G i - p) (G i - p)) = ‖e (G i - p)‖
    rw [hn, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Filter.Tendsto (fun i => e (G i - p)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h1
  have h3 : Filter.Tendsto (fun i => e.symm (e (G i - p))) l (𝓝 (e.symm 0)) :=
    (e.symm.continuous.tendsto 0).comp h2
  rw [map_zero] at h3
  apply tendsto_sub_nhds_zero_iff.mp
  refine h3.congr fun i => ?_
  exact e.symm_apply_apply _

private theorem inner_formalAdjoint_cancel_TwoFormHeatColumnRemainder {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : V →ₗ.[ℝ] V) (hA : A.IsFormalAdjoint A)
    (e u R Lu : V) (he : e ∈ A.domain) (hu : u ∈ A.domain) (hLu : A ⟨u, hu⟩ = Lu) :
    ⟪e, R - Lu⟫_ℝ + ⟪- -A ⟨e, he⟩, u⟫_ℝ = ⟪e, R⟫_ℝ := by
  have h : ⟪A ⟨e, he⟩, u⟫_ℝ = ⟪e, A ⟨u, hu⟩⟫_ℝ := hA ⟨e, he⟩ ⟨u, hu⟩
  rw [hLu] at h
  rw [neg_neg, inner_sub_right, h]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form_TwoFormHeatColumnRemainder (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      (twoFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    twoFormMetricData_inner, heval]
  rfl

/-- The actual L² Hodge operator is symmetric on its domain. -/
theorem hodgeLaplacianTwoFormL2_isFormalAdjoint3 :
    (hodgeLaplacianTwoFormL2 g).IsFormalAdjoint (hodgeLaplacianTwoFormL2 g) := by
  have hA := hodgeLaplacianTwoFormL2_isSelfAdjoint g
  have h := LinearPMap.adjoint_isFormalAdjoint (hodgeLaplacianTwoFormL2_dense_domain g)
  change (hodgeLaplacianTwoFormL2 g).adjoint = hodgeLaplacianTwoFormL2 g at hA
  rwa [hA] at h

/-- The evaluation adjoint at a later time is the heat flow of the evaluation
adjoint at an earlier positive time. -/
theorem twoFormHeatEvaluationAdjoint_eq_heatSemigroup3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint3 g o b hb x w =
      twoFormHeatSemigroup3 g o (b - a) (twoFormHeatEvaluationAdjoint3 g o a ha x w) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a + r := ⟨b - a, by ring⟩
  have hr : 0 ≤ r := by linarith
  rw [add_sub_cancel_left]
  apply ext_inner_right ℝ
  intro f
  have hsym : ⟪twoFormHeatSemigroup3 g o r (twoFormHeatEvaluationAdjoint3 g o a ha x w), f⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w, twoFormHeatSemigroup3 g o r f⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint3 g o hr).isSymmetric _ _
  rw [hsym, twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluationAdjoint_inner3,
    twoFormHeatEvaluation_apply3, twoFormHeatEvaluation_apply3,
    smoothTwoFormHeatSemigroup_apply_add3 g o a r ha hr f]

/-- The evaluation adjoint takes values in the domain of the L² Hodge operator. -/
theorem twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain3 (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint3 g o τ hτ x w ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [twoFormHeatEvaluationAdjoint_eq_heatSemigroup3 g o (τ / 2) τ (half_pos hτ) hτ
    (by linarith) x w]
  exact twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o (by linarith) _

/-- The evaluation adjoint solves the L² Hodge heat equation in its time variable. -/
theorem hasDerivAt_twoFormHeatEvaluationAdjoint3 (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun r => if hr : 0 < r then twoFormHeatEvaluationAdjoint3 g o r hr x w else 0)
      (-hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint3 g o τ hτ x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain3 g o τ hτ x w⟩) τ := by
  have ha : 0 < τ / 2 := half_pos hτ
  have hat : τ / 2 < τ := half_lt_self hτ
  have hd := (twoFormHeatSemigroup_hasDerivAt3 g o (sub_pos.mpr hat)
    (twoFormHeatEvaluationAdjoint3 g o (τ / 2) ha x w)).comp_sub_const τ (τ / 2)
  have he : (fun r => if hr : 0 < r then twoFormHeatEvaluationAdjoint3 g o r hr x w else 0)
      =ᶠ[𝓝 τ] fun r => twoFormHeatSemigroup3 g o (r - τ / 2)
        (twoFormHeatEvaluationAdjoint3 g o (τ / 2) ha x w) := by
    filter_upwards [eventually_gt_nhds hat] with r hr
    rw [dite_eq_left (ha.trans hr)]
    exact twoFormHeatEvaluationAdjoint_eq_heatSemigroup3 g o (τ / 2) r ha (ha.trans hr) hr.le x w
  have hval : twoFormHeatSemigroup3 g o (τ - τ / 2)
      (twoFormHeatEvaluationAdjoint3 g o (τ / 2) ha x w) =
        twoFormHeatEvaluationAdjoint3 g o τ hτ x w :=
    (twoFormHeatEvaluationAdjoint_eq_heatSemigroup3 g o (τ / 2) τ ha hτ hat.le x w).symm
  have hderiv : -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatSemigroup3 g o (τ - τ / 2)
        (twoFormHeatEvaluationAdjoint3 g o (τ / 2) ha x w),
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o (sub_pos.mpr hat) _⟩ =
      -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint3 g o τ hτ x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain3 g o τ hτ x w⟩ :=
    congrArg (fun u => -hodgeLaplacianTwoFormL2 g u) (Subtype.ext hval)
  rw [← hderiv]
  exact hd.congr_of_eventuallyEq he

/-- Pairing a strong solution of the forced Hodge heat equation with the
backward heat evolution at a point differentiates to the heat-evolved forcing
alone: the two Hodge terms cancel by symmetry. -/
theorem hasDerivAt_twoFormHeat_pairing3 (P : ℝ → DifferentialForm I M 2)
    (R : (tensorL2AlternatingProjection g 2).range) {t s : ℝ} (hs : 0 < t - s)
    (hP : HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
      (R - smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))) s)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun r => (twoFormMetricData g x).inner w (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup3 g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0))
      ((twoFormMetricData g x).inner w (smoothTwoFormHeatSemigroup3 g o (t - s) hs R x)) s := by
  have hadj := (hasDerivAt_twoFormHeatEvaluationAdjoint3 g o (t - s) hs x w).comp_const_sub t s
  have hin := hadj.inner ℝ hP
  have hfun : (fun r => (twoFormMetricData g x).inner w (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup3 g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0)) = fun r =>
      ⟪(if h : 0 < t - r then twoFormHeatEvaluationAdjoint3 g o (t - r) h x w else 0),
        smoothFormToAlternatingL2 g 2 (P r)⟫_ℝ := by
    funext r
    by_cases h : 0 < t - r
    · rw [dite_eq_left h, dite_eq_left h, twoFormHeatEvaluationAdjoint_inner3,
        twoFormHeatEvaluation_apply3]
    · rw [dite_eq_right h, dite_eq_right h, inner_zero_left]
      simp only [MetricFiberData.inner, map_zero]
  have hval : ⟪(if h : 0 < t - s then twoFormHeatEvaluationAdjoint3 g o (t - s) h x w else 0),
        R - smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))⟫_ℝ +
      ⟪- -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint3 g o (t - s) hs x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain3 g o (t - s) hs x w⟩,
        smoothFormToAlternatingL2 g 2 (P s)⟫_ℝ =
      (twoFormMetricData g x).inner w (smoothTwoFormHeatSemigroup3 g o (t - s) hs R x) := by
    rw [dite_eq_left hs, inner_formalAdjoint_cancel_TwoFormHeatColumnRemainder (hodgeLaplacianTwoFormL2 g)
      (hodgeLaplacianTwoFormL2_isFormalAdjoint3 g) _ _ R _ _
      (smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o (P s))
      (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL23 g o (P s)),
      twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3]
  rw [hfun, ← hval]
  exact hin

private theorem forcing_bound_TwoFormHeatColumnRemainder {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hearly : ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)).toSection x) ≤
            (C₀ / t ^ 2) ^ 2 * ‖f‖ ^ 2)
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2)
    {A : ℝ} (hA : 0 ≤ A) (α : DifferentialForm I M 2) {t s : ℝ} (hs0 : 0 < s) (hst : s < t)
    (ht1 : t ≤ 1) (hF : ‖smoothFormToAlternatingL2 g 2 α‖ ≤ A * s ^ 2)
    (hLF : ‖smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ≤ A)
    (x : M) :
    (twoFormMetricData g x).inner
      (smoothTwoFormHeatSemigroup3 g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 2 α) x)
      (smoothTwoFormHeatSemigroup3 g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 2 α) x) ≤ ((C₀ + C₁) * A) ^ 2 := by
  have hr : 0 < t - s := sub_pos.mpr hst
  rw [← tensor_fiber_form_TwoFormHeatColumnRemainder]
  have hr1 : t - s ≤ 1 := by linarith
  by_cases hsmall : s ≤ t - s
  · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 2 α) x
    have hratio : (C₀ / (t - s) ^ 2) * (A * s ^ 2) ≤ C₀ * A := by
      have hsquare := pow_le_pow_left₀ hs0.le hsmall 2
      calc
        _ = (C₀ * A) * (s ^ 2 / (t - s) ^ 2) := by ring
        _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (sq_pos_of_pos hr)).mpr hsquare) (mul_nonneg hC₀ hA)
        _ = _ := mul_one _
    calc
      _ ≤ (C₀ / (t - s) ^ 2) ^ 2 * (A * s ^ 2) ^ 2 := hbase.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _))
      _ = ((C₀ / (t - s) ^ 2) * (A * s ^ 2)) ^ 2 := by ring
      _ ≤ (C₀ * A) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
      _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₀ hA)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hA) 2
  · have hbase := hlate (t - s) hr α x
    calc
      _ ≤ C₁ ^ 2 * A ^ 2 := hbase.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLF 2) (sq_nonneg _))
      _ = (C₁ * A) ^ 2 := by ring
      _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₁ hA)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA) 2

private theorem terminal_pointwise_TwoFormHeatColumnRemainder {C₁ : ℝ}
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2)
    (α β : DifferentialForm I M 2) (τ : ℝ) (hτ : 0 < τ) (x : M) :
    (twoFormMetricData g x).inner
        (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x)
        (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x) ≤
      2 * (C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) -
        smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) β)‖ ^ 2) +
        2 * riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 β) -
            β)).toSection x) := by
  have hsplit : smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x =
      (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (α - β))) x +
        (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 β) - β) x := by
    rw [map_sub, map_sub, DifferentialForm.sub_apply, DifferentialForm.sub_apply]
    module
  have hnorm : smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) (α - β)) =
      smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) -
      smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) β) := by
    rw [map_sub, map_sub]
  have h := hlate τ hτ (α - β) x
  rw [hnorm] at h
  rw [hsplit]
  refine (metric_inner_add_le_TwoFormHeatColumnRemainder (twoFormMetricData g x) _ _).trans ?_
  rw [← tensor_fiber_form_TwoFormHeatColumnRemainder g, ← tensor_fiber_form_TwoFormHeatColumnRemainder g]
  linarith

/-- If the fourth-order shifted Hodge image of a smooth family is L²-continuous
from the left at time `t`, then its backward heat evolution converges at every
point to the terminal value. -/
theorem tendsto_twoFormHeat_terminal3 (P : ℝ → DifferentialForm I M 2) (t : ℝ)
    (hterm : ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) (P s)))
      (Set.Iic t) t) (x : M) :
    Filter.Tendsto (fun s => if h : 0 < t - s then
        smoothTwoFormHeatSemigroup3 g o (t - s) h (smoothFormToAlternatingL2 g 2 (P s)) x
        else 0) (𝓝[<] t) (𝓝 (P t x)) := by
  obtain ⟨C₁, -, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound3 g o
  apply tendsto_of_metric_inner_tendsto_zero_TwoFormHeatColumnRemainder (twoFormMetricData g x)
  have h1 := ((((hterm.mono Set.Iio_subset_Iic_self).tendsto.sub_const
    (smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
        (P t)))).norm.pow 2).const_mul (C₁ ^ 2)).const_mul 2
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at h1
  have hshift : Filter.Tendsto (fun s => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (tendsto_const_nhds (x := t) (f := 𝓝 t)).sub (Filter.tendsto_id (x := 𝓝 t))
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hs))
  have h2 := (((tendstoUniformly_twoFormHeat_covariantDerivative_zero3 g o 0
    (P t)).tendsto_at x).comp hshift).const_mul 2
  rw [mul_zero] at h2
  have h2' : Filter.Tendsto (fun s => 2 * (if hτ : 0 < t - s then
      riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g
        (smoothTwoFormHeatSemigroup3 g o (t - s) hτ (smoothFormToAlternatingL2 g 2 (P t)) -
          P t)).toSection x) else 0)) (𝓝[<] t) (𝓝 0) := h2
  have hsum := h1.add h2'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun s => (twoFormMetricData g x).inner_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hτ : 0 < t - s := sub_pos.mpr (Set.mem_Iio.mp hs)
  rw [dite_eq_left hτ, dite_eq_left hτ]
  exact terminal_pointwise_TwoFormHeatColumnRemainder g o hlate (P s) (P t) (t - s) hτ x

/-- **Pointwise Duhamel remainder bound for heat-kernel columns.** Let `P` be a
smooth family solving the Hodge heat equation in L² on `(0,t)` up to a forcing
`F` that is `O(s²)` in L² and uniformly bounded after two shifted Hodge
Laplacians. If the fourth-order shifted Hodge image of `P` is L²-continuous
from the left at `t` and the heat-evolved early values of `P` converge at `x`
to `k`, then `k` and `P t x` differ by `O(A * t)` in the fibre metric at `x`,
with a constant independent of `x`, `t`, `A`, `P` and `F`. -/
theorem exists_twoFormHeat_column_remainder_bound3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (P F : ℝ → DifferentialForm I M 2)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
        (smoothFormToAlternatingL2 g 2 (F s) -
          smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))) s) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (F s))‖ ≤ A) →
      ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (P s))) (Set.Iic t) t →
      ∀ (x : M) (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      Filter.Tendsto (fun ε => if h : 0 < t - ε then
          smoothTwoFormHeatSemigroup3 g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
          else 0) (𝓝[>] 0) (𝓝 k) →
      (twoFormMetricData g x).inner (k - P t x) (k - P t x) ≤ (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound3 g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound3 g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁,
    fun A hA P F t ht ht1 hP hF hLF hterm x k hinit => ?_⟩
  have hend := tendsto_twoFormHeat_terminal3 g o P t hterm x
  have hΦ0 := (((twoFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto k).comp hinit
  have hΦ1 := (((twoFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto
    (P t x)).comp hend
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt
      (fun r => (twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup3 g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0))
      ((twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothTwoFormHeatSemigroup3 g o (t - s) h (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0)) s := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact hasDerivAt_twoFormHeat_pairing3 g o P (smoothFormToAlternatingL2 g 2 (F s))
      (sub_pos.mpr hs.2) (hP s hs) x (k - P t x)
  have hbound : ∀ s ∈ Set.Ioo 0 t,
      |(twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothTwoFormHeatSemigroup3 g o (t - s) h (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0)| ≤
      Real.sqrt ((twoFormMetricData g x).inner (k - P t x) (k - P t x)) *
        ((C₀ + C₁) * A) := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact metric_abs_inner_le_TwoFormHeatColumnRemainder (twoFormMetricData g x) _ _ (Real.sqrt_nonneg _)
      (mul_nonneg (add_nonneg hC₀ hC₁) hA)
      (Real.sq_sqrt ((twoFormMetricData g x).inner_nonneg _)).ge
      (forcing_bound_TwoFormHeatColumnRemainder g o hC₀ hC₁ hearly hlate hA (F s) hs.1 hs.2 ht1 (hF s hs) (hLF s hs) x)
  have hmain := abs_sub_le_of_deriv_bound_TwoFormHeatColumnRemainder hderiv hbound ht hΦ0 hΦ1
  have hq : (twoFormMetricData g x).innerCLM (k - P t x) (P t x) -
      (twoFormMetricData g x).innerCLM (k - P t x) k =
        -(twoFormMetricData g x).inner (k - P t x) (k - P t x) := by
    rw [MetricFiberData.innerCLM_apply, MetricFiberData.innerCLM_apply]
    simp only [MetricFiberData.inner, map_sub, LinearMap.sub_apply]
    ring
  rw [hq, abs_neg, abs_of_nonneg ((twoFormMetricData g x).inner_nonneg _)] at hmain
  apply le_sq_of_le_sqrt_mul_TwoFormHeatColumnRemainder ((twoFormMetricData g x).inner_nonneg _)
    (mul_nonneg (mul_nonneg (add_nonneg hC₀ hC₁) hA) ht.le)
  calc
    _ ≤ _ := hmain
    _ = _ := by ring

end Analysis

end PortTwoFormHeatColumnRemainder

end IndexTheory
