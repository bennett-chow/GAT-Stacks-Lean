import IndexTheory.Analysis.TwoFormResolventSobolevPowers
import IndexTheory.Analysis.TwoFormHeatEquation

/-! # Quantitative small-time Sobolev bounds for the actual two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
private theorem semigroup_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

private theorem diagonal_sub_repr {ι X : Type*} [NormedAddCommGroup X]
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

private theorem diagonal_product {ι X : Type*} [NormedAddCommGroup X]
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

private theorem shifted_derivative_norm {X : Type*} [NormedAddCommGroup X]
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
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private def inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup g o s -
    twoFormHeatSemigroupDeriv g o s hs

private theorem inverseHeatFactor_repr (s : ℝ) (hs : 0 < s)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Module.End.Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (Module.End.eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr (inverseHeatFactor g o s hs f) i =
      (i.1 : ℝ)⁻¹ * Real.exp
        (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact diagonal_sub_repr (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormHeatSemigroup g o s) (twoFormHeatSemigroupDeriv g o s hs)
    (fun j => (j.1 : ℝ)⁻¹) (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) s
    (twoFormHeatSemigroup_repr_apply g o hs.le)
    (abstractSpectralSemigroupDeriv_repr_apply
      (twoFormCurvatureShiftedResolventEigenbasis g)
      (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
      (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o j.1.property)
      hs) f i

private theorem resolvent_mul_inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    twoFormCurvatureShiftedResolvent g * inverseHeatFactor g o s hs =
      twoFormHeatSemigroup g o s := by
  exact diagonal_product (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (inverseHeatFactor g o s hs)
    (twoFormHeatSemigroup g o s) (fun i => (i.1 : ℝ))
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s))
    (twoFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr g o s hs)
    (twoFormHeatSemigroup_repr_apply g o hs.le)
    (fun i => ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))

private theorem resolvent_commute_inverseHeatFactor (s : ℝ) (hs : 0 < s) :
    Commute (twoFormCurvatureShiftedResolvent g) (inverseHeatFactor g o s hs) :=
  (twoFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply _ _
    (fun i => (i.1 : ℝ))
    (fun i => (i.1 : ℝ)⁻¹ * Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s))
    (twoFormCurvatureShiftedResolvent_repr_apply g) (inverseHeatFactor_repr g o s hs)

private theorem inverseHeatFactor_opNorm_le (s : ℝ) (hs : 0 < s) :
    ‖inverseHeatFactor g o s hs‖ ≤
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) + 1 / s := by
  let : NormedAddCommGroup (TensorL2 0 2 g) := inferInstance
  let : NormedSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : InnerProductSpace ℝ (TensorL2 0 2 g) := inferInstance
  let : NormedAddCommGroup (tensorL2AlternatingProjection g 2).range := inferInstance
  let : InnerProductSpace ℝ (tensorL2AlternatingProjection g 2).range := inferInstance
  have hd : ‖twoFormHeatSemigroupDeriv g o s hs‖ ≤ 1 / (Real.exp 1 * s) :=
    abstractSpectralSemigroupDerivCLM_opNorm_le _ _ s hs
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hd' : ‖twoFormHeatSemigroupDeriv g o s hs‖ ≤ 1 / s :=
    hd.trans (one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le he))
  exact shifted_derivative_norm (twoFormHeatSemigroup g o s)
    (twoFormHeatSemigroupDeriv g o s hs) _ _
    (add_nonneg (alternatingL2TwoFormCurvaturePotential g).opNorm_nonneg zero_le_one)
    ((twoFormHeatSemigroup g o).opNorm_le_one s hs.le) hd'

private theorem heat_power_factorization (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (twoFormCurvatureShiftedResolvent g ^ n) *
      (inverseHeatFactor g o (t / n) (div_pos ht (by exact_mod_cast hn)) ^ n) =
        twoFormHeatSemigroup g o t := by
  have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hn)
  rw [← (resolvent_commute_inverseHeatFactor g o (t / n) hs).mul_pow,
    resolvent_mul_inverseHeatFactor, semigroup_pow _ hs.le]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- At each finite even Sobolev order, actual heat flow has a uniform
small-time bound with rate t⁻ⁿ. The constants depend on the metric and order,
not on the time or the alternating L² input. -/
theorem exists_twoFormHeatSemigroup_sobolev_bound (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ f : (tensorL2AlternatingProjection g 2).range,
        ∃ u : TensorHs g 0 2 ((2 * n : ℕ) : ℝ),
          tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
            (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
              (twoFormHeatSemigroup g o t f : TensorL2 0 2 g) ∧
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
    refine ⟨‖A‖, A.opNorm_nonneg, fun t ht _ f => ⟨A (twoFormHeatSemigroup g o t f), ?_, ?_⟩⟩
    · simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
        twoFormCurvatureShiftedResolventPowerHs_toL2 g 0 (twoFormHeatSemigroup g o t f)
    · simpa only [pow_zero, div_one] using
        (A.le_opNorm (twoFormHeatSemigroup g o t f)).trans
          (mul_le_mul_of_nonneg_left ((twoFormHeatSemigroup g o).norm_apply_le ht.le f) A.opNorm_nonneg)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨‖A‖ * (c + n) ^ n, by positivity, fun t ht ht1 f => ?_⟩
    have hs : 0 < t / (n : ℝ) := div_pos ht (by exact_mod_cast hnpos)
    let B := inverseHeatFactor g o (t / n) hs
    refine ⟨A ((B ^ n) f), ?_, ?_⟩
    · rw [twoFormCurvatureShiftedResolventPowerHs_toL2]
      exact congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
        (tensorL2AlternatingProjection g 2).range => (L f : TensorL2 0 2 g))
        (heat_power_factorization g o n hnpos ht)
    · have hB : ‖B‖ ≤ (c + n) / t := by
        apply (inverseHeatFactor_opNorm_le g o (t / n) hs).trans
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

end IndexTheory.Analysis
