/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarBounds
import RicciFlow.Analysis.Matrix.PolarDerivative
import Mathlib.Topology.Path
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # A controlled orthogonal path to the polar factor

The explicit curve `t ↦ polarFactor (R + t • (A - R))` joins an orthogonal
anchor `R` to the canonical polar factor of `A`. If the Frobenius distance from
`A` to `R` is at most `δ < 1`, the curve is smooth at every point of `[0,1]`,
lies in the full orthogonal group, and has Frobenius speed at most
`δ / (1 - t * δ)`. Integrating gives the logarithmic length bound
`-Real.log (1 - δ)`, and hence `δ / (1 - δ)`.

The actual path is bundled in the existing orthogonal subgroup, so it proves
membership in the same path component. The length here is explicitly the
integral of ambient Frobenius speed. No manifold structure or intrinsic distance
on the orthogonal group is introduced or assumed by this file.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator Topology ContDiff
open Filter Set
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Polar correction of the affine segment from the anchor to the given matrix. -/
noncomputable def polarSegment (R A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  polarFactor (R + t • (A - R))

open scoped Matrix.Norms.Frobenius in
private lemma frobeniusNorm_segment_sub (R A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    frobeniusNorm (R + t • (A - R) - R) = t * frobeniusNorm (A - R) := by
  rw [add_sub_cancel_left]
  exact (norm_smul t (A - R)).trans (by rw [Real.norm_of_nonneg ht]; rfl)

/-- Every point of the affine segment is invertible when its endpoint is sufficiently close. -/
lemma isUnit_segment_of_near_orthogonal {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (R + t • (A - R)) := by
  have hδ0 := (frobeniusNorm_nonneg (A - R)).trans hnear
  apply isUnit_of_l2_opNorm_sub_orthogonal_lt_one hR
  calc
    _ ≤ frobeniusNorm (R + t • (A - R) - R) := l2_opNorm_le_frobeniusNorm _
    _ = t * frobeniusNorm (A - R) := frobeniusNorm_segment_sub R A ht.1
    _ ≤ t * δ := mul_le_mul_of_nonneg_left hnear ht.1
    _ ≤ δ := by nlinarith [ht.2]
    _ < 1 := hδ

/-- The polar segment lies in the orthogonal group throughout the unit interval. -/
lemma polarSegment_mem_orthogonalGroup {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    polarSegment R A t ∈ orthogonalGroup n ℝ :=
  polarFactor_mem_orthogonalGroup (isUnit_segment_of_near_orthogonal hR hδ hnear ht)

/-- The polar segment is smooth in an ambient neighborhood of every unit-interval parameter. -/
lemma contDiffAt_polarSegment {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (polarSegment R A) t :=
  (contDiffAt_polarFactor (isUnit_segment_of_near_orthogonal hR hδ hnear ht)).comp t
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

/-- The polar segment starts at its orthogonal anchor. -/
lemma polarSegment_zero {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (A : Matrix n n ℝ) : polarSegment R A 0 = R := by
  simp only [polarSegment, zero_smul, add_zero, polarFactor_eq_self hR]

/-- The polar segment ends at the canonical polar factor. -/
lemma polarSegment_one (R A : Matrix n n ℝ) : polarSegment R A 1 = polarFactor A := by
  simp only [polarSegment, one_smul, add_sub_cancel]

/-- The polar segment has the precise pointwise Frobenius speed bound. -/
lemma frobeniusNorm_deriv_polarSegment_le {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frobeniusNorm (deriv (polarSegment R A) t) ≤ δ / (1 - t * δ) := by
  have hδ0 := (frobeniusNorm_nonneg (A - R)).trans hnear
  have hμ : 0 < 1 - t * δ := by nlinarith [ht.2]
  have hu := isUnit_segment_of_near_orthogonal hR hδ hnear ht
  have hd : HasDerivAt (fun s : ℝ => R + s • (A - R)) (A - R) t := by
    convert! ((hasDerivAt_id t).smul_const (A - R)).const_add R using 1
    simp
  have hp := (contDiffAt_polarFactor hu).differentiableAt (by simp)
  have hc := hp.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (polarSegment R A) _ t at hc
  rw [hc.deriv]
  have hb : (1 - t * δ) • (1 : Matrix n n ℝ) ≤
      CFC.sqrt ((R + t • (A - R))ᴴ * (R + t • (A - R))) := by
    apply smul_one_le_sqrt_gram_of_near_orthogonal hu hR
    calc
      _ ≤ frobeniusNorm (R + t • (A - R) - R) := l2_opNorm_le_frobeniusNorm _
      _ = t * frobeniusNorm (A - R) := frobeniusNorm_segment_sub R A ht.1
      _ ≤ t * δ := mul_le_mul_of_nonneg_left hnear ht.1
  calc
    _ ≤ (1 - t * δ)⁻¹ * frobeniusNorm (A - R) :=
      frobeniusNorm_fderiv_polarFactor_le hu hμ hb _
    _ ≤ (1 - t * δ)⁻¹ * δ := mul_le_mul_of_nonneg_left hnear (inv_nonneg.mpr hμ.le)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- The explicit polar segment as a path inside the actual orthogonal subgroup. -/
noncomputable def polarSegmentPath {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) (hnear : frobeniusNorm (A - R) < 1) :
    Path (⟨R, hR⟩ : orthogonalGroup n ℝ)
      ⟨polarFactor A, polarFactor_mem_orthogonalGroup
        (isUnit_of_l2_opNorm_sub_orthogonal_lt_one hR
          ((l2_opNorm_le_frobeniusNorm _).trans_lt hnear))⟩ where
  toFun t := ⟨polarSegment R A t,
    polarSegment_mem_orthogonalGroup hR hnear le_rfl t.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (contDiffAt_polarSegment hR hnear le_rfl t.property).continuousAt.comp
      continuous_subtype_val.continuousAt
  source' := Subtype.ext (polarSegment_zero hR A)
  target' := Subtype.ext (polarSegment_one R A)

open scoped Matrix.Norms.Frobenius in
private lemma continuous_frobeniusNorm : Continuous (frobeniusNorm : Matrix n n ℝ → ℝ) :=
  continuous_norm

/-- The integral of Frobenius speed is bounded by the logarithmic majorant, including `δ = 0`. -/
lemma integral_frobeniusNorm_deriv_polarSegment_le {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    (∫ t in (0 : ℝ)..1, frobeniusNorm (deriv (polarSegment R A) t)) ≤
      -Real.log (1 - δ) := by
  have hδ0 := (frobeniusNorm_nonneg (A - R)).trans hnear
  have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t * δ := by
    nlinarith [ht.2]
  have hf : ContinuousOn (fun t => frobeniusNorm (deriv (polarSegment R A) t))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (deriv (polarSegment R A)) t :=
      ((contDiffAt_polarSegment hR hδ hnear ht).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const
    exact (continuous_frobeniusNorm.continuousAt.comp hc).continuousWithinAt
  have hg : ContinuousOn (fun t : ℝ => δ / (1 - t * δ)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      (fun t ht => (hpos ht).ne')
  have hint : (∫ t in (0 : ℝ)..1, δ / (1 - t * δ)) = -Real.log (1 - δ) := by
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ => -Real.log (1 - s * δ)) (δ / (1 - t * δ)) t := by
      rw [uIcc_of_le zero_le_one] at ht
      convert (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_id t).mul_const δ)).log (hpos ht).ne').neg using 1
      · rfl
      · simp only [Pi.sub_apply, id_eq, one_mul, zero_sub]
        ring
    simpa only [one_mul, zero_mul, sub_zero, Real.log_one, neg_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable_of_Icc zero_le_one)
  rw [← hint]
  exact intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable_of_Icc zero_le_one)
    (hg.intervalIntegrable_of_Icc zero_le_one)
    (fun t ht => frobeniusNorm_deriv_polarSegment_le hR hδ hnear ht)

/-- The bundled path has exactly the prescribed polar-segment formula. -/
@[simp]
lemma polarSegmentPath_apply {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) (hnear : frobeniusNorm (A - R) < 1)
    (t : unitInterval) :
    ((polarSegmentPath hR hnear t : orthogonalGroup n ℝ) : Matrix n n ℝ) =
      polarSegment R A t := rfl

/-- An orthogonal anchor and the nearby polar factor belong to the same path component. -/
lemma joined_polarFactor {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) (hnear : frobeniusNorm (A - R) < 1) :
    Joined (⟨R, hR⟩ : orthogonalGroup n ℝ)
      ⟨polarFactor A, polarFactor_mem_orthogonalGroup
        (isUnit_of_l2_opNorm_sub_orthogonal_lt_one hR
          ((l2_opNorm_le_frobeniusNorm _).trans_lt hnear))⟩ :=
  ⟨polarSegmentPath hR hnear⟩

/-- The polar path also satisfies the simpler rational length bound. -/
lemma integral_frobeniusNorm_deriv_polarSegment_le_div {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    (∫ t in (0 : ℝ)..1, frobeniusNorm (deriv (polarSegment R A) t)) ≤ δ / (1 - δ) := by
  apply (integral_frobeniusNorm_deriv_polarSegment_le hR hδ hnear).trans
  have h := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hδ)
  have he : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by
    field_simp [(sub_pos.mpr hδ).ne']
    ring
  linarith
end Matrix
