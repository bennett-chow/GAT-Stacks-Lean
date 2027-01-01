/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.CoordinateBounded
import HarmonicMaps.MeasureTheory.L2Dilation
import HarmonicMaps.MeasureTheory.ReciprocalCoordinates
import HarmonicMaps.Analysis.Calculus.SeamTransverse
import HarmonicMaps.Geometry.CubicalSeam
import DifferentialGeometry.Analysis.Integration.Lp.AffineDilation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import HarmonicMaps.Analysis.Calculus.FaceProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure

/-!
# From original face-edge traces to actual normal seam traces

Uniform variable-depth dilation estimates and the actual transverse Jacobian
transport the original full-filter edge traces. Nonsingular reciprocal
coordinates give actual measurability; every sufficiently small positive
slice is L2. The trace at zero uses a noncollapsed auxiliary map.

Source: Chow--Jiang--Naber, Chapter3, V141 proposed
`l:minimizing:adjacent_pyramid_pasting`. This proves normal trace transport,
not the existence of compatible traces for arbitrary boundary data.
-/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual face-trace convergence is uniform after the seam's varying-depth
and dilation substitution. No uniform-in-σ trace assumption is imposed.
The global L² trace datum is naturally obtained by zero extension from its
bounded face domain. -/
theorem eventually_eLpNorm_seam_face_error_le
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → F}
    (htrace : Tendsto (fun v : ℝ =>
      eLpNorm (fun w => g v w - τ w) 2 (volume.restrict S))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, a ≤ σ →
      eLpNorm (fun w => g (2 * h * q / (σ + q)) w -
        τ ((1 + q / σ) • w)) 2 (volume.restrict S) ≤ ENNReal.ofReal ε := by
  have hhalf : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  have htε := (tendsto_order.mp htrace).2 _ hhalf
  obtain ⟨δ, hδ, hδset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htε
  change 0 < δ at hδ
  have hdil : Tendsto (fun r : ℝ =>
      eLpNorm (fun w => τ (r • w) - τ w) 2 (volume.restrict S))
      (𝓝[Ici 1] (1 : ℝ)) (𝓝 0) := by
    simpa only [smul_zero, zero_add] using
      tendsto_eLpNorm_comp_add_smul_sub_on_bounded_nhdsWithin_one hτ
        (0 : EuclideanSpace ℝ (Fin n)) hS
  have hdε := (tendsto_order.mp hdil).2 _ hhalf
  obtain ⟨η, hη, hηset⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hdε
  change 1 < η at hη
  let q₀ : ℝ := min (δ * a / (2 * h)) (a * (η - 1))
  have hq₀ : 0 < q₀ := lt_min (by positivity) (by positivity)
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq σ hσ
  have hq0 : 0 < q := hq.1
  have hσ0 : 0 < σ := ha.trans_le hσ
  have hv0 : 0 < 2 * h * q / (σ + q) := by positivity
  have hqv : q < δ * a / (2 * h) :=
    hq.2.trans_le (min_le_left _ _)
  have hnum : 2 * h * q < δ * a := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * h)).mp hqv
    nlinarith
  have hvδ : 2 * h * q / (σ + q) < δ := by
    apply (div_lt_iff₀ (by positivity : 0 < σ + q)).mpr
    have haσ : a ≤ σ + q := by linarith
    exact hnum.trans_le (mul_le_mul_of_nonneg_left haσ hδ.le)
  have hscaleOne : 1 ≤ 1 + q / σ :=
    le_add_of_nonneg_right (div_nonneg hq0.le hσ0.le)
  have hql : q < a * (η - 1) := hq.2.trans_le (min_le_right _ _)
  have hscaleEta : 1 + q / σ < η := by
    have hqσ : q < (η - 1) * σ := by
      calc
        q < a * (η - 1) := hql
        _ ≤ σ * (η - 1) := mul_le_mul_of_nonneg_right hσ (by linarith)
        _ = (η - 1) * σ := mul_comm _ _
    have hdiv : q / σ < η - 1 := (div_lt_iff₀ hσ0).mpr hqσ
    linarith
  have hfirst := hδset ⟨hv0, hvδ⟩
  have hsecond := hηset ⟨hscaleOne, hscaleEta⟩
  have heq : (fun w => g (2 * h * q / (σ + q)) w - τ ((1 + q / σ) • w)) =
      (fun w => g (2 * h * q / (σ + q)) w - τ w) -
        (fun w => τ ((1 + q / σ) • w) - τ w) := by
    funext w
    simp only [Pi.sub_apply]
    abel
  rw [heq]
  calc
    _ ≤ eLpNorm (fun w => g (2 * h * q / (σ + q)) w - τ w) 2
          (volume.restrict S) +
        eLpNorm (fun w => τ ((1 + q / σ) • w) - τ w) 2
          (volume.restrict S) := eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add hfirst.le hsecond.le
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ ε / 2) (by linarith : 0 ≤ ε / 2)]
      congr 1
      ring

end MeasureTheory
end

noncomputable section

open Set Module MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem seamTransverseMap_injOn {c q a b : ℝ} (hc : c ≠ 0)
    (haq : 0 ≤ a + q) (S : Set E) :
    InjOn (seamTransverseMap (E := E) c q) (Ioo a b ×ˢ S) := by
  intro p hp r hr hpr
  have hfst := congrArg (fun z : ℝ × E => z.1) hpr
  change p.1 = r.1 at hfst
  have hsec := congrArg (fun z : ℝ × E => z.2) hpr
  change ((p.1 + q) / c) • p.2 = ((r.1 + q) / c) • r.2 at hsec
  rw [← hfst] at hsec
  have hpq : p.1 + q ≠ 0 := ne_of_gt (by linarith [hp.1.1])
  exact Prod.ext hfst ((smul_right_injective _ (div_ne_zero hpq hc)) hsec)

/-- Exact nonnegative change of variables under the actual transverse chart. -/
theorem lintegral_seamTransverseMap_image
    (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {c q a b : ℝ} (hc : 0 < c) (haq : 0 ≤ a + q)
    {S : Set E} (hS : MeasurableSet S) (f : ℝ × E → ℝ≥0∞) :
    (∫⁻ x in seamTransverseMap c q '' (Ioo a b ×ˢ S), f x ∂μ) =
      ∫⁻ p in Ioo a b ×ˢ S,
        ENNReal.ofReal (((p.1 + q) / c) ^ finrank ℝ E) *
          f (seamTransverseMap c q p) ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (measurableSet_Ioo.prod hS)
    (fun p _ =>
      (differentiable_seamTransverseMap c q p).hasFDerivAt.hasFDerivWithinAt)
    (seamTransverseMap_injOn hc.ne' haq S)]
  apply setLIntegral_congr_fun (measurableSet_Ioo.prod hS)
  intro p hp
  have hpq : 0 < p.1 + q := by linarith [hp.1.1]
  change ENNReal.ofReal |(fderiv ℝ (seamTransverseMap c q) p).det| *
    f (seamTransverseMap c q p) =
      ENNReal.ofReal (((p.1 + q) / c) ^ finrank ℝ E) * f (seamTransverseMap c q p)
  rw [det_fderiv_seamTransverseMap,
    abs_of_nonneg (pow_nonneg (div_nonneg hpq.le hc.le) _)]

/-- A uniform actual face-slice bound controls the integral on the moving
transverse image, with the exact dimension-dependent Jacobian bound. The
upper Tonelli step is valid without a joint measurability premise. -/
theorem lintegral_seamTransverseMap_image_le
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {c q a b : ℝ} (hc : 0 < c) (haq : 0 ≤ a + q)
    {S : Set E} (hS : MeasurableSet S) {f : ℝ × E → ℝ≥0∞} {M : ℝ≥0∞}
    (hslice : ∀ σ ∈ Ioo a b,
      (∫⁻ w in S, f (seamTransverseMap c q (σ, w)) ∂ν) ≤ M) :
    (∫⁻ x in seamTransverseMap c q '' (Ioo a b ×ˢ S), f x ∂(volume.prod ν)) ≤
      ENNReal.ofReal (((b + q) / c) ^ finrank ℝ E) *
        (volume (Ioo a b) * M) := by
  rw [lintegral_seamTransverseMap_image (volume.prod ν) hc haq hS]
  let J := ENNReal.ofReal (((b + q) / c) ^ finrank ℝ E)
  calc
    _ ≤ ∫⁻ p in Ioo a b ×ˢ S, J * f (seamTransverseMap c q p) ∂(volume.prod ν) := by
      apply setLIntegral_mono' (measurableSet_Ioo.prod hS)
      intro p hp
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hpq : 0 ≤ p.1 + q := by linarith [hp.1.1]
      apply pow_le_pow_left₀ (div_nonneg hpq hc.le)
      exact div_le_div_of_nonneg_right (by linarith [hp.1.2]) hc.le
    _ = J * ∫⁻ p in Ioo a b ×ˢ S,
        f (seamTransverseMap c q p) ∂(volume.prod ν) :=
      lintegral_const_mul' J _ ENNReal.ofReal_ne_top
    _ ≤ J * ∫⁻ σ in Ioo a b, ∫⁻ w in S,
        f (seamTransverseMap c q (σ, w)) ∂ν := by
      gcongr
      rw [← Measure.prod_restrict]
      exact lintegral_prod_le _
    _ ≤ J * (volume (Ioo a b) * M) := by
      gcongr
      calc
        _ ≤ ∫⁻ _σ in Ioo a b, M := setLIntegral_mono' measurableSet_Ioo hslice
        _ = volume (Ioo a b) * M := by simp only [lintegral_const,
          Measure.restrict_apply_univ, mul_comm]

end MeasureTheory
end

noncomputable section

open Set Filter MeasureTheory Module
open scoped ENNReal Topology

namespace MeasureTheory

variable {n : ℕ}

private theorem cubicalSeamPatch_eq_zero_transverse_image
    {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    cubicalSeamPatch a b c S = seamTransverseMap c 0 '' (Ioo a b ×ˢ S) := by
  ext x
  constructor
  · intro hx
    have hx0 : x.1 ≠ 0 := (ha.trans hx.1.1).ne'
    refine ⟨(x.1, (c / x.1) • x.2), ⟨hx.1, hx.2⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change ((x.1 + 0) / c) • ((c / x.1) • x.2) = x.2
      rw [add_zero, smul_smul]
      have heq : (x.1 / c) * (c / x.1) = 1 := by field_simp [hc.ne', hx0]
      rw [heq, one_smul]
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y.1 ≠ 0 := (ha.trans hy.1.1).ne'
    refine ⟨hy.1, ?_⟩
    change (c / y.1) • (((y.1 + 0) / c) • y.2) ∈ S
    rw [add_zero, smul_smul]
    have heq : (c / y.1) * (y.1 / c) = 1 := by field_simp [hc.ne', hy0]
    rw [heq, one_smul]
    exact hy.2

private theorem cubicalSeamPatch_subset_transverse_image
    {a b c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 ≤ q)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hstar : StarConvex ℝ 0 S) :
    cubicalSeamPatch a b c S ⊆ seamTransverseMap c q '' (Ioo a b ×ˢ S) := by
  intro x hx
  have hx0 : 0 < x.1 := ha.trans hx.1.1
  have hxq : 0 < x.1 + q := by linarith
  let w := (c / (x.1 + q)) • x.2
  have hw : w ∈ S := by
    have ht : 0 ≤ x.1 / (x.1 + q) := div_nonneg hx0.le hxq.le
    have ht1 : x.1 / (x.1 + q) ≤ 1 := (div_le_one hxq).mpr (by linarith)
    have hs := hstar.smul_mem hx.2 ht ht1
    have heq : (x.1 / (x.1 + q)) • ((c / x.1) • x.2) = w := by
      dsimp only [w]
      rw [smul_smul]
      congr 1
      field_simp [hx0.ne', hxq.ne']
    rwa [heq] at hs
  refine ⟨(x.1, w), ⟨hx.1, hw⟩, ?_⟩
  apply Prod.ext
  · rfl
  · change ((x.1 + q) / c) • ((c / (x.1 + q)) • x.2) = x.2
    rw [smul_smul]
    have heq : ((x.1 + q) / c) * (c / (x.1 + q)) = 1 := by
      field_simp [hc.ne', hxq.ne']
    rw [heq, one_smul]

private theorem lintegral_cubicalSeamPatch_le
    {a b c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 ≤ q)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hstar : StarConvex ℝ 0 S) {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {M : ℝ≥0∞} (hslice : ∀ σ ∈ Ioo a b,
      (∫⁻ w in S, f (seamTransverseMap c q (σ, w))) ≤ M) :
    (∫⁻ x in cubicalSeamPatch a b c S, f x
      ∂((volume : Measure ℝ).prod volume)) ≤
      ENNReal.ofReal (((b + q) / c) ^ n) * (volume (Ioo a b) * M) := by
  exact (lintegral_mono_set
    (cubicalSeamPatch_subset_transverse_image ha hc hq hstar)).trans
    (by
      simpa using lintegral_seamTransverseMap_image_le
        (volume : Measure (EuclideanSpace ℝ (Fin n))) hc (by linarith) hS hslice)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem lintegral_enorm_sq_eq_eLpNorm_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using hh.symm

omit [NormedSpace ℝ F] in
private theorem seam_error_transverse_eq
    {h c q σ : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) (hsq : σ + q ≠ 0)
    (g : ℝ × EuclideanSpace ℝ (Fin n) → F)
    (τ : EuclideanSpace ℝ (Fin n) → F) (w : EuclideanSpace ℝ (Fin n)) :
    g (seamReciprocalMap (2 * h * q) c q (seamTransverseMap c q (σ, w))) -
      τ ((c / (seamTransverseMap c q (σ, w)).1) •
        (seamTransverseMap c q (σ, w)).2) =
      g (2 * h * q / (σ + q), w) - τ ((1 + q / σ) • w) := by
  have hfirst : seamReciprocalMap (2 * h * q) c q
      (seamTransverseMap c q (σ, w)) = (2 * h * q / (σ + q), w) := by
    apply Prod.ext
    · rfl
    · change (c / (σ + q)) • (((σ + q) / c) • w) = w
      rw [smul_smul]
      have heq : c / (σ + q) * ((σ + q) / c) = 1 := by field_simp [hc, hsq]
      rw [heq, one_smul]
  rw [hfirst]
  congr 2
  change (c / σ) • (((σ + q) / c) • w) = (1 + q / σ) • w
  rw [smul_smul]
  congr 1
  field_simp [hc, hσ]

omit [NormedSpace ℝ F] in
private theorem aestronglyMeasurable_cubicalSeam_trace
    {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume) :
    AEStronglyMeasurable (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
      τ ((c / x.1) • x.2))
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) := by
  have ht : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => τ p.2)
      ((volume : Measure ℝ).prod volume) := hτ.aestronglyMeasurable.comp_snd
  have ht' := ht.comp_seamReciprocalMap ((volume : Measure ℝ).prod volume)
    (A := 1) (q := 0) (by norm_num) hc.ne'
  have htB : AEStronglyMeasurable
      (fun x => (fun p : ℝ × EuclideanSpace ℝ (Fin n) => τ p.2)
        (seamReciprocalMap 1 c 0 x))
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) :=
    ht'.mono_measure (Measure.restrict_mono_set _ (by
      intro x hx
      change 0 < x.1 + 0
      linarith [hx.1.1]))
  simpa only [seamReciprocalMap, add_zero] using htB

omit [NormedSpace ℝ F] in
/-- The genuine seam trace is L² on the actual finite patch. Its
measurability is derived with a noncollapsed auxiliary coordinate. -/
theorem MemLp.cubicalSeam_trace
    {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume) :
    MemLp (fun x : ℝ × EuclideanSpace ℝ (Fin n) => τ ((c / x.1) • x.2)) 2
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) := by
  have hmeas := aestronglyMeasurable_cubicalSeam_trace ha hc hτ (S := S) (b := b)
  have hτS : MemLp τ 2 (volume.restrict S) := hτ.mono_measure Measure.restrict_le_self
  have hslices : ∀ σ ∈ Ioo a b,
      (∫⁻ w in S, ‖τ ((c / (seamTransverseMap c 0 (σ, w)).1) •
        (seamTransverseMap c 0 (σ, w)).2)‖ₑ ^ 2) ≤ eLpNorm τ 2 (volume.restrict S) ^ 2 := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := (ha.trans hσ.1).ne'
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) =>
        τ ((c / (seamTransverseMap c 0 (σ, w)).1) •
          (seamTransverseMap c 0 (σ, w)).2)) = τ := by
      funext w
      change τ ((c / σ) • (((σ + 0) / c) • w)) = τ w
      rw [add_zero, smul_smul]
      have hcoef : c / σ * (σ / c) = 1 := by field_simp [hc.ne', hσ0]
      rw [hcoef, one_smul]
    simp_rw [congrFun hfun]
    exact (lintegral_enorm_sq_eq_eLpNorm_sq _ hτS.aestronglyMeasurable).le
  have hb := lintegral_seamTransverseMap_image_le
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hc
    (q := 0) (a := a) (b := b)
    (f := fun x => ‖τ ((c / x.1) • x.2)‖ₑ ^ 2)
    (M := eLpNorm τ 2 (volume.restrict S) ^ 2) (by linarith) hS hslices
  rw [← cubicalSeamPatch_eq_zero_transverse_image ha hc] at hb
  have hfinite : (∫⁻ x in cubicalSeamPatch a b c S,
      ‖τ ((c / x.1) • x.2)‖ₑ ^ 2 ∂((volume : Measure ℝ).prod volume)) < ∞ :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.pow_lt_top hτS.eLpNorm_lt_top)))
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmeas).mpr
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hfinite

omit [NormedSpace ℝ F] in
private theorem aestronglyMeasurable_seam_error
    {a b c h q : ℝ} (ha : 0 < a) (hc : 0 < c) (hh : 0 < h) (hq : 0 < q)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g ((volume : Measure ℝ).prod volume))
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume) :
    AEStronglyMeasurable (fun x => g (seamReciprocalMap (2 * h * q) c q x) -
      τ ((c / x.1) • x.2))
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) := by
  have hg' := hg.comp_seamReciprocalMap ((volume : Measure ℝ).prod volume)
    (q := q) (by positivity : 0 < 2 * h * q) hc.ne'
  have hgB : AEStronglyMeasurable
      (fun x => g (seamReciprocalMap (2 * h * q) c q x))
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) :=
    hg'.mono_measure (Measure.restrict_mono_set _ (by
    intro x hx
    change 0 < x.1 + q
    linarith [hx.1.1]))
  exact hgB.sub (aestronglyMeasurable_cubicalSeam_trace ha hc hτ)

/-- An actual face edge trace induces the genuine inward normal L² trace on
a bounded seam patch. The datum τ may be the zero extension of the original
face trace. The two endpoint functions below retain their actual values;
only the harmless extension outside the face is global. -/
theorem tendsto_eLpNorm_cubicalSeam_normal_slice_sub
    {a b c h : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hh : 0 < h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (hstar : StarConvex ℝ 0 S)
    {g : ℝ × EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g ((volume : Measure ℝ).prod volume))
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume)
    (htrace : Tendsto (fun v : ℝ => eLpNorm (fun w => g (v, w) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun q : ℝ => eLpNorm (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (seamReciprocalMap (2 * h * q) c q x) - τ ((c / x.1) • x.2)) 2
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let M : ℝ → ℝ≥0∞ := fun q => ⨆ σ : Ici a,
    eLpNorm (fun w => g (2 * h * q / (σ.1 + q), w) -
      τ ((1 + q / σ.1) • w)) 2 (volume.restrict S)
  have hM : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hr : 0 < (r : ℝ) := by exact_mod_cast hr0
    filter_upwards [eventually_eLpNorm_seam_face_error_le hτ hbounded htrace
      hh ha (ε := (r : ℝ)) hr] with q hq
    have hMr : M q ≤ ENNReal.ofReal (r : ℝ) := by
      dsimp only [M]
      exact iSup_le (fun σ : Ici a => hq σ.1 σ.2)
    exact hMr.trans (by simpa only [ENNReal.ofReal_coe_nnreal] using hrε.le)
  let err : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → F := fun q x =>
    g (seamReciprocalMap (2 * h * q) c q x) - τ ((c / x.1) • x.2)
  let μ := ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict
    (cubicalSeamPatch a b c S)
  let J : ℝ≥0∞ := ENNReal.ofReal (((b + 1) / c) ^ n)
  have hI : Tendsto (fun q => ∫⁻ x, ‖err q x‖ₑ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun q => J * (volume (Ioo a b) * M q ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hp : Tendsto (fun q => M q ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ENNReal.Tendsto.pow (n := 2) hM
      have hv := ENNReal.Tendsto.const_mul hp (a := volume (Ioo a b))
        (Or.inr measure_Ioo_lt_top.ne)
      have hJ := ENNReal.Tendsto.const_mul hv (a := J) (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using hJ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) ?_
    have hMfinite : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), M q < ∞ :=
      (tendsto_order.mp hM).2 ∞ (by simp)
    filter_upwards [hMfinite, self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with q hMf hq0 hq1
    change 0 < q at hq0
    have hslices : ∀ σ ∈ Ioo a b,
        (∫⁻ w in S, ‖err q (seamTransverseMap c q (σ, w))‖ₑ ^ 2) ≤ M q ^ 2 := by
      intro σ hσ
      have hσ0 : 0 < σ := ha.trans hσ.1
      have hsq : σ + q ≠ 0 := ne_of_gt (by linarith)
      have hfn : (fun w => err q (seamTransverseMap c q (σ, w))) =
          (fun w => g (2 * h * q / (σ + q), w) - τ ((1 + q / σ) • w)) := by
        funext w
        exact seam_error_transverse_eq hc.ne' hσ0.ne' hsq g τ w
      have hle : eLpNorm (fun w => err q (seamTransverseMap c q (σ, w))) 2
          (volume.restrict S) ≤ M q := by
        rw [hfn]
        exact le_iSup (fun σ : Ici a => eLpNorm
          (fun w => g (2 * h * q / (σ.1 + q), w) - τ ((1 + q / σ.1) • w)) 2
          (volume.restrict S)) ⟨σ, hσ.1.le⟩
      have hmem : MemLp (fun w => err q (seamTransverseMap c q (σ, w))) 2
          (volume.restrict S) := hle.trans_lt hMf
      rw [lintegral_enorm_sq_eq_eLpNorm_sq _ hmem.aestronglyMeasurable]
      exact pow_le_pow_left₀ zero_le hle 2
    have hb := lintegral_cubicalSeamPatch_le ha hc hq0.le hS hstar
      (b := b) (f := fun x => ‖err q x‖ₑ ^ 2) (M := M q ^ 2) hslices
    apply hb.trans
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hbq : 0 ≤ (b + q) / c := div_nonneg (by linarith) hc.le
    exact pow_le_pow_left₀ hbq
      (div_le_div_of_nonneg_right (by linarith) hc.le) n
  have hnorm : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), eLpNorm (err q) 2 μ =
      (∫⁻ x, ‖err q x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    change 0 < q at hq
    have hmeas : AEStronglyMeasurable (err q) μ :=
      aestronglyMeasurable_seam_error ha hc hh hq hg hτ
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmeas
  have hroot := hI.ennrpow_const (1 / 2 : ℝ)
  have hroot0 : Tendsto (fun q => (∫⁻ x, ‖err q x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hroot
  exact hroot0.congr' (Filter.Eventually.mono hnorm (fun _ h => h.symm))

/-- The actual normal slices are L² at every sufficiently small positive
depth, and converge in L² to the same L² seam trace. The only assumed trace
is the original face-edge trace, before the nonlinear seam substitution. -/
theorem eventually_memLp_and_tendsto_cubicalSeam_normal_trace
    {a b c h : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hh : 0 < h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) (hstar : StarConvex ℝ 0 S)
    {g : ℝ × EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g ((volume : Measure ℝ).prod volume))
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 volume)
    (htrace : Tendsto (fun v : ℝ => eLpNorm (fun w => g (v, w) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    MemLp (fun x : ℝ × EuclideanSpace ℝ (Fin n) => τ ((c / x.1) • x.2)) 2
        (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) ∧
      (∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
        MemLp (fun x => g (seamReciprocalMap (2 * h * q) c q x)) 2
          (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S))) ∧
      Tendsto (fun q : ℝ => eLpNorm (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
        g (seamReciprocalMap (2 * h * q) c q x) - τ ((c / x.1) • x.2)) 2
        (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := hτ.cubicalSeam_trace ha hc hS (b := b)
  have hlim := tendsto_eLpNorm_cubicalSeam_normal_slice_sub
    ha hab hc hh hS hbounded hstar hg hτ htrace
  refine ⟨ht, ?_, hlim⟩
  filter_upwards [(tendsto_order.mp hlim).2 ∞ (by simp)] with q hq
  have he : MemLp (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (seamReciprocalMap (2 * h * q) c q x) - τ ((c / x.1) • x.2)) 2
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) := hq
  have hsum := he.add ht
  change MemLp (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
    (g (seamReciprocalMap (2 * h * q) c q x) - τ ((c / x.1) • x.2)) +
      τ ((c / x.1) • x.2)) 2
      (((volume : Measure ℝ).prod volume).restrict (cubicalSeamPatch a b c S)) at hsum
  simpa only [sub_add_cancel] using hsum

end MeasureTheory
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {n : ℕ}

private theorem measurableSet_openCoordinateCube (h : ℝ) (m : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| < h} := by
  have hset : {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| < h} =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | |x i| < h} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter (fun i =>
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const).measurableSet)

private theorem measurableSet_positiveSeamPatch
    {a b c : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    MeasurableSet (cubicalSeamPatch a b c S) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (hS.preimage ((measurable_const.div measurable_fst).smul measurable_snd))

private theorem measurePreserving_faceEdgeCoordinates (h : ℝ) :
    MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (finSuccEquivProd n).symm (h - p.1, p.2))
      ((volume : Measure ℝ).prod volume) volume := by
  have hs : MeasurePreserving
      (finSuccEquivProd n).toHomeomorph.toMeasurableEquiv volume
      ((volume : Measure ℝ).prod volume) := measurePreserving_finSuccEquivProd n
  have hi := MeasurePreserving.symm
    (finSuccEquivProd n).toHomeomorph.toMeasurableEquiv hs
  have hp := (volume.measurePreserving_sub_left h).prod
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin n))))
  exact hi.comp hp

private theorem faceEdgePoint_mem_openCube
    {h v : ℝ} (hv : 0 < v) (hvh : v < 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ S) :
    (finSuccEquivProd n).symm (h - v, w) ∈
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h} := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change |h - v| < h
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · change |w j| < h
    exact hS hw j

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual degree-zero extension from one positive face has the derived
normal seam trace. Only the original face function on its open cube and its
original edge trace on the trimmed patch are assumed to be L². -/
theorem eventually_memLp_and_tendsto_positiveFace_normal_trace
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < Real.sqrt 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hstar : StarConvex ℝ 0 S)
    (hScube : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hφ : MemLp φ 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h}))
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 (volume.restrict S))
    (htrace : Tendsto (fun v : ℝ => eLpNorm
      (fun w => φ ((finSuccEquivProd n).symm (h - v, w)) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    MemLp (fun y : ℝ × EuclideanSpace ℝ (Fin n) =>
      τ ((Real.sqrt 2 * h / y.1) • y.2)) 2
      (((volume : Measure ℝ).prod volume).restrict
        (cubicalSeamPatch a b (Real.sqrt 2 * h) S)) ∧
    (∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      MemLp (fun y => φ (faceProjection h (positiveSeamPoint q y))) 2
        (((volume : Measure ℝ).prod volume).restrict
          (cubicalSeamPatch a b (Real.sqrt 2 * h) S))) ∧
    Tendsto (fun q : ℝ => eLpNorm
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) =>
        φ (faceProjection h (positiveSeamPoint q y)) -
          τ ((Real.sqrt 2 * h / y.1) • y.2)) 2
      (((volume : Measure ℝ).prod volume).restrict
        (cubicalSeamPatch a b (Real.sqrt 2 * h) S)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbounded := EuclideanSpace.isBounded_of_forall_abs_le
    (fun z hz i => (hScube hz i).le)
  let C := {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h}
  let φ₀ := C.indicator φ
  let τ₀ := S.indicator τ
  let g : ℝ × EuclideanSpace ℝ (Fin n) → F := fun p =>
    φ₀ ((finSuccEquivProd n).symm (h - p.1, p.2))
  let B := cubicalSeamPatch a b (Real.sqrt 2 * h) S
  let μ := ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict B
  have hCm : MeasurableSet C := measurableSet_openCoordinateCube h (n + 1)
  have hBm : MeasurableSet B := measurableSet_positiveSeamPatch hS
  have hφ₀ : MemLp φ₀ 2 volume := (memLp_indicator_iff_restrict hCm).mpr hφ
  have hτ₀ : MemLp τ₀ 2 volume := (memLp_indicator_iff_restrict hS).mpr hτ
  have hg : AEStronglyMeasurable g ((volume : Measure ℝ).prod volume) :=
    hφ₀.aestronglyMeasurable.comp_measurePreserving (measurePreserving_faceEdgeCoordinates h)
  have htrace₀ : Tendsto (fun v : ℝ => eLpNorm (fun w => g (v, w) - τ₀ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply htrace.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 2 * h by positivity)).filter_mono
        nhdsWithin_le_nhds] with v hv hvh
    change 0 < v at hv
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hS] with w hw
    dsimp only [g, φ₀, τ₀]
    rw [indicator_of_mem (faceEdgePoint_mem_openCube hv hvh hScube hw),
      indicator_of_mem hw]
  have hc : 0 < Real.sqrt 2 * h := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hh
  obtain ⟨ht, hm, hl⟩ := eventually_memLp_and_tendsto_cubicalSeam_normal_trace
    ha hab hc hh hS hbounded hstar hg hτ₀ htrace₀
  have htEq : (fun y : ℝ × EuclideanSpace ℝ (Fin n) =>
      τ₀ ((Real.sqrt 2 * h / y.1) • y.2)) =ᵐ[μ]
        (fun y => τ ((Real.sqrt 2 * h / y.1) • y.2)) := by
    filter_upwards [ae_restrict_mem hBm] with y hy
    exact indicator_of_mem hy.2 τ
  have hquery : ∀ q : ℝ, 0 < q → q < Real.sqrt 2 * h - b →
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) =>
        g (seamReciprocalMap (2 * h * q) (Real.sqrt 2 * h) q y)) =ᵐ[μ]
        (fun y => φ (faceProjection h (positiveSeamPoint q y))) := by
    intro q hq hqm
    filter_upwards [ae_restrict_mem hBm] with y hy
    have hmem := positiveSeamPoint_mem_first_facePyramid hh ha hq hqm hstar hScube hy
    have hface : faceProjection h (positiveSeamPoint q y) ∈ C := hmem.2.2
    have hyq : y.1 + q ≠ 0 := (show 0 < y.1 + q by linarith [hy.1.1]).ne'
    change φ₀ ((finSuccEquivProd n).symm
      (h - 2 * h * q / (y.1 + q), (Real.sqrt 2 * h / (y.1 + q)) • y.2)) = _
    rw [← degreeZero_positiveSeamPoint_eq φ₀ hyq]
    exact indicator_of_mem hface φ
  refine ⟨MemLp.ae_eq htEq ht, ?_, ?_⟩
  · filter_upwards [hm, self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr hbc)).filter_mono nhdsWithin_le_nhds] with q hm hq hqm
    change 0 < q at hq
    exact MemLp.ae_eq (hquery q hq hqm) hm
  · apply hl.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr hbc)).filter_mono nhdsWithin_le_nhds] with q hq hqm
    change 0 < q at hq
    exact eLpNorm_congr_ae ((hquery q hq hqm).sub htEq)

/-- Two original face-edge traces with the same datum yield the same actual
normal seam trace on both physical sides, on one radius below the outer-face
margin. The actual pyramid inclusions are retained for restriction of each
separate one-face Sobolev construction. -/
theorem exists_pos_radius_positiveFaces_common_normal_trace
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < Real.sqrt 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hstar : StarConvex ℝ 0 S)
    (hScube : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {φPos φNeg : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hφPos : MemLp φPos 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h}))
    (hφNeg : MemLp φNeg 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h}))
    {τ : EuclideanSpace ℝ (Fin n) → F} (hτ : MemLp τ 2 (volume.restrict S))
    (htracePos : Tendsto (fun v : ℝ => eLpNorm
      (fun w => φPos ((finSuccEquivProd n).symm (h - v, w)) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htraceNeg : Tendsto (fun v : ℝ => eLpNorm
      (fun w => φNeg ((finSuccEquivProd n).symm (h - v, w)) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let B := cubicalSeamPatch a b (Real.sqrt 2 * h) S
    let μ := ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict B
    let T := fun y : ℝ × EuclideanSpace ℝ (Fin n) => τ ((Real.sqrt 2 * h / y.1) • y.2)
    let UPos := fun q y => φPos (faceProjection h (positiveSeamPoint q y))
    let UNeg := fun q y => φNeg (faceProjection h (positiveFaceSwap n (positiveSeamPoint (-q) y)))
    ∃ r : ℝ, 0 < r ∧ r < Real.sqrt 2 * h - b ∧ MemLp T 2 μ ∧
      (∀ q ∈ Ioo 0 r, MemLp (UPos q) 2 μ ∧ MemLp (UNeg q) 2 μ ∧
        ∀ y ∈ B,
          finSuccEquivProd (n + 1) (positiveSeamPoint q y) ∈
            facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |w i| < h} ∧
          finSuccEquivProd (n + 1) (positiveFaceSwap n (positiveSeamPoint (-q) y)) ∈
            facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |w i| < h}) ∧
      Tendsto (fun q : ℝ => eLpNorm (fun y => UPos q y - T y) 2 μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun q : ℝ => eLpNorm (fun y => UNeg q y - T y) 2 μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨ht, hp, hlp⟩ := eventually_memLp_and_tendsto_positiveFace_normal_trace
    hh ha hab hbc hS hstar hScube hφPos hτ htracePos
  obtain ⟨_, hm, hlm⟩ := eventually_memLp_and_tendsto_positiveFace_normal_trace
    hh ha hab hbc hS hstar hScube hφNeg hτ htraceNeg
  have hevent := hp.and (hm.and
    ((eventually_lt_nhds (sub_pos.mpr hbc)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨r₀, hr₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  let r := min r₀ ((Real.sqrt 2 * h - b) / 2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hrmargin : r < Real.sqrt 2 * h - b :=
    (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r, hr, hrmargin, ht, ?_, hlp, ?_⟩
  · intro q hq
    have hqr : q ∈ Ioo 0 r₀ := ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hqp, hqm, hqmargin⟩ := hsmall hqr
    refine ⟨hqp, ?_, ?_⟩
    · simpa only [positiveFaceSwap_positiveSeamPoint, neg_neg] using hqm
    · intro y hy
      exact ⟨positiveSeamPoint_mem_first_facePyramid hh ha hq.1 hqmargin hstar hScube hy,
        positiveSeamPoint_mem_second_facePyramid hh ha hq.1 hqmargin hstar hScube hy⟩
  · simpa only [positiveFaceSwap_positiveSeamPoint, neg_neg] using hlm

end MeasureTheory
end
