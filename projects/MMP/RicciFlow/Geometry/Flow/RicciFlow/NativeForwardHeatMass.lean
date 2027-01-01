/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBallMean
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-! # Initial mass controls moving forward heat mass -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- No regularity of the heat solution at its initial clock beyond the continuous trace. -/
def nativeForwardHeatMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s t T B : ℝ) (U : ℝ → M → ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    s < t → t < T → 0 ≤ B → Ico s T ⊆ D.regular →
    (∀ r ∈ Ioo s T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x) →
    slabLogLaplacian S s (t - s) → IsFiniteMeasure (μ s) →
    nativeContinuousHeat S s T U → (∀ r ∈ Ico s T, ∀ x, 0 ≤ U r x) →
    (∫ x, U t x ∂μ t) ≤ Real.exp (B * (t - s)) * ∫ x, U s x ∂μ s

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private cutRate from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private cut_upper from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private lap_cost cut_limit from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

variable {D : RealTimeInterval}
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma mass_step (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {u : ℝ → Sc} {s a t T B C l : ℝ}
    (hu : nativeInteriorHeat S s T u) (ha : a ∈ Ioo s t) (ht : t < T)
    (hr : Ico s T ⊆ D.regular) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Ioo s T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x)
    (hc : 0 ≤ C) (hp : ∀ r ∈ Ioc s t, ∀ x, 0 ≤ u r x)
    (he : ∀ r ∈ Ioc s t, ∀ x, u r x ≤ C)
    (χ : Sc) (hs : HasCompactSupport χ) (hχ : ∀ x, 0 ≤ χ x) (hl : 0 ≤ l) :
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure II M (g r)
    (∀ r ∈ Ioc s t, (∫ x, |ΔG (g r) χ x| ∂μ r) ≤ l) →
    Real.exp (-B * (t - a)) * (∫ x, χ x * u t x ∂μ t) -
      (∫ x, χ x * u a x ∂μ a) ≤ (t - a) * (C * l) := by
  intro g μ hcost
  have h₁ (r : ℝ) (h : r ∈ Icc 0 (t - a)) : a + r ∈ Ioc s t :=
    ⟨ha.1.trans_le (le_add_of_nonneg_right h.1), by linarith [h.2]⟩
  have h₂ (r : ℝ) (h : r ∈ Icc 0 (t - a)) : a + r ∈ Ioo s T :=
    ⟨(h₁ r h).1, (h₁ r h).2.trans_lt ht⟩
  have hta := sub_pos.mpr ha.2
  obtain ⟨hi, heq⟩ := energy_ftc S hS isOpen_Ioo (Ioo_subset_Ico_self.trans hr)
    u hu.1 B hta h₂ χ hs
  let A (r : ℝ) := Real.exp (-B * r) * ∫ x, cutRate (g (a + r)) u χ B (a + r) x ∂μ (a + r)
  have hpoint : ∀ᵐ r ∂timeMeasure (t - a), A r ≤ C * l := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := t - a))] with r hm
    have h₃ := h₁ r hm
    have h₄ := h₂ r hm
    have h₅ := (cut_upper S hS isOpen_Ioo (Ioo_subset_Ico_self.trans hr) u hu.1 χ hs hχ
      h₄ (hb _ h₄) (hp _ h₃) (he _ h₃) (fun x => (hu.2 _ h₄ x).deriv.le)).trans
        (mul_le_mul_of_nonneg_left (hcost _ h₃) hc)
    exact (mul_le_mul_of_nonneg_left h₅ (Real.exp_pos (-B * r)).le).trans
      (mul_le_of_le_one_left (mul_nonneg hc hl)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) hm.1)))
  have h := integral_mono_ae hi (integrable_const (C * l)) hpoint
  rw [heq, integral_const, timeMeasure_real_univ hta.le, smul_eq_mul] at h
  simpa only [show a + (t - a) = t by ring, add_zero] using h

private lemma mass_interior (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {s a t T B C : ℝ} {u : ℝ → Sc}
    (hu : nativeInteriorHeat S s T u) (ha : a ∈ Ioo s t) (ht : t < T)
    (hr : Ico s T ⊆ D.regular) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Ioo s T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x)
    (hc : 0 ≤ C) (hp : ∀ r ∈ Ioc s t, ∀ x, 0 ≤ u r x)
    (he : ∀ r ∈ Ioc s t, ∀ x, |u r x| ≤ C)
    (hl : slabLogLaplacian S s (t - s)) :
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    IsFiniteMeasure (μ s) →
    Real.exp (-B * (t - a)) * (∫ x, u t x ∂μ t) ≤ ∫ x, u a x ∂μ a := by
  intro μ hμ
  obtain ⟨L, K, hL, hk, hf⟩ := hl
  let χ := logCut L
  have hs := logCut_support L hk
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have hw (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  let Ω := ENNReal.ofReal (Real.exp (B * (T - s))) • μ s
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hlim (r : ℝ) (h : r ∈ Ioc s t) :
      Tendsto (fun j => ∫ x, χ j x * u r x ∂μ r) atTop (𝓝 (∫ x, u r x ∂μ r)) := by
    have hd : μ r ≤ Ω := regular_volume_bound S hS hB hr hb ⟨h.1, h.2.trans_lt ht⟩
    have : IsFiniteMeasure (μ r) := isFiniteMeasure_of_le Ω hd
    exact (cut_limit (μ r) (u r) (u r).contMDiff.continuous C (he r h) χ hχ hw).2
  have hcj : Tendsto (fun j : ℕ => 2 * |K| / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have h₁ := hlim t ⟨ha.1.trans ha.2, le_rfl⟩
  have h₂ := hlim a ⟨ha.1, ha.2.le⟩
  have hz := (hcj.const_mul C).const_mul (t - a)
  rw [mul_zero, mul_zero] at hz
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto' ((h₁.const_mul _).sub h₂) hz fun j => ?_
  refine mass_step S hS hu ha ht hr hB hb hc hp
    (fun r h x => (le_abs_self _).trans (he r h x)) (χ j) (hs j) (fun x => (hχ j x).1)
    (by positivity) ?_
  intro r h
  have hf' := hf (r - s) ⟨sub_nonneg.mpr h.1.le, by linarith [h.2]⟩
  rw [show s + (r - s) = r by ring] at hf'
  obtain ⟨_, hh⟩ := lap_cost (S.family.metric r) L j (hs j) K hf'
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity))

private lemma initial_mass (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {s t T B C : ℝ} {U : ℝ → M → ℝ}
    (hst : s < t) (ht : t < T) (hr : Ico s T ⊆ D.regular) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Ioo s T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x)
    (hu : ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Ico s T ×ˢ (univ : Set M)))
    (hp : ∀ r ∈ Ico s T, ∀ x, 0 ≤ U r x)
    (hc : ∀ r ∈ Ioc s t, ∀ x, |U r x| ≤ C) :
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    IsFiniteMeasure (μ s) →
    (∀ a ∈ Ioo s t, Real.exp (-B * (t - a)) * (∫ x, U t x ∂μ t) ≤ ∫ x, U a x ∂μ a) →
    (∫ x, U t x ∂μ t) ≤ Real.exp (B * (t - s)) * ∫ x, U s x ∂μ s := by
  intro μ hμ hstep
  have hi (a : ℝ) (h : a ∈ Ioo s t) : a ∈ Ico s T := ⟨h.1.le, h.2.trans ht⟩
  have hm (a : ℝ) (h : a ∈ Ioo s t) : AEStronglyMeasurable (U a) (μ s) :=
    (slice_cont hu (hi a h)).aestronglyMeasurable
  have he (a : ℝ) (h : a ∈ Ioo s t) : ∀ᵐ x ∂μ s, ‖U a x‖ ≤ C :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hc a ⟨h.1, h.2.le⟩ x
  have hx (x : M) : Tendsto (fun a => U a x) (𝓝[>] s) (𝓝 (U s x)) := by
    have hh : ContinuousOn (fun a => U a x) (Ico s T) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun a h => ⟨h, mem_univ _⟩)
    rw [← nhdsWithin_Ioo_eq_nhdsGT (hst.trans ht)]
    exact (hh s ⟨le_rfl, hst.trans ht⟩).mono Ioo_subset_Ico_self
  have hlim : Tendsto (fun a => ∫ x, U a x ∂μ s) (𝓝[>] s) (𝓝 (∫ x, U s x ∂μ s)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.mono (Ioo_mem_nhdsGT hst) hm) (Eventually.mono (Ioo_mem_nhdsGT hst) he)
      (integrable_const C) (Eventually.of_forall hx)
  have hid : Tendsto (fun a => a) (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
  have hl := (((hid.const_sub t).const_mul (-B)).rexp).mul_const (∫ x, U t x ∂μ t)
  have hw := (((hid.sub_const s).const_mul (2 * B)).rexp).mul hlim
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hw
  rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg, ← neg_mul]
  apply le_of_tendsto_of_tendsto hl hw
  filter_upwards [Ioo_mem_nhdsGT hst, Ioo_mem_nhdsGT (show s < (s + T) / 2 by linarith)]
    with a ha ha'
  have hsub : Ico s (2 * a - s) ⊆ Ico s T :=
    Ico_subset_Ico le_rfl (by linarith [ha'.2])
  have hd := regular_volume_bound S hS hB (hsub.trans hr)
    (fun r h => hb r ⟨h.1, (hsub (Ioo_subset_Ico_self h)).2⟩)
    (show a ∈ Ioo s (2 * a - s) from ⟨ha.1, by linarith [ha.1]⟩)
  have hia : Integrable (U a) (μ s) := (integrable_const C).mono' (hm a ha) (he a ha)
  have h := integral_mono_measure hd (Eventually.of_forall (hp a (hi a ha)))
    (hia.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    show B * (2 * a - s - s) = 2 * B * (a - s) by ring] at h
  exact (hstep a ha).trans h

/-- The mass at any proper positive lag is controlled by the physical source mass. -/
theorem native_forward_heat_mass (S : SolutionOn (I := II) (M := M) D) :
    nativeForwardHeatMassContract S := by
  intro hS s t T B U μ hst ht hB hr hb hl hμ hU hp
  obtain ⟨C, hc⟩ := hU.2.2 t ⟨hst, ht⟩
  obtain ⟨u, hu, he⟩ := hU.2.1
  refine initial_mass S hS hst ht hr hB hb hU.1 hp hc hμ ?_
  have hh (r : ℝ) (h : r ∈ Ioc s t) : U r = ⇑(u r) :=
    funext (he r ⟨h.1, h.2.trans_lt ht⟩)
  have hpos (r : ℝ) (h : r ∈ Ioc s t) (x : M) : 0 ≤ u r x := by
    rw [← hh r h]
    exact hp r ⟨h.1.le, h.2.trans_lt ht⟩ x
  have hbound (r : ℝ) (h : r ∈ Ioc s t) (x : M) : |u r x| ≤ |C| := by
    rw [← hh r h]
    exact (hc r h x).trans (le_abs_self _)
  intro a ha
  rw [hh t ⟨hst, le_rfl⟩, hh a ⟨ha.1, ha.2.le⟩]
  exact mass_interior S hS hu ha ht hr hB hb (abs_nonneg C) hpos hbound hl hμ

end DifferentialGeometry.PDE.RicciFlow
end
