/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentHeatLifts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredKernelPhase

/-! # A global real height parallel on every regular chart of a tangent slice -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped NNReal Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
universe u

/-- One function is defined on the entire metric slice and agrees with a smooth
affine function on every chart which is defined across its time. -/
def IsRegularParallelHeight {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (E : ℝ)
    (v : F.Slice t → ℝ) : Prop :=
  LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) v ∧
    ∀ (φ : F.RegularChart) (ht : (t : ℝ) ∈ interior φ.times),
      let w := v ∘ φ.slice ⟨t, interior_subset ht⟩
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ w ∧ ∀ y, normGradSqFun (φ.metric t) w y = E ∧
        ∀ u v : TangentSpace (𝓡 φ.dim) y, hessFun (φ.metric t) w y u v = 0

def HasRegularParallelHeight {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (E : ℝ) : Prop :=
  ∃ v : F.Slice t → ℝ, IsRegularParallelHeight F t E v

def HasNonconstantRegularParallelHeight {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (E : ℝ) :
    Prop := ∃ v : F.Slice t → ℝ, (∃ x y, v x ≠ v y) ∧ IsRegularParallelHeight F t E v

theorem HasNonconstantRegularParallelHeight.toRegularParallelHeight {I : Set ℝ}
    {F : MetricFlow.{u} I} {t : I} {E : ℝ} (h : HasNonconstantRegularParallelHeight F t E) :
    HasRegularParallelHeight F t E := by
  obtain ⟨v, _, hv⟩ := h
  exact ⟨v, hv⟩

private theorem anchor_phase_factor {z : ℂ} {c : ℝ} (hz : ‖z‖ = Real.exp (-c)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ x : ℂ, x = ξ * ((Real.exp c : ℂ) * (x * z)) := by
  let w := (Real.exp c : ℂ) * z
  have hw : ‖w‖ = 1 := by
    rw [show ‖w‖ = ‖(Real.exp c : ℂ)‖ * ‖z‖ from norm_mul _ _, hz, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  refine ⟨w⁻¹, by simp [hw], fun x => ?_⟩
  calc x = w⁻¹ * (x * w) := by field_simp
       _ = _ := by dsimp [w]; ring

private theorem earlier_good_time {T t : ℝ} {Z : Set ℝ} (h : volume (Ioo (-T) 0 \ Z) = 0)
    (ht : t ∈ Ioo (-T) 0) : ∃ a ∈ Z, a ∈ Ioo (-T) t := by
  by_contra! hnone
  have hz : volume (Ioo (-T) t) = 0 := measure_mono_null (t := Ioo (-T) 0 \ Z) (fun x hx =>
    ⟨⟨hx.1, hx.2.trans ht.2⟩, fun hZ => hnone x hZ hx⟩) h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  linarith only [ht.1, hz]

private theorem later_good_time {T t : ℝ} {Z : Set ℝ} (h : volume (Ioo (-T) 0 \ Z) = 0)
    (ht : t ∈ Ioo (-T) 0) : ∃ s ∈ Z, s ∈ Ioo t 0 := by
  by_contra! hnone
  have hz : volume (Ioo t 0) = 0 := measure_mono_null (t := Ioo (-T) 0 \ Z) (fun x hx =>
    ⟨⟨ht.1.trans hx.1, hx.2⟩, fun hZ => hnone x hZ hx⟩) h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  linarith only [ht.2, hz]

/-- Complex heat evolution of a bounded measurable character obeys the exact Markov law. -/
theorem kernelHeightPhase_reproduction {I : Set ℝ} (F : MetricFlow.{u} I) (a t s : I)
    (hat : a ≤ t) (hts : t ≤ s) (x : F.Slice s) (b : F.Slice a → ℝ) (hb : Measurable b) :
    F.kernelHeightPhase a b s (hat.trans hts) x =
      ∫ y, F.kernelHeightPhase a b t hat y ∂F.kernel t s hts x := by
  unfold MetricFlow.kernelHeightPhase
  rw [← F.kernel_comp a t s hat hts]
  apply ProbabilityTheory.Kernel.integral_comp
  rw [F.kernel_comp]
  exact Integrable.of_bound (continuous_circlePhase.measurable.comp hb).aestronglyMeasurable 1
    (Eventually.of_forall fun y => (norm_circlePhase (b y)).le)

/-- The heat phases suffice even when the actual time domain is conull with gaps
and the approximating steady manifolds only converge as measured flows. -/
theorem HasHeatLiftsOn.ae_exists_regularParallelHeight {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {T E : ℝ} (H : HasHeatLiftsOn Q.flow (Ioo (-T) 0) E) :
    ∀ᵐ t : ℝ, ∀ (_ht : t ∈ Ioo (-T) 0) (hQ : t ∈ Q.times),
      ∃ v : Q.flow.Slice ⟨t, hQ⟩ → ℝ, (0 < E → ∃ x y, v x ≠ v y) ∧
        IsRegularParallelHeight Q.flow ⟨t, hQ⟩ E v := by
  obtain ⟨Z, hZ, hnull, hflow⟩ := H
  have hgood : ∀ᵐ r : ℝ, r ∈ Ioo (-T) 0 → r ∈ Z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with r hr hrW
    exact Classical.byContradiction (fun hh => hr ⟨hrW, hh⟩)
  filter_upwards [hgood] with t ht htW htQ
  obtain ⟨a, ha, hat⟩ := earlier_good_time hnull htW
  let a₀ : Q.times := ⟨a, (hZ ha).2⟩
  let t₀ : Q.times := ⟨t, htQ⟩
  obtain ⟨p⟩ := Q.nonempty_slice a₀
  obtain ⟨q⟩ := Q.nonempty_slice t₀
  obtain ⟨b, hL, _, hb⟩ := hflow a₀ ha p
  have measurable_b := hL.continuous.measurable
  let z (s : Q.times) (has : a₀ ≤ s) (x : Q.flow.Slice s) :=
    Q.flow.kernelHeightPhase a₀ b s has x
  have he (s : Q.times) (has : a₀ ≤ s) (x : Q.flow.Slice s) :
      heatCircle (Q.flow.kernel a₀ s has x) b = z s has x :=
    heatCircle_eq_integral _ measurable_b
  obtain ⟨v, hv, _, hz, hvz⟩ := hb t₀ (ht htW) hat.2 q
  dsimp only at hz hvz
  rw [he, neg_mul] at hz
  obtain ⟨ξ, hξ, hrot⟩ := anchor_phase_factor hz
  have hnon (hE : 0 < E) : ∃ x y, v x ≠ v y := by
    by_contra! hconst
    obtain ⟨s, hs, hts⟩ := later_good_time hnull htW
    let s₀ : Q.times := ⟨s, (hZ hs).2⟩
    obtain ⟨p'⟩ := Q.nonempty_slice s₀
    obtain ⟨_, _, _, hnorm, _⟩ := hb s₀ hs (hat.2.trans hts.1) p'
    dsimp only at hnorm
    rw [he] at hnorm
    have heq (x : Q.flow.Slice t₀) : z t₀ hat.2.le x = z t₀ hat.2.le q := by
      rw [← he, ← he, hvz x, hconst x q]
      exact (hvz q).symm
    have hr : z s₀ (hat.2.trans hts.1).le p' = z t₀ hat.2.le q := by
      change Q.flow.kernelHeightPhase _ _ _ _ _ = _
      rw [kernelHeightPhase_reproduction Q.flow a₀ t₀ s₀ hat.2.le hts.1.le p' b measurable_b]
      change (∫ y, z t₀ hat.2.le y ∂Q.flow.kernel t₀ s₀ hts.1.le p') = _
      simp only [heq, integral_const, probReal_univ, one_smul]
    rw [hr, hz] at hnorm
    have hn := Real.exp_injective hnorm
    change -(E * (t - a)) = -E * (s - a) at hn
    nlinarith [mul_pos hE (sub_pos.mpr hts.1)]
  refine ⟨v, hnon, hv, fun φ hφ => ?_⟩
  refine φ.parallel_lift_of_anchored_kernel_phase a₀ b measurable_b E ?_ hφ hat.2 v
    hv.continuous ξ hξ ?_
  · filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton (μ := volume) (0 : ℝ))] with r hrg hr0 hr har y
    have hneg : r < 0 := lt_of_le_of_ne (Q.subset (φ.times_subset hr)) (fun hh => hr0 hh)
    let s : Q.times := ⟨r, φ.times_subset hr⟩
    obtain ⟨_, _, _, hh, _⟩ := hb s (hrg ⟨hat.1.trans har, hneg⟩) har (φ.slice ⟨r, hr⟩ y)
    dsimp only at hh
    rw [he] at hh
    change ‖z s har.le (φ.slice ⟨r, hr⟩ y)‖ ^ 2 = _
    rw [hh, sq, ← Real.exp_add]
    congr 1
    ring
  · intro y
    let x := φ.slice ⟨t, interior_subset hφ⟩ y
    have hz' := hvz x
    rw [he, he] at hz'
    change circlePhase (v x) = ξ * ((Real.exp (E * (t - a)) : ℂ) * z t₀ hat.2.le x)
    rw [hz']
    exact hrot _

theorem HasHeatLiftsOn.ae_hasRegularParallelHeight {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {T E : ℝ} (H : HasHeatLiftsOn Q.flow (Ioo (-T) 0) E) :
    ∀ᵐ t : ℝ, ∀ (_ht : t ∈ Ioo (-T) 0) (hQ : t ∈ Q.times),
      HasRegularParallelHeight Q.flow ⟨t, hQ⟩ E := by
  filter_upwards [H.ae_exists_regularParallelHeight] with t ht htW hQ
  obtain ⟨v, _, hv⟩ := ht htW hQ
  exact ⟨v, hv⟩

/-- Extend the nonconstant parallel lifts over a countable exhaustion of the ancient interval. -/
theorem ae_nonconstant_parallel_of_window_lifts {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {E : ℝ} (hE : 0 < E) (hW : ∀ n : ℕ, HasHeatLiftsOn Q.flow (Ioo (-((n : ℝ) + 1)) 0) E) :
    ∀ᵐ t : ℝ, t < 0 → ∀ ht : t ∈ Q.times,
      HasNonconstantRegularParallelHeight Q.flow ⟨t, ht⟩ E := by
  have hall := ae_all_iff.mpr (fun n => (hW n).ae_exists_regularParallelHeight)
  filter_upwards [hall] with t h ht₀ htQ
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  obtain ⟨v, hv, hφ⟩ := h n ⟨by linarith, ht₀⟩ htQ
  exact ⟨v, hv hE, hφ⟩

end BryantBlueprint.SphericalEnd
