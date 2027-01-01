/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.GradientLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong local L² and passage to quadratic integral expressions -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

structure StrongL2 (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop where
  source : ∀ i, MemLp (f i) 2 μ
  limit : MemLp g 2 μ
  tendsto : Tendsto (fun i => eLpNorm (f i - g) 2 μ) atTop (𝓝 0)

variable {f h : ℕ → X → ℝ} {g k : X → ℝ}

theorem StrongL2.toLp (H : StrongL2 μ f g) :
    Tendsto (fun i => (H.source i).toLp _) atTop (𝓝 (H.limit.toLp _)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f H.source g H.limit).2 H.tendsto

theorem StrongL2.mono_measure (H : StrongL2 μ f g) (hν : ν ≤ μ) : StrongL2 ν f g :=
  ⟨fun i => (H.source i).mono_measure hν, H.limit.mono_measure hν,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.tendsto
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hν)⟩

theorem StrongL2.congr (H : StrongL2 μ f g) (hs : ∀ i, f i =ᵐ[μ] h i) (hl : g =ᵐ[μ] k) :
    StrongL2 μ h k :=
  ⟨fun i => (H.source i).ae_eq (hs i), H.limit.ae_eq hl,
    H.tendsto.congr (fun i => eLpNorm_congr_ae ((hs i).sub hl))⟩

theorem StrongL2.const (hf : MemLp g 2 μ) : StrongL2 μ (fun _ => g) g := by
  refine ⟨fun _ => hf, hf, ?_⟩
  simp

theorem StrongL2.of_toLp (hs : ∀ i, MemLp (f i) 2 μ) (hv : MemLp g 2 μ)
    (hc : Tendsto (fun i => (hs i).toLp _) atTop (𝓝 (hv.toLp _))) : StrongL2 μ f g :=
  ⟨hs, hv, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hs g hv).1 hc⟩

theorem StrongL2.of_bounded_pointwise [IsFiniteMeasure μ]
    (hs : ∀ i, MemLp (f i) 2 μ) (hv : MemLp g 2 μ) {B : ℝ}
    (hb : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B) (hb' : ∀ᵐ x ∂μ, |g x| ≤ B)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) : StrongL2 μ f g := by
  apply StrongL2.of_toLp hs hv
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hm (i) := ((hs i).sub hv).aestronglyMeasurable.pow 2
  have hsq : Tendsto (fun i => ∫ x, (f i x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
    suffices Tendsto (fun i => ∫ x, (f i x - g x) ^ 2 ∂μ) atTop
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) by simpa using this
    apply tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hm)
    · refine ⟨(2 * B) ^ 2, Eventually.of_forall fun i => ?_⟩
      filter_upwards [hb i, hb'] with x hx hy
      change |(f i x - g x) ^ 2| ≤ _
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      exact (abs_sub (f i x) (g x)).trans (by linarith)
    · filter_upwards [hc] with x hx
      simpa using (hx.sub_const (g x)).pow 2
  have heq (i) := dist_toLp_sq (hs i) hv
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, ← heq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hh

theorem StrongL2.integral_mul (H : StrongL2 μ f g) (J : StrongL2 μ h k) :
    Tendsto (fun i => ∫ x, f i x * h i x ∂μ) atTop (𝓝 (∫ x, g x * k x ∂μ)) := by
  have heq {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      inner ℝ (ha.toLp _) (hb.toLp _) = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  simpa only [heq] using Filter.Tendsto.inner (𝕜 := ℝ) H.toLp J.toLp

end DifferentialGeometry.HarmonicRadius
