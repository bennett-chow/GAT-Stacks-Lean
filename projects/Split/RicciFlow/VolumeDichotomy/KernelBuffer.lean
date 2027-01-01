/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Kernel mass retained in compact spatial buffers

These probability-measure statements supply the compact-time tightness,
positive chart mass, and intersection steps in `lem:geometric-closed-diagonal`.
They concern actual measures and weak convergence; no metric-flow compactness
or splitting conclusion is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A weakly continuous family of probability measures on a compact time set
admits one compact spatial buffer for the whole time set. -/
theorem exists_compact_kernel_buffer
    {X T : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace T]
    (μ : T → ProbabilityMeasure X) {J : Set T} (hJ : IsCompact J)
    (hμ : ContinuousOn μ J) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ t ∈ J, (μ t : Measure X) Kᶜ ≤ ε := by
  have hi : IsCompact (μ '' J) := hJ.image_of_continuousOn hμ
  have ht := isTightMeasureSet_of_isCompact_closure hi.closure
  obtain ⟨K, hK, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨K, hK, ?_⟩
  intro t ht
  exact hmass (μ t : Measure X) ⟨μ t, ⟨t, ht, rfl⟩, rfl⟩

/-- Positive mass in an open chart persists in weakly convergent
approximating pole probabilities. This is the measure-theoretic retention
step once local kernel convergence has identified the limiting probability. -/
theorem eventually_open_kernel_mass_gt
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {l : Filter ι} {μ : ProbabilityMeasure X} {ν : ι → ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 μ)) {B : Set X} (hB : IsOpen B)
    {a : ℝ≥0∞} (ha : a < (μ : Measure X) B) :
    ∀ᶠ i in l, a < (ν i : Measure X) B := by
  exact eventually_lt_of_lt_liminf
    (ha.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hB))
    ⟨0, Eventually.of_forall (fun _ => bot_le)⟩

/-- Any chart with more mass than the complement of a buffer meets that
buffer. This is the intersection used before the geometric distance-buffer
argument; neither set needs a measurability assumption. -/
theorem nonempty_inter_of_kernel_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {B K : Set X} {a : ℝ≥0∞}
    (hB : a < μ B) (hK : μ Kᶜ ≤ a) : (B ∩ K).Nonempty := by
  by_contra h
  have hs : B ⊆ Kᶜ := by
    intro x hx hxK
    exact h ⟨x, hx, hxK⟩
  exact (not_lt_of_ge ((measure_mono hs).trans hK)) hB

/-- Uniform spatial density error gives a uniform compact-domain test
integral error. Relative volume densities may be absorbed into the displayed
kernel densities, so this also applies after smooth geometric embeddings. -/
theorem compact_kernel_integral_error_le
    {X : Type*} [MeasurableSpace X] (m : Measure X) {K : Set X}
    (hm : m K < ∞) (f ρ ρ' : X → ℝ)
    (hi : IntegrableOn (fun x => f x * ρ x) K m)
    (hi' : IntegrableOn (fun x => f x * ρ' x) K m)
    {C δ : ℝ} (hC : ∀ x ∈ K, |f x| ≤ C)
    (hρ : ∀ x ∈ K, |ρ' x - ρ x| ≤ δ) :
    |(∫ x in K, f x * ρ' x ∂m) - ∫ x in K, f x * ρ x ∂m| ≤ C * δ * m.real K := by
  rw [← integral_sub hi' hi]
  apply (show ‖∫ x in K, f x * ρ' x - f x * ρ x ∂m‖ ≤ C * δ * m.real K from ?_)
  apply norm_setIntegral_le_of_norm_le_const hm
  intro x hx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC x hx) (hρ x hx) (abs_nonneg _) ((abs_nonneg _).trans (hC x hx))

end RicciFlow.VolumeDichotomy
