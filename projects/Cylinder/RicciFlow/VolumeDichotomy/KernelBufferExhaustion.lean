/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBuffer
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.Linarith

/-! # Time-uniform tightness from compact-domain kernel continuity

Only the masses of the compact exhaustion sets need to be continuous in time.
No weak continuity for noncompactly supported tests, and no pre-existing
uniform tightness, is assumed. This is the finite-time-cover step in the
closed diagonal, expressed through Dini's theorem.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A nested compact exhaustion and continuity of its kernel masses give
uniform mass capture on every compact time interval. -/
theorem compact_exhaustion_captures_kernel_mass_uniformly
    {X T : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [TopologicalSpace T]
    (μ : T → Measure X) [∀ t, IsProbabilityMeasure (μ t)]
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hexhaust : ⋃ n, K n = univ) {J : Set T} (hJ : IsCompact J)
    (hcont : ∀ n, ContinuousOn (fun t => (μ t).real (K n)) J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ J, (μ t).real (K N)ᶜ < ε := by
  have hpoint (t : T) : Tendsto (fun n => (μ t).real (K n)) atTop (𝓝 1) := by
    have h : Tendsto (fun n => μ t (K n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hexhaust, measure_univ] using
        (tendsto_measure_iUnion_atTop (μ := μ t) hmono)
    simpa only [Measure.real, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp h
  have hdini := Monotone.tendstoUniformlyOn_of_forall_tendsto hJ hcont
    (fun t _ i j hij => measureReal_mono (hmono hij)) continuousOn_const
    (fun t _ => hpoint t)
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hdini) ε hε).exists
  refine ⟨N, ?_⟩
  intro t ht
  have hdist := hN t ht
  have hc := measureReal_compl (μ := μ t) (hK N).measurableSet
  rw [probReal_univ] at hc
  have hpos : 0 ≤ 1 - (μ t).real (K N) := by rw [← hc]; exact measureReal_nonneg
  rw [hc]
  simpa only [Real.dist_eq, abs_of_nonneg hpos] using hdist

end RicciFlow.VolumeDichotomy
