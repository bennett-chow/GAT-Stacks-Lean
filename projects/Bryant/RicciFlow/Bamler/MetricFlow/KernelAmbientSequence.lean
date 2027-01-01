/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuityAmbient
/-! # One ambient sequence before all terminal kernel rows -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- One ambient sequence, chosen before every terminal kernel row. -/
theorem HasSimultaneousAmbientAt.exists_kernel_ambient_sequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (a : I) (hc : F.HasSimultaneousAmbientAt a)
    (r : ℕ → I) (hr : ∀ n, a < r n)
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (a : ℝ))) :
    ∃ e : ∀ n, Metric.CommonEmbedding (F.Slice a) (F.Slice (r n)),
      ∀ (T : I) (haT : a < T),
        ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T), ∀ w : F.Slice T,
          Tendsto (fun n => (e (n + N)).cost (F.kernelProbability a T haT.le w)
            (F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) w))
            atTop (𝓝 0) := by
  classical
  obtain ⟨U, hUI, haU, ⟨ε, hε, hnear⟩, E, hE⟩ :=
    hc.exists_integrable_couplings_tendsto F a
  let e (n : ℕ) : Metric.CommonEmbedding (F.Slice a) (F.Slice (r n)) :=
    if h : (r n : ℝ) ∈ U then E ⟨r n, h, ne_of_gt (hr n)⟩
    else Classical.choice Metric.CommonEmbedding.nonempty
  have hrU : ∀ᶠ n in atTop, (r n : ℝ) ∈ U := by
    have h := hrlim.eventually (Ioo_mem_nhds
      (show (a : ℝ) - ε < a by linarith) (show (a : ℝ) < a + ε by linarith))
    exact h.mono fun n hn => hnear ⟨(r n).property, hn⟩
  refine ⟨e, ?_⟩
  intro T haT
  have hrT : ∀ᶠ n in atTop, r n ≤ T :=
    ((tendsto_order.mp hrlim).2 (T : ℝ) haT).mono fun _ hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrU.and hrT)
  refine ⟨N, (fun n hn => (hN n hn).2), ?_⟩
  intro w
  let J := I ∩ Iic (T : ℝ)
  let μ := F.conjugateHeatKernel T w
  have hcost := (hE J inter_subset_left ⟨a.property, haT.le⟩ μ
    (F.conjugateHeatKernel_variance_ne_top hF T w)).2.2
  let s (n : ℕ) : ↥((J ∩ U) \ {(a : ℝ)}) :=
    ⟨r (n + N), ⟨⟨(r (n + N)).property, (hN (n + N) (Nat.le_add_left N n)).2⟩,
      (hN (n + N) (Nat.le_add_left N n)).1⟩, ne_of_gt (hr (n + N))⟩
  have hs : Tendsto s atTop
      (comap (fun t : ↥((J ∩ U) \ {(a : ℝ)}) => (t : ℝ)) (𝓝 (a : ℝ))) :=
    tendsto_comap_iff.mpr (hrlim.comp (tendsto_add_atTop_nat N))
  apply (hcost.comp hs).congr'
  apply Eventually.of_forall
  intro n
  dsimp [e]
  rw [dite_eq_left (hN (n + N) (Nat.le_add_left N n)).1]
  rfl
/-- Future continuity and one actual later point supply one sequence of ambients
before every tested terminal time and point. Full slice support is not required. -/
theorem IsFutureContinuousAt.exists_kernel_ambient_sequence
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (a : I) (hc : F.IsFutureContinuousAt a)
    (T₀ : I) (haT₀ : a < T₀) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < r n)
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (a : ℝ))) :
    ∃ e : ∀ n, Metric.CommonEmbedding (F.Slice a) (F.Slice (r n)),
      ∀ (T : I) (haT : a < T),
        ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T), ∀ w : F.Slice T,
          Tendsto (fun n => (e (n + N)).cost (F.kernelProbability a T haT.le w)
            (F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) w))
            atTop (𝓝 0) := by
  let Q := F.restrict (show I ∩ Ici (a : ℝ) ⊆ I from inter_subset_left)
  let a' : ↥(I ∩ Ici (a : ℝ)) := ⟨a, a.property, (show (a : ℝ) ≤ a from le_rfl)⟩
  let r' (n : ℕ) : ↥(I ∩ Ici (a : ℝ)) := ⟨r n, (r n).property, (hr n).le⟩
  have hne (t : ↥(I ∩ Ici (a : ℝ)))
      (ht : (t : ℝ) ∈ Ioo ((a : ℝ) - ((T₀ : ℝ) - a))
        ((a : ℝ) + ((T₀ : ℝ) - a))) : Nonempty (Q.Slice t) := by
    have hle : (⟨t, t.property.1⟩ : I) ≤ T₀ := by
      change (t : ℝ) ≤ T₀
      have := ht.2
      linarith
    let μ := F.kernelProbability ⟨t, t.property.1⟩ T₀ hle w₀
    exact @nonempty_of_isProbabilityMeasure (F.Slice ⟨t, t.property.1⟩)
      (F.measurableSpace ⟨t, t.property.1⟩) μ μ.property
  have hQ := (Q.isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_least
    (hF.restrict F inter_subset_left) a' (fun t => t.property.2)
    (sub_pos.mpr haT₀) hne).mp hc
  obtain ⟨e, he⟩ := hQ.exists_kernel_ambient_sequence Q
    (hF.restrict F inter_subset_left) a' r' hr hrlim
  refine ⟨e, ?_⟩
  intro T haT
  exact he ⟨T, T.property, haT.le⟩ haT
end Bamler.MetricFlow
