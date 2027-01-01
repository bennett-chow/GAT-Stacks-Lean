/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of normalized traces in smooth volumes.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! # Restrict the given trace to a common isomorphism open

Only preservation of null sets under inverse image is required. A uniform
bound on the Jacobian of the change of resolution is unnecessary.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MMPCheck

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure M} {j : S → M}

/-- Inverse image under a nonsingular map preserves convergence in measure
when the testing volume is finite. The restrictions need be measurable
only at sufficiently small positive times. -/
theorem trace_change_measure (hj : Measure.QuasiMeasurePreserving j μ ν)
    {G : ℝ → M → ℝ} {g : M → ℝ}
    (hG : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G t ∘ j) μ)
    (tr : TendstoInMeasure ν G (𝓝[>] 0) g) :
    TendstoInMeasure μ (fun t => G t ∘ j) (𝓝[>] 0) (g ∘ j) := by
  intro ε hε
  by_contra h
  obtain ⟨O, hO, bad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨a, ha, ha'⟩ := exists_seq_forall_of_frequently (bad.and_eventually hG)
  obtain ⟨b, _, hb⟩ := (tr.comp ha).exists_seq_tendsto_ae
  have good : TendstoInMeasure μ (fun n => G (a (b n)) ∘ j) atTop (g ∘ j) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (ha' (b n)).2) (hj.ae hb)
  obtain ⟨n, hn⟩ := ((good ε hε).eventually hO).exists
  exact (ha' (b n)).1 hn

/-- The prescribed L¹ limit on the supplied resolution implies the
normalized trace in measure of the regular scalar solution. -/
theorem transfer_trace (hj : Measure.QuasiMeasurePreserving j μ ν)
    {G : ℝ → M → ℝ} {g : M → ℝ} {F : ℝ → S → ℝ} {U : S → ℝ}
    (matchT : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) μ ∧ F t = G t ∘ j)
    (matchU : U = g ∘ j)
    (tr : Tendsto (fun t => eLpNorm (G t - g) 1 ν) (𝓝[>] 0) (𝓝 0)) :
    TendstoInMeasure μ F (𝓝[>] 0) U := by
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G t ∘ j) μ := by
    filter_upwards [matchT] with t ht
    rw [← ht.2]
    exact ht.1
  have hs := trace_change_measure hj hm (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero tr)
  exact TendstoInMeasure.congr' (matchT.mono fun _ h => EventuallyEq.of_eq h.2.symm)
    (EventuallyEq.of_eq matchU.symm) hs

end MMPCheck
