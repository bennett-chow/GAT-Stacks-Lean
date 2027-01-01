/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianAnnulus

/-!
# Causal regularity when the amplitude vanishes near the zero phase

A smooth amplitude supported away from small phase values permits every real
time power. The phase need not have a positive lower bound on the entire domain:
local vanishing of the actual amplitude handles the complementary region.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual phase-local vanishing of the amplitude gives causal Cq regularity
for every real gap power, without a globally positive phase hypothesis. -/
theorem contDiffOn_causal_gaussian_of_amplitude_zero
    {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : E × ℝ → ℝ}
    (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    {c : ℝ} (hc : 0 < c) (hz : ∀ z ∈ U, S z < c → A z = 0) (a : ℝ) :
    ContDiffOn ℝ q ({z : E × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U := by
  intro x hx
  by_cases hs : S x < c
  · have hn : ∀ᶠ z in 𝓝 x, z ∈ U ∧ S z < c :=
      (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).and
        ((hS.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto
        (gt_mem_nhds hs))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hn] with z hz'
    by_cases ht : 0 < z.2
    · rw [indicator_of_mem (show z ∈ {z : E × ℝ | 0 < z.2} from ht), hz z hz'.1 hz'.2, mul_zero]
    · rw [indicator_of_notMem (show z ∉ {z : E × ℝ | 0 < z.2} from ht)]
  · let V := U ∩ {z | c / 2 < S z}
    have hV : IsOpen V := hS.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
    have hxV : x ∈ V := ⟨hx, by change c / 2 < S x; linarith⟩
    have hreg := contDiffOn_causal_gaussian_of_phase_lower_bound hV
      (hS.mono inter_subset_left) (hA.mono inter_subset_left) (half_pos hc)
      (fun z hz _ => hz.2.le) a
    exact (hreg.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt

end HeatParametrix
