/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Primitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Full half-line range of an actual positive primitive -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace intervalIntegral

/-- The literal primitive has full closed and open forward images; growth is
proved from its continuous positive lower speed, rather than supplied. -/
theorem primitive_full_forward_range {q : ℝ → ℝ} (hq : Continuous q)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ t ∈ Ici (0 : ℝ), c ≤ q t) (r₀ : ℝ) :
    let R := fun t => r₀ + ∫ u in (0 : ℝ)..t, q u
    (∀ t, HasDerivAt R (q t) t) ∧
    (∀ t ∈ Ici (0 : ℝ), r₀ + c * t ≤ R t) ∧
    StrictMonoOn R (Ici 0) ∧ Tendsto R atTop atTop ∧
    R '' Ici 0 = Ici r₀ ∧ R '' Ioi 0 = Ioi r₀ := by
  dsimp only
  let R := fun t => r₀ + ∫ u in (0 : ℝ)..t, q u
  have hd (t : ℝ) : HasDerivAt R (q t) t := by
    exact (intervalIntegral.hasDerivAt_primitive_of_continuousOn isOpen_univ
      ordConnected_univ (mem_univ 0) (mem_univ t) hq.continuousOn).const_add r₀
  have hR : Continuous R := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have h0 : R 0 = r₀ := by simp [R]
  have hg (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : r₀ + c * t ≤ R t := by
    have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      hR.continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hlo t (interior_subset ht))
      0 (by simp) t ht ht
    rw [h0] at h
    linarith
  have hm : StrictMonoOn R (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hR.continuousOn
    intro t ht
    rw [(hd t).deriv]
    exact hc.trans_le (hlo t (interior_subset ht))
  have htop : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 0 ((b - r₀) / c))] with t ht
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htc : (b - r₀) / c ≤ t := le_trans (le_max_right _ _) ht
    have := (div_le_iff₀ hc).mp htc
    have := hg t ht0
    nlinarith
  refine ⟨hd, hg, hm, htop, ?_, ?_⟩
  · simpa only [h0] using hR.continuousOn.image_Ici_of_monotoneOn hm.monotoneOn htop
  · simpa only [h0] using hR.continuousOn.image_Ioi_of_strictMonoOn hm htop


end intervalIntegral
