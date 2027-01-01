/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted estimate of the outgoing scalar speed from the initial trace.
-/
import CentralSecant

/-! # From the upper barrier to a bound on the scalar speed

Use the prescribed trace as the value at zero in the supporting-line
inequality. The value assigned to the supplied family at that index
is irrelevant. In real Ricci flow time d is twice the complex dimension.
-/

open Set Filter
open scoped Topology

namespace MMPCheck

/-- The upper barrier and corrected concavity bound the speed at every
proper time. The exponential estimate removes the log density ratio P. -/
theorem concave_initial_speed {X : Type*} {T d C : ℝ}
    {F V : ℝ → X → ℝ} {U P : X → ℝ} {ε : ℝ → ℝ}
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (trace : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - U x| ≤ ε t)
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (upper : ∀ t ∈ Ioo 0 T, ∀ x, F t x ≤ U x + t * (2 * P x + C))
    (deriv : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => F s x) (V t x) t) :
    ∀ t ∈ Ioo 0 T, ∀ x, V t x ≤ 2 * P x + C + d ∧
      Real.exp (V t x / 2 - P x) ≤ Real.exp ((C + d) / 2) := by
  intro t ht x
  let f : ℝ → ℝ := fun s => if s = 0 then U x else F s x
  have h₀ : f 0 = U x := by simp [f]
  have he (s : ℝ) (hs : 0 < s) : f s = F s x := ite_eq_right hs.ne'
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    rw [h₀]
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT ht.1, trace, hε.eventually (gt_mem_nhds hδ)]
      with s hs htr hsmall
    rw [he s hs.1, Real.dist_eq]
    exact (htr x).trans_lt hsmall
  have hconc : ConcaveOn ℝ (Ioo 0 T) (fun s => f s - d * s * Real.log s) := by
    apply (hc x).congr
    intro s hs
    simp only [he s hs.1]
  have hd : HasDerivAt f (V t x) t := by
    refine (deriv t ht x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with s hs
    exact he s hs
  have hsec := central_speed_bound ht hconc hf hd
  rw [he t ht.1, h₀] at hsec
  have hbar : (F t x - U x) / t ≤ 2 * P x + C := by
    rw [div_le_iff₀ ht.1]
    linarith only [upper t ht x]
  have hv : V t x ≤ 2 * P x + C + d := by linarith only [hsec, hbar]
  exact ⟨hv, Real.exp_le_exp.mpr (by linarith only [hv])⟩

end MMPCheck
