/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CompactChartSequence

/-! # The first derivative has only one possible limit

All further uniform limits on the patch agree on its interior by the
result on uniform limits of derivatives. Thus the original derivatives
converge at every interior point. We do not select a different limiting
potential for each chart.
-/

open Set Filter
open scoped Topology

namespace Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : ℕ → E → F} {g : E → F}

/-- The full sequence of derivatives converges pointwise in the
interior. The value convergence assumed here is only pointwise. -/
theorem fderiv_tendsto_on_patch (hk : IsCompact K)
    (df : ∀ j, DifferentiableOn ℝ (f j) (interior K))
    (value : ∀ x ∈ interior K, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (eq : Equicontinuous (fun j (x : K) => fderiv ℝ (f j) x))
    {S : Set (E →L[ℝ] F)} (hs : IsCompact S) (bound : ∀ j, ∀ x ∈ K, fderiv ℝ (f j) x ∈ S)
    {x : E} (hx : x ∈ interior K) :
    Tendsto (fun j => fderiv ℝ (f j) x) atTop (𝓝 (fderiv ℝ g x)) := by
  refine tendsto_of_subseq_tendsto fun n hn => ?_
  obtain ⟨m, D, strict, _, lim⟩ := patch_subsequence
    (f := fun j => fderiv ℝ (f j)) hk eq hs bound n
  have tend : Tendsto (fun j => n (m j)) atTop atTop := hn.comp strict.tendsto_atTop
  have der : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn (f := fun j => f (n (m j))) isOpen_interior
      (lim.mono interior_subset)
      (fun j y hy => ((df _ y hy).differentiableAt (isOpen_interior.mem_nhds hy)).hasFDerivAt)
      (fun y hy => (value y hy).comp tend) hx
  rw [der.fderiv]
  exact ⟨m, lim.tendsto_at (interior_subset hx)⟩

end Real
