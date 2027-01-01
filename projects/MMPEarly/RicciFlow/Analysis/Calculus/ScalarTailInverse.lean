/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricInverseOnImage
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Canonical smooth scalar inverse on the whole open tail -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ScalarTailInverse

/-- The existing full-image family API operates for the canonical inverse on
an open scalar tail, with all jet continuity derived from ordinary smoothness. -/
theorem canonical_inverse_on_open_tail {R q : ℝ → ℝ} {r₀ : ℝ}
    (hR : ContDiffOn ℝ ∞ R (Ioi 0))
    (hinj : InjOn R (Ioi 0)) (himage : R '' Ioi 0 = Ioi r₀)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (q t) t)
    (hq : ∀ t ∈ Ioi (0 : ℝ), 0 < q t) :
    let S := Function.invFunOn R (Ioi 0)
    ContDiffOn ℝ ∞ S (Ioi r₀) ∧
    (∀ r ∈ Ioi r₀, S r ∈ Ioi 0 ∧ R (S r) = r ∧
      HasDerivAt S (1 / q (S r)) r) ∧
    (∀ t ∈ Ioi (0 : ℝ), S (R t) = t) := by
  have hi : ∀ t ∈ Ioi (0 : ℝ), (fderiv ℝ R t).IsInvertible := by
    intro t ht
    exact ⟨_, ((hd t ht).hasFDerivAt_equiv (ne_of_gt (hq t ht))).fderiv.symm⟩
  obtain ⟨_, hs, _, hright, hleft, _⟩ := ParametricInverse.invFunOn_smoothOn_joint_image
    (fun _ : PUnit.{1} => R) isOpen_Ioi (fun _ => hR)
    (fun j => continuousOn_iteratedFDeriv_const isOpen_Ioi hR j)
    (fun _ => hinj) (fun _ => hi)
  have hs' : ContDiffOn ℝ ∞ (Function.invFunOn R (Ioi 0)) (Ioi r₀) := by
    simpa only [himage] using hs PUnit.unit
  refine ⟨hs', ?_, hleft PUnit.unit⟩
  intro r hr
  have hr' : r ∈ R '' Ioi 0 := himage.symm ▸ hr
  have hri := hright PUnit.unit r hr'
  refine ⟨hri.1, hri.2, ?_⟩
  have he : ∀ᶠ y in 𝓝 r, R (Function.invFunOn R (Ioi 0) y) = y := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
    exact (hright PUnit.unit y (himage.symm ▸ hy)).2
  simpa only [one_div] using (hd _ hri.1).of_local_left_inverse
    (hs'.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr))
    (ne_of_gt (hq _ hri.1)) he


end ScalarTailInverse
