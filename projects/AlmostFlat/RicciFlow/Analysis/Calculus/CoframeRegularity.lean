/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothDifferentialEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of actual maps preserving smooth local coframes

This upgrades transition maps between local realizations. It does not upgrade
the original weak coframe in its original smooth atlas.
-/

noncomputable section
open Set
open scoped ContDiff
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable map whose actual pullback of a smooth target coframe is
a smooth source form is smooth. Target invertibility and all identities are
required only on the stated target domain. -/
theorem contDiffOn_of_pullback_eq
    {U : Set P} (hU : IsOpen U) {V : Set Q} (hV : IsOpen V)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiffOn ℝ ∞ theta V)
    (hinverse : ∀ z ∈ V, (theta z).IsInvertible)
    (omega : P → P →L[ℝ] E) (homega : ContDiffOn ℝ ∞ omega U)
    {f : P → Q} (hf : DifferentiableOn ℝ f U) (hmap : MapsTo f U V)
    (hpull : ∀ x ∈ U, (theta (f x)).comp (fderiv ℝ f x) = omega x) :
    ContDiffOn ℝ ∞ f U := by
  let A : Q → E →L[ℝ] Q := fun z => (theta z).inverse
  have hA : ContDiffOn ℝ ∞ A V := by
    intro z hz
    exact ((hinverse z hz).contDiffAt_map_inverse.comp z
      (htheta.contDiffAt (hV.mem_nhds hz))).contDiffWithinAt
  have hleft (z : Q) (hz : z ∈ V) : (A z).comp (theta z) = ContinuousLinearMap.id ℝ Q := by
    obtain ⟨e, he⟩ := hinverse z hz
    dsimp only [A]
    rw [← he, ContinuousLinearMap.inverse_equiv]
    ext v
    simp
  apply contDiffOn_of_fderiv_eq_smooth hU hf hmap
    (fun q => (A q.2).comp (omega q.1))
  · exact (hA.comp contDiffOn_snd (fun _ hq => hq.2)).clm_comp
      (homega.comp contDiffOn_fst (fun _ hq => hq.1))
  · intro x hx
    rw [← hpull x hx, ← ContinuousLinearMap.comp_assoc, hleft _ (hmap hx),
      ContinuousLinearMap.id_comp]

end LocalCoframe
