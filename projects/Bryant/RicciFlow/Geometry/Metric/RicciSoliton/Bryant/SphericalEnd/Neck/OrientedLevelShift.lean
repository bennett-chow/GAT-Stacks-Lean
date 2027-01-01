/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelSection

/-!
# The inward orientation after recentering a marked potential level

A common bracket for the level inside the region of strict axial increase
gives a translated collar with an exact level as its middle. The axial
margin gives a uniform neighborhood in which smaller values of the potential
are exactly the negative collar side.
-/

open Set Function Topology
open scoped Topology ContDiff ContinuousMap
noncomputable section
namespace BryantBlueprint.SphericalEnd

/-- A bracket of width `d` and monotonicity on the double bracket preserve a
width-`d` strict orientation after moving the zero section to the level. -/
theorem exists_oriented_level_shift {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [TopologicalSpace X] (e : A × ℝ → X) (he : IsOpenEmbedding e)
    (f : X → ℝ) (hf : Continuous f) {d c : ℝ} (hd : 0 < d)
    (hb : ∀ a, f (e (a, -d)) ≤ c ∧ c ≤ f (e (a, d)))
    (hder : ∀ a t, t ∈ Ioo (-(2 * d)) (2 * d) → 0 < deriv (fun s => f (e (a, s))) t) :
    ∃ u : C(A, ℝ), (∀ a, u a ∈ Icc (-d) d) ∧ IsOpenEmbedding (e ∘ shiftCollar u) ∧
      (∀ a, f ((e ∘ shiftCollar u) (a, 0)) = c) ∧
      (∀ a t, t ∈ Ioo (-d) 0 → f ((e ∘ shiftCollar u) (a, t)) < c) ∧
      (∀ a t, t ∈ Ioo 0 d → c < f ((e ∘ shiftCollar u) (a, t))) := by
  have hsmall (a : A) (t : ℝ) (ht : t ∈ Ioo (-d) d) := hder a t
    (show t ∈ Ioo (-(2 * d)) (2 * d) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨u, hu, he', hlevel⟩ := exists_level_shift_of_axial_deriv e he f hf hd.le hb hsmall
  have hmono (a : A) : StrictMonoOn (fun t => f (e (a, t))) (Icc (-(2 * d)) (2 * d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      ((hf.comp (he.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn)
    simpa only [interior_Icc, Function.comp_def, id_eq] using hder a
  have hmid (a : A) : u a ∈ Icc (-(2 * d)) (2 * d) :=
    ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩
  have hlevel' (a : A) : f (e (a, u a)) = c := by
    have h := hlevel a
    change f (e (a, 0 + u a)) = c at h
    simpa only [zero_add] using h
  refine ⟨u, hu, he', hlevel, ?_, ?_⟩
  · intro a t ht
    change f (e (a, t + u a)) < c
    rw [← hlevel' a]
    exact hmono a ⟨by linarith [ht.1, (hu a).1], by linarith [ht.2, (hu a).2]⟩
      (hmid a) (by linarith [ht.2])
  · intro a t ht
    change c < f (e (a, t + u a))
    rw [← hlevel' a]
    exact hmono a (hmid a) ⟨by linarith [ht.1, (hu a).1], by linarith [ht.2, (hu a).2]⟩
      (by linarith [ht.1])

end BryantBlueprint.SphericalEnd
