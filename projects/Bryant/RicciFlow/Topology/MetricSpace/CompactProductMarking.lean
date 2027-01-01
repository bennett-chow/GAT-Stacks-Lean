/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Global marking from a compact transverse section and an axial coordinate -/
noncomputable section
open Set Function Topology
namespace RicciFlow.Topology
variable {N Y : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [PathConnectedSpace N] [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]

/-- An open local marking of a connected space by an infinite tube is bijective
when a genuine continuous height records its axial parameter and its central
section embeds. Properness follows from compactness of the transverse section.
-/
theorem bijective_of_compact_axial_marking (j : N × ℝ → Y) (hj : IsLocalHomeomorph j)
    (b : Y → ℝ) (hb : Continuous b) (height : ∀ z, b (j z) = z.2)
    (hzero : Injective (fun x : N => j (x,0))) : Bijective j := by
  have hcomp : b ∘ j = Prod.snd := funext height
  have hprop : IsProperMap j := isProperMap_of_comp_of_t2 hj.continuous hb
    (hcomp.symm ▸ isProperMap_snd_of_compactSpace)
  have hsur : Surjective j := by
    rw [← range_eq_univ]
    exact (show IsClopen (range j) from
      ⟨hprop.isClosedMap.isClosed_range,hj.isOpenMap.isOpen_range⟩).eq_univ (range_nonempty j)
  let : PathConnectedSpace Y := hsur.pathConnectedSpace hj.continuous
  have hcov : IsCoveringMap j := by
    intro y
    have hloc (z : N × ℝ) (_ : z ∈ j ⁻¹' {y}) :
        ∃ e : OpenPartialHomeomorph (N × ℝ) Y, z ∈ e.source ∧ e = j := by
      obtain ⟨e,he,hj'⟩ := hj z
      exact ⟨e,he,hj'.symm⟩
    exact hprop.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
      ((hprop.isCompact_preimage isCompact_singleton).finite
        (IsDiscrete.of_openPartialHomeomorph j subset_rfl hloc)) hloc
  let q := j (Classical.arbitrary N,0)
  have hq (z : j ⁻¹' {q}) : z.val = (Classical.arbitrary N,0) := by
    have hz : j z.val = q := z.2
    have ht : z.val.2 = 0 :=
      (height z.val).symm.trans ((congrArg b hz).trans (height (Classical.arbitrary N,0)))
    have hsrc : (z.val.1,0) = z.val := Prod.ext rfl ht.symm
    exact Prod.ext (hzero ((congrArg j hsrc).trans hz)) ht
  refine ⟨fun x y h => ?_,hsur⟩
  let γ : Path.Homotopic.Quotient (j x) q := ⟦PathConnectedSpace.somePath (j x) q⟧
  let x' : j ⁻¹' {j x} := ⟨x,rfl⟩
  let y' : j ⁻¹' {j x} := ⟨y,h.symm⟩
  have he : hcov.monodromy γ x' = hcov.monodromy γ y' :=
    Subtype.ext ((hq _).trans (hq _).symm)
  have hback := congrArg (hcov.monodromy γ.symm) he
  rw [← hcov.monodromy_trans_apply,← hcov.monodromy_trans_apply,
    γ.trans_symm,hcov.monodromy_refl] at hback
  exact congrArg Subtype.val hback

end RicciFlow.Topology
