/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.Lifting

/-! # Homomorphism lifting from a simply connected topological group -/

public section
noncomputable section

namespace Smoothability

variable {S E G : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]

/-- A continuous homomorphism from a simply connected group lifts uniquely through any
given covering homomorphism. Multiplicativity follows from uniqueness on the product domain. -/
theorem existsUnique_coveringHomLift (p : E →ₜ* G) (hp : IsCoveringMap p) (f : S →ₜ* G) :
    ∃! F : S →ₜ* E, p.comp F = f := by
  obtain ⟨F, ⟨hF1, hF⟩, hUnique⟩ := hp.existsUnique_continuousMap_lifts
    f.toContinuousMap 1 1 (by simp)
  have hproj (s : S) : p (F s) = f s := congrFun hF s
  have hmul (a b : S) : F (a * b) = F a * F b := by
    have heq : (fun z : S × S => F (z.1 * z.2)) = fun z => F z.1 * F z.2 :=
      hp.eq_of_comp_eq (F.continuous.comp continuous_mul)
        ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)) (by
          funext z
          change p (F (z.1 * z.2)) = p (F z.1 * F z.2)
          rw [hproj, map_mul p, hproj, hproj, map_mul f])
        (1, 1) (by simp only [one_mul, hF1])
    exact congrFun heq (a, b)
  let L : S →ₜ* E :=
    { toContinuousMap := F
      map_one' := hF1
      map_mul' := hmul }
  refine ⟨L, ?_, ?_⟩
  · apply DFunLike.ext
    exact hproj
  · intro H hH
    have he : H.toContinuousMap = F := hUnique H.toContinuousMap ⟨H.map_one, by
      funext s
      exact DFunLike.congr_fun hH s⟩
    apply DFunLike.ext
    intro s
    exact ContinuousMap.congr_fun he s

end Smoothability
