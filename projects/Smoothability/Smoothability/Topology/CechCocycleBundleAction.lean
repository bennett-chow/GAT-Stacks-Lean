/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundleMap

/-! # The principal right action on the bundle of a continuous Čech cocycle -/

public section
noncomputable section
open Bundle TopologicalSpace

namespace Smoothability
variable {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

local notation "Z" => cechCocycleBundleCore U g hg hU

/-- The original group acts on its cocycle bundle by right translation homeomorphisms. -/
@[expose] def cechCocycleBundleRightTranslation (s : G) : (Z).TotalSpace ≃ₜ (Z).TotalSpace :=
  groupCocycleFiberBundleCore_rightMulHomeomorph (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg) s

/-- Right translation preserves the original base point. -/
theorem cechCocycleBundleRightTranslation_proj (s : G) (p : (Z).TotalSpace) :
    (cechCocycleBundleRightTranslation U hU g hg s p).proj = p.proj := rfl

/-- Right translation has the original group product as its actual fibre value. -/
theorem cechCocycleBundleRightTranslation_snd (s : G) (p : (Z).TotalSpace) :
    (cechCocycleBundleRightTranslation U hU g hg s p).2 = (id (α := G) p.2) * s := rfl

/-- The right action is jointly continuous for the actual glued topology. -/
theorem cechCocycleBundleRightTranslation_continuous :
    Continuous (fun p : (Z).TotalSpace × G =>
      cechCocycleBundleRightTranslation U hU g hg p.2 p.1) :=
  groupCocycleFiberBundleCore_continuous_rightMul (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg)

/-- The identity fixes each actual bundle point. -/
theorem cechCocycleBundleRightTranslation_one (p : (Z).TotalSpace) :
    cechCocycleBundleRightTranslation U hU g hg 1 p = p :=
  congrArg (fun s : G => (⟨p.proj, s⟩ : (Z).TotalSpace)) (mul_one (id (α := G) p.2))

/-- Successive right translations multiply in the original group. -/
theorem cechCocycleBundleRightTranslation_mul (s t : G) (p : (Z).TotalSpace) :
    cechCocycleBundleRightTranslation U hU g hg t
      (cechCocycleBundleRightTranslation U hU g hg s p) =
        cechCocycleBundleRightTranslation U hU g hg (s * t) p :=
  congrArg (fun s : G => (⟨p.proj, s⟩ : (Z).TotalSpace)) (mul_assoc (id (α := G) p.2) s t)

/-- The actual action is free. -/
theorem cechCocycleBundleRightTranslation_free (p : (Z).TotalSpace) (s t : G)
    (h : cechCocycleBundleRightTranslation U hU g hg s p =
      cechCocycleBundleRightTranslation U hU g hg t p) : s = t := by
  have he := congrArg (fun q : (Z).TotalSpace => id (α := G) q.2) h
  change (id (α := G) p.2) * s = (id (α := G) p.2) * t at he
  exact mul_left_cancel he

/-- Each original bundle fibre is a torsor for the actual structure group. -/
theorem cechCocycleBundleRightTranslation_existsUnique (p q : (Z).TotalSpace)
    (h : p.proj = q.proj) :
    ∃! s : G, cechCocycleBundleRightTranslation U hU g hg s p = q :=
  groupCocycleFiberBundleCore_rightMulHomeomorph_existsUnique (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg) p q h

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (l : CechContinuousCochain (fun i => (U i : Set X)) E 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set X)) l)
  (φ : E →ₜ* G)
  (hφ : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a), φ (l a x) = g a x)

/-- The actual bundle map intertwines the original principal right actions. -/
theorem cechCocycleBundleMap_equivariant (s : E)
    (p : (cechCocycleBundleCore U l hl hU).TotalSpace) :
    cechCocycleBundleMap U hU l hl g hg φ hφ (cechCocycleBundleRightTranslation U hU l hl s p) =
      cechCocycleBundleRightTranslation U hU g hg (φ s)
        (cechCocycleBundleMap U hU l hl g hg φ hφ p) :=
  congrArg (fun v : G => (⟨p.proj, v⟩ : (Z).TotalSpace)) (map_mul φ (id (α := E) p.2) s)

end Smoothability
