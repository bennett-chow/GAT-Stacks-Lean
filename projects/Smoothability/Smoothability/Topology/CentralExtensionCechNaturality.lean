/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCoveredCocycles
public import Smoothability.Topology.CentralExtensionCechObstruction

/-! # Naturality of the actual central-extension Čech obstruction -/

public section
noncomputable section
open CategoryTheory Topology

namespace Smoothability
variable {X Y ι κ A E G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]
  (U : ι → Set X) (V : κ → Set Y) (f : C(X, Y)) (r : ι → κ)
  (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))

/-- The original transition equation persists under pullback of covered spaces. -/
theorem IsCechOneCocycle.coveredPullback (g : CechContinuousCochain V G 1)
    (hg : IsCechOneCocycle V g) :
    IsCechOneCocycle U (cechCoveredPullback U V f r hf 1 g) := by
  intro a x
  exact hg (r ∘ a) (cechCoveredOverlapMap U V f r hf a x)

variable (S : GroupExtension (Multiplicative A) E G) (hS : IsEmbedding S.inl)
  (hc : S.inl.range ≤ Subgroup.center E)
  (g : CechContinuousCochain V G 1) (hg : IsCechOneCocycle V g)
  (l : CechContinuousCochain V E 1)
  (hl : ∀ (a : Fin 2 → κ) (x : cechOverlap V a), S.rightHom (l a x) = g a x)

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [IsTopologicalGroup E] in
include hl in
/-- Pulling back actual lift functions still lifts the pulled-back original transitions. -/
theorem cechCoveredLift_rightHom (a : Fin 2 → ι) (x : cechOverlap U a) :
    S.rightHom (cechCoveredPullback U V f r hf 1 l a x) =
      cechCoveredPullback U V f r hf 1 g a x :=
  hl (r ∘ a) (cechCoveredOverlapMap U V f r hf a x)

omit [IsTopologicalAddGroup A] in
/-- The kernel defect of the pulled-back lifts is the actual pullback of the original defect. -/
theorem cechLiftDefect_coveredPullback :
    cechLiftDefect U S hS (cechCoveredPullback U V f r hf 1 g)
      (IsCechOneCocycle.coveredPullback U V f r hf g hg)
      (cechCoveredPullback U V f r hf 1 l)
      (cechCoveredLift_rightHom U V f r hf S g l hl) =
        cechCoveredPullback U V f r hf 2 (cechLiftDefect V S hS g hg l hl) := by
  funext a
  apply ContinuousMap.ext
  intro x
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [cechLiftDefect_inl]
  exact (cechLiftDefect_inl V S hS g hg l hl (r ∘ a)
    (cechCoveredOverlapMap U V f r hf a x)).symm

/-- The fixed-cover obstruction class commutes with actual pullback of covered spaces. -/
theorem cechLiftObstructionClass_coveredPullback :
    cechLiftObstructionClass U S hS hc (cechCoveredPullback U V f r hf 1 g)
      (IsCechOneCocycle.coveredPullback U V f r hf g hg)
      (cechCoveredPullback U V f r hf 1 l)
      (cechCoveredLift_rightHom U V f r hf S g l hl) =
        cechCoveredCohomologyMap (R := ℤ) U V f r hf 2
          (cechLiftObstructionClass V S hS hc g hg l hl) := by
  rw [cechLiftObstructionClass, cechLiftObstructionClass, cechCoveredCohomologyMap_class]
  apply congrArg (cechContinuousClass U 2)
  apply Subtype.ext
  exact cechLiftDefect_coveredPullback U V f r hf S hS g hg l hl

end Smoothability
