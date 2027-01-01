/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CechCocycleBundle
public import Smoothability.Topology.CechCoveredPullback
public import Smoothability.Topology.CechGaugeTransform
import Mathlib.Tactic.FinCases
/-! # Changing refinement index maps is an actual change of the original local frames. -/
public section
noncomputable section
open TopologicalSpace
universe u
namespace Smoothability
variable {X ι κ G : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)

omit [Group G] in
/-- Evaluating a tuple-indexed cochain equals reading its actual two endpoint indices. -/
theorem cechTransitionAt_eq_cochain (a : Fin 2 → ι)
    (x : cechOverlap (fun i => (U i : Set X)) a) :
    cechTransitionAt U g (a 0) (a 1) x.val (x.property 0) (x.property 1) = g a x := by
  have h : ![a 0, a 1] = a := by
    ext i
    fin_cases i <;> rfl
  have heval (b c : Fin 2 → ι) (hbc : b = c)
      (u : cechOverlap (fun i => (U i : Set X)) b)
      (v : cechOverlap (fun i => (U i : Set X)) c) (huv : u.val = v.val) :
      g b u = g c v := by
    subst c
    exact congrArg (g b) (Subtype.ext huv)
  exact heval _ _ h _ _ rfl

variable (W : κ → Opens X) (r s : κ → ι)
  (hr : ∀ i, (W i : Set X) ⊆ U (r i)) (hs : ∀ i, (W i : Set X) ⊆ U (s i))

/-- The original transition from the first assigned frame to the second assigned frame,
restricted to each actual refined domain. -/
@[expose] def cechRefinementGauge : CechContinuousCochain (fun i => (W i : Set X)) G 0 :=
  fun a => (g ![r (a 0), s (a 0)]).comp
    ⟨fun x => ⟨x.val, by
      intro j
      fin_cases j
      · exact hr (a 0) (x.property 0)
      · exact hs (a 0) (x.property 0)⟩, by fun_prop⟩

/-- Two restrictions of the same original cocycle along different refinement index maps
are related by the actual transition between their assigned original frames. -/
theorem cechCoveredPullback_eq_gaugeTransform [IsTopologicalGroup G]
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g) :
    cechCoveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
        (ContinuousMap.id X) s hs 1 g =
      cechGaugeTransform (fun i => (W i : Set X)) (cechRefinementGauge U g W r s hr hs)
        (cechCoveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
          (ContinuousMap.id X) r hr 1 g) := by
  funext a
  apply ContinuousMap.ext
  intro x
  rw [cechGaugeTransform_apply]
  have hleft := cechTransitionAt_mul U g hg (r (a 0)) (s (a 0)) (s (a 1)) x.val
    (hr _ (x.property 0)) (hs _ (x.property 0)) (hs _ (x.property 1))
  have hright := cechTransitionAt_mul U g hg (r (a 0)) (r (a 1)) (s (a 1)) x.val
    (hr _ (x.property 0)) (hr _ (x.property 1)) (hs _ (x.property 1))
  have hsval := cechTransitionAt_eq_cochain U g (s ∘ a)
    (cechCoveredOverlapMap (fun i => (W i : Set X)) (fun i => (U i : Set X))
      (ContinuousMap.id X) s hs a x)
  have hrval := cechTransitionAt_eq_cochain U g (r ∘ a)
    (cechCoveredOverlapMap (fun i => (W i : Set X)) (fun i => (U i : Set X))
      (ContinuousMap.id X) r hr a x)
  change g (s ∘ a) _ = _ * g (r ∘ a) _ * _
  rw [← hsval, ← hrval]
  exact (eq_mul_inv_iff_mul_eq).mpr (hleft.trans hright.symm)

end Smoothability
