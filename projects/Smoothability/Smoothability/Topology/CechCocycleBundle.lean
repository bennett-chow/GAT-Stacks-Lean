/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCech
public import Smoothability.Topology.GroupCocycleBundle
import Mathlib.Tactic.FinCases

/-! # The actual principal bundle of a continuous Čech cocycle -/

public section
noncomputable section
open Bundle TopologicalSpace

namespace Smoothability
variable {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)

/-- Read a Čech transition at the original point of a double intersection. -/
@[expose] def cechTransitionAt (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) : G :=
  g ![i, j] ⟨x, by intro k; fin_cases k <;> assumption⟩

omit [Group G] in
private theorem value_congr {a b : Fin 2 → ι} (h : a = b)
    (x : cechOverlap (fun i => (U i : Set X)) a)
    (y : cechOverlap (fun i => (U i : Set X)) b) (hxy : x.1 = y.1) : g a x = g b y := by
  cases h
  exact congrArg (g a) (Subtype.ext hxy)

omit [Group G] in
private theorem pullback_pair (a : Fin 3 → ι)
    (x : cechOverlap (fun i => (U i : Set X)) a) (θ : Fin 2 → Fin 3) :
    cechContinuousPullback (fun i => (U i : Set X)) θ g a x =
      cechTransitionAt U g (a (θ 0)) (a (θ 1)) x.1 (x.2 (θ 0)) (x.2 (θ 1)) := by
  have h : a ∘ θ = ![a (θ 0), a (θ 1)] := by
    funext i
    fin_cases i <;> rfl
  change g (a ∘ θ) _ = g ![a (θ 0), a (θ 1)] _
  exact value_congr U g h _ _ rfl

variable (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

include hg in
/-- The original Čech equation is exactly the bundle transition composition law. -/
theorem cechTransitionAt_mul (i j k : ι) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    cechTransitionAt U g j k x hj hk * cechTransitionAt U g i j x hi hj =
      cechTransitionAt U g i k x hi hk := by
  let a : Fin 3 → ι := ![i, j, k]
  let y : cechOverlap (fun i => (U i : Set X)) a :=
    ⟨x, by intro t; fin_cases t <;> assumption⟩
  have h := hg a y
  change cechContinuousPullback _ _ g a y * cechContinuousPullback _ _ g a y =
    cechContinuousPullback _ _ g a y at h
  rw [pullback_pair, pullback_pair, pullback_pair] at h
  exact h

include hg in
/-- Repeated indices in the original cocycle equation force the identity transition. -/
theorem cechTransitionAt_self (i : ι) (x : X) (hx : x ∈ U i) :
    cechTransitionAt U g i i x hx hx = 1 := by
  have h := cechTransitionAt_mul U g hg i i i x hx hx hx
  exact mul_eq_left.mp h

/-- Extend transitions by the identity only outside their original double intersections. -/
@[expose] def cechExtendedTransition (i j : ι) (x : X) : G := by
  classical
  exact if h : x ∈ (U i : Set X) ∩ U j then cechTransitionAt U g i j x h.1 h.2 else 1

/-- On the original overlap, extension retains exactly the given Čech coefficient. -/
theorem cechExtendedTransition_eq (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    cechExtendedTransition U g i j x = cechTransitionAt U g i j x hi hj := by
  simp only [cechExtendedTransition, dite_eq_left (show x ∈ (U i : Set X) ∩ U j from ⟨hi, hj⟩)]

/-- The extended transition is continuous on its actual domain of use. -/
theorem cechExtendedTransition_continuousOn (i j : ι) :
    ContinuousOn (cechExtendedTransition U g i j) ((U i : Set X) ∩ U j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let t : C(((U i : Set X) ∩ U j : Set X), cechOverlap (fun k => (U k : Set X)) ![i, j]) :=
    ⟨fun x => ⟨x.1, by
      intro k
      fin_cases k
      · exact x.2.1
      · exact x.2.2⟩,
      by fun_prop⟩
  apply ((g ![i, j]).continuous.comp t.continuous).congr
  intro x
  exact (cechExtendedTransition_eq U g i j x.1 x.2.1 x.2.2).symm

include hg in
/-- The extended transitions are normalized on each original chart. -/
theorem cechExtendedTransition_self (i : ι) (x : X) (hx : x ∈ U i) :
    cechExtendedTransition U g i i x = 1 := by
  rw [cechExtendedTransition_eq U g i i x hx hx, cechTransitionAt_self U g hg]

include hg in
/-- The extended transitions satisfy the actual triple-overlap law. -/
theorem cechExtendedTransition_mul (i j k : ι) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    cechExtendedTransition U g j k x * cechExtendedTransition U g i j x =
      cechExtendedTransition U g i k x := by
  rw [cechExtendedTransition_eq U g j k x hj hk,
    cechExtendedTransition_eq U g i j x hi hj, cechExtendedTransition_eq U g i k x hi hk]
  exact cechTransitionAt_mul U g hg i j k x hi hj hk

variable (hU : ⋃ i, (U i : Set X) = Set.univ)

omit [Group G] [TopologicalSpace G] in
/-- The cover selects a chart containing each original point, independently of its cocycle. -/
@[expose] def cechCoverIndex (x : X) : ι :=
  (Set.mem_iUnion.mp (hU.symm ▸ (Set.mem_univ x))).choose

omit [Group G] [TopologicalSpace G] in
/-- The selected cover chart contains the original point. -/
theorem cechCoverIndex_mem (x : X) : x ∈ U (cechCoverIndex U hU x) :=
  (Set.mem_iUnion.mp (hU.symm ▸ (Set.mem_univ x))).choose_spec

variable [IsTopologicalGroup G]

/-- The standard locally trivial bundle glued with the specified continuous Čech cocycle. -/
@[expose] def cechCocycleBundleCore : FiberBundleCore ι X G :=
  groupCocycleFiberBundleCore (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg)

/-- The bundle uses the original open chart domains. -/
theorem cechCocycleBundleCore_baseSet (i : ι) :
    (cechCocycleBundleCore U g hg hU).baseSet i = U i := rfl

/-- The bundle transition is multiplication by the original continuous Čech transition. -/
theorem cechCocycleBundleCore_coordChange (i j : ι) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (v : G) :
    (cechCocycleBundleCore U g hg hU).coordChange i j x v =
      cechTransitionAt U g i j x hi hj * v := by
  change cechExtendedTransition U g i j x * v = _
  rw [cechExtendedTransition_eq U g i j x hi hj]

end Smoothability
