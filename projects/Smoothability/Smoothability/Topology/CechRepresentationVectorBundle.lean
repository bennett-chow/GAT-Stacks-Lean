/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.VectorBundle.Basic

/-! # Vector bundles of continuous representations of original Čech cocycles

An actual continuous group cocycle on an open cover, together with a continuous
representation on a normed vector space, gives a vector-bundle core on that same
cover. Its original overlap transitions and chosen-chart coordinates are public.
No finite-dimensionality, compactness, smoothness or nonempty-base premise is used.
-/

public section
noncomputable section

open Bundle TopologicalSpace

namespace Smoothability

variable {𝕜 X ι G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F →L[𝕜] F))

/-- The vector-bundle core obtained by applying the representation to the
original Čech transitions, retaining the original open cover and its index. -/
@[expose] def cechRepresentationVectorBundleCore : VectorBundleCore 𝕜 X F ι where
  baseSet i := U i
  isOpen_baseSet i := (U i).isOpen
  indexAt := cechCoverIndex U hU
  mem_baseSet_at := cechCoverIndex_mem U hU
  coordChange i j x := ρ (cechExtendedTransition U g i j x)
  coordChange_self := by
    intro i x hx v
    rw [cechExtendedTransition_self U g hg i x hx, map_one, one_apply_eq_self]
  continuousOn_coordChange i j :=
    ρ.continuous.comp_continuousOn (cechExtendedTransition_continuousOn U g i j)
  coordChange_comp := by
    intro i j k x hx v
    rw [← mul_apply_eq_comp, ← map_mul,
      cechExtendedTransition_mul U g hg i j k x hx.1.1 hx.1.2 hx.2]

local notation "Z" => cechRepresentationVectorBundleCore U g hg hU ρ

/-- The core uses exactly the supplied open chart domains. -/
theorem cechRepresentationVectorBundleCore_baseSet (i : ι) :
    (Z).baseSet i = U i := rfl

/-- The chosen chart is the original cover's index, independent of the representation. -/
theorem cechRepresentationVectorBundleCore_indexAt (x : X) :
    (Z).indexAt x = cechCoverIndex U hU x := rfl

/-- On every point the stored operator is the represented extended transition. -/
theorem cechRepresentationVectorBundleCore_coordChange (i j : ι) (x : X) :
    (Z).coordChange i j x = ρ (cechExtendedTransition U g i j x) := rfl

/-- On the original overlap, the operator is the representation of the given
Čech coefficient; extension outside the overlap has no effect on this formula. -/
theorem cechRepresentationVectorBundleCore_coordChange_of_mem
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    (Z).coordChange i j x = ρ (cechTransitionAt U g i j x hi hj) := by
  change ρ (cechExtendedTransition U g i j x) = _
  rw [cechExtendedTransition_eq U g i j x hi hj]

/-- Every original fibre vector obeys the represented transition equation. -/
theorem cechRepresentationVectorBundleCore_coordChange_apply
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (v : F) :
    (Z).coordChange i j x v = ρ (cechTransitionAt U g i j x hi hj) v := by
  rw [cechRepresentationVectorBundleCore_coordChange_of_mem U g hg hU ρ i j x hi hj]

/-- The genuine local trivialization applies the original transition from the
chosen fibre chart to the specified chart, with the same original base point. -/
theorem cechRepresentationVectorBundleCore_localTriv
    (i : ι) (p : (Z).TotalSpace) :
    (Z).localTriv i p =
      (p.proj, ρ (cechExtendedTransition U g (cechCoverIndex U hU p.proj) i p.proj) p.2) :=
  rfl

/-- On a chart's actual domain, its coordinates use precisely the original
overlap coefficient between that chart and the chosen fibre chart. -/
theorem cechRepresentationVectorBundleCore_localTriv_of_mem
    (i : ι) (p : (Z).TotalSpace) (hi : p.proj ∈ U i) :
    (Z).localTriv i p =
      (p.proj, ρ (cechTransitionAt U g (cechCoverIndex U hU p.proj) i p.proj
        (cechCoverIndex_mem U hU p.proj) hi) p.2) := by
  rw [cechRepresentationVectorBundleCore_localTriv U g hg hU ρ i p,
    cechExtendedTransition_eq U g (cechCoverIndex U hU p.proj) i p.proj
      (cechCoverIndex_mem U hU p.proj) hi]

end Smoothability
