/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundle
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.Extension.Ball
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Disk sections and extensions of homotopic boundary transitions

The first theorem concerns the actual total space of the supplied continuous group
cocycle. A lift of a disk map is a section of its pullback principal bundle. It does
not assert that lifting a vector-bundle contraction produces a linear isomorphism.

The second theorem extends the difference of homotopic boundary transitions across
a disk. Together with actual principal sections on closed hemispheres, it is the
ingredient for a direct comparison of two bundles without general bundle homotopy
invariance or a construction/classification of all clutching bundles.
-/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti Metric unitInterval

namespace Smoothability

local notation "Disk₂" => closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "Circle₂" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Every map from the actual closed two-disk lifts into the principal bundle of
the specified group cocycle. Equivalently, its pullback admits a continuous section. -/
theorem cechCocycleBundle_exists_diskLift
    {X ι G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : ι → Opens X)
    (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (f : C(Disk₂, X)) :
    ∃ s : C(Disk₂, (cechCocycleBundleCore U g hg hU).TotalSpace),
      ∀ x, (s x).proj = f x := by
  let Z := cechCocycleBundleCore U g hg hU
  let : ContractibleSpace Disk₂ := Metric.contractibleSpace_closedBall zero_le_one
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic Disk₂
  let e₀ : Z.TotalSpace := ⟨f x₀, (1 : G)⟩
  have hp : HasHomotopyLiftingProperty Z.proj Disk₂ :=
    (TauCeti.TopCat.mem_serreFibrations_iff.mp
      (TauCeti.TopCat.mem_serreFibrations_proj G Z.Fiber)) 2
  obtain ⟨L, hL, _⟩ := hp (ContinuousMap.const Disk₂ e₀)
    (f.comp H.symm.toContinuousMap) (by
      intro x
      change f (H.symm (0, x)) = f x₀
      exact congrArg f (H.symm.apply_zero x))
  refine ⟨⟨fun x => L (1, x), by fun_prop⟩, ?_⟩
  intro x
  change Z.proj (L (1, x)) = f x
  calc
    Z.proj (L (1, x)) = f (H.symm (1, x)) := congrFun hL (1, x)
    _ = f x := congrArg f (H.symm.apply_one x)

/-- Homotopic equatorial transition functions differ by a function that extends
over the actual closed disk. The displayed order matches a left change of coordinates. -/
theorem exists_diskExtension_mul_inv_of_homotopic
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f g : C(Circle₂, G)) (h : f.Homotopic g) :
    ∃ u : C(Disk₂, G), ∀ z : Circle₂,
      u ⟨z, sphere_subset_closedBall z.2⟩ = g z * (f z)⁻¹ := by
  let H := h.some.symm
  let K : ContinuousMap.Homotopy (g * f⁻¹) (ContinuousMap.const Circle₂ 1) :=
    { toFun := fun p => H p * (f p.2)⁻¹
      continuous_toFun := by fun_prop
      map_zero_left := by intro z; simp [H]
      map_one_left := by intro z; simp [H] }
  have hn : (g * f⁻¹).Nullhomotopic := ⟨1, ⟨K⟩⟩
  simpa using (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall (g * f⁻¹)).mp hn

end Smoothability
