/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FiniteBallRetraction
public import Smoothability.Topology.BallPuncturing

/-! # Actual inclusion maps after deleting finitely many disjoint coordinate balls -/

public section

noncomputable section

open Set Metric ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

/-- The original fundamental-group inclusion is bijective after finitely many disjoint
coordinate-ball deletions in real dimension at least three. -/
theorem fundamentalGroup_map_compl_finiteChartBall_bijective
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X]
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet)
    (x : ↥((⋃ i ∈ s, (B i).interior)ᶜ)) :
    Function.Bijective (FundamentalGroup.map
      (ContinuousMap.subtypeVal (⋃ i ∈ s, (B i).interior)ᶜ) x) := by
  obtain ⟨e, he⟩ := exists_finiteChartBall_complement_homotopyEquiv B s hdisj
  have hP : (⋃ i ∈ s, {(B i).center}).Finite :=
    s.finite_toSet.biUnion fun i _ => finite_singleton _
  have hf : ContinuousMap.subtypeVal (⋃ i ∈ s, (B i).interior)ᶜ =
      (ContinuousMap.subtypeVal (⋃ i ∈ s, {(B i).center})ᶜ).comp e.toFun := by
    ext y
    exact (he y).symm
  rw [hf, FundamentalGroup.map_comp]
  exact (fundamentalGroup_map_compl_finite_bijective hE hP (e x)).comp
    (e.fundamentalGroup_map_bijective x)

/-- The inclusion-induced fundamental-group isomorphism for finite ball deletion. -/
@[expose] def fundamentalGroupComplementFiniteChartBallEquiv
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X]
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet)
    (x : ↥((⋃ i ∈ s, (B i).interior)ᶜ)) :
    FundamentalGroup ↥((⋃ i ∈ s, (B i).interior)ᶜ) x ≃* FundamentalGroup X x :=
  MulEquiv.ofBijective _ (fundamentalGroup_map_compl_finiteChartBall_bijective hE B s hdisj x)

@[simp]
theorem fundamentalGroupComplementFiniteChartBallEquiv_apply
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X]
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet)
    (x : ↥((⋃ i ∈ s, (B i).interior)ᶜ))
    (g : FundamentalGroup ↥((⋃ i ∈ s, (B i).interior)ᶜ) x) :
    fundamentalGroupComplementFiniteChartBallEquiv hE B s hdisj x g =
      FundamentalGroup.map (ContinuousMap.subtypeVal (⋃ i ∈ s, (B i).interior)ᶜ) x g := rfl

/-- In dimension at least two, deleting finitely many disjoint coordinate balls leaves
a connected manifold path connected. -/
theorem isPathConnected_compl_finiteChartBall
    (hE : 1 < Module.rank ℝ E) [ConnectedSpace X]
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    IsPathConnected (⋃ i ∈ s, (B i).interior)ᶜ := by
  obtain ⟨e, _⟩ := exists_finiteChartBall_complement_homotopyEquiv B s hdisj
  have hP : (⋃ i ∈ s, {(B i).center}).Finite :=
    s.finite_toSet.biUnion fun i _ => finite_singleton _
  let : PathConnectedSpace ↥((⋃ i ∈ s, {(B i).center})ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_of_finite hE hP)
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace

/-- Finite disjoint coordinate-ball deletion preserves simple connectivity in real
dimension at least three. -/
theorem isSimplyConnected_compl_finiteChartBall
    (hE : 2 < Module.rank ℝ E) [SimplyConnectedSpace X]
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    IsSimplyConnected (⋃ i ∈ s, (B i).interior)ᶜ := by
  obtain ⟨e, _⟩ := exists_finiteChartBall_complement_homotopyEquiv B s hdisj
  have hP : (⋃ i ∈ s, {(B i).center}).Finite :=
    s.finite_toSet.biUnion fun i _ => finite_singleton _
  let : SimplyConnectedSpace ↥((⋃ i ∈ s, {(B i).center})ᶜ) :=
    isSimplyConnected_compl_finite hE hP
  exact e.simplyConnectedSpace

end Smoothability

namespace Smoothability

universe u
variable {E X : Type u} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

/-- Low-degree integral singular homology is preserved by the actual inclusion of a
finite disjoint coordinate-ball complement. -/
theorem integralHomologyMap_compl_finiteChartBall_bijective (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2)
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    Function.Bijective (integralSingularHomologyMap k
      (singularSubspaceInclusion (⋃ i ∈ s, (B i).interior)ᶜ)) := by
  obtain ⟨e, he⟩ := exists_finiteChartBall_complement_homotopyEquiv B s hdisj
  have hP : (⋃ i ∈ s, {(B i).center}).Finite :=
    s.finite_toSet.biUnion fun i _ => finite_singleton _
  have hf : singularSubspaceInclusion (⋃ i ∈ s, (B i).interior)ᶜ =
      (singularSubspaceInclusion (⋃ i ∈ s, {(B i).center})ᶜ).comp e.toFun := by
    ext y
    exact (he y).symm
  rw [hf, integralSingularHomologyMap_comp]
  exact (integralHomologyMap_compl_finite_bijective n k hd hk hP).comp
    (integralSingularHomologyHomotopyEquiv k e).bijective

end Smoothability

namespace Smoothability

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [SimplyConnectedSpace M]

/-- The actual H² pullback after finitely many disjoint coordinate-ball deletions
from a simply connected topological four-manifold is an integral isomorphism. -/
theorem integralH2Map_compl_finiteChartBall_bijective
    (B : ι → CoordinateBall M Model4) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    Function.Bijective (integralSingularCohomologyMap 2
      (singularSubspaceInclusion (⋃ i ∈ s, (B i).interior)ᶜ)) := by
  have hdim : 2 < Module.rank ℝ Model4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Model4]
  let : SimplyConnectedSpace ↥((⋃ i ∈ s, (B i).interior)ᶜ) :=
    isSimplyConnected_compl_finiteChartBall hdim B s hdisj
  exact integralH2Map_bijective_of_homologyMap _
    (integralHomologyMap_compl_finiteChartBall_bijective 2 2 (by simp) (by omega) B s hdisj)

/-- The inclusion pullback as an integral H² equivalence. -/
@[expose] def integralH2ComplementFiniteChartBallEquiv
    (B : ι → CoordinateBall M Model4) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    IntegralH2 M ≃ₗ[ℤ] IntegralH2 ↥((⋃ i ∈ s, (B i).interior)ᶜ) :=
  LinearEquiv.ofBijective _ (integralH2Map_compl_finiteChartBall_bijective B s hdisj)

@[simp]
theorem integralH2ComplementFiniteChartBallEquiv_apply
    (B : ι → CoordinateBall M Model4) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet)
    (a : IntegralH2 M) :
    integralH2ComplementFiniteChartBallEquiv B s hdisj a =
      integralSingularCohomologyMap 2
        (singularSubspaceInclusion (⋃ i ∈ s, (B i).interior)ᶜ) a := rfl

end Smoothability
