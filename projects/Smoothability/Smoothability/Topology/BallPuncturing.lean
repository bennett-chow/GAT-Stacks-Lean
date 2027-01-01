/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ChartBallRetraction
public import Smoothability.Topology.PuncturingHomology

/-! # Inclusion maps for deletion of an open coordinate ball -/

public section

noncomputable section

open Set Metric ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

/-- Deleting an open coordinate ball preserves the actual fundamental-group inclusion map. -/
theorem fundamentalGroup_map_compl_chartBall_bijective
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X]
    (φ : OpenPartialHomeomorph X E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : E) r ⊆ φ.target)
    (x : ↥((φ.symm '' ball (0 : E) r)ᶜ)) :
    Function.Bijective (FundamentalGroup.map
      (ContinuousMap.subtypeVal (φ.symm '' ball (0 : E) r)ᶜ) x) := by
  let e := chartBallComplementHomotopyEquiv φ hr hball
  have he : ContinuousMap.subtypeVal (φ.symm '' ball (0 : E) r)ᶜ =
      (ContinuousMap.subtypeVal ({φ.symm 0}ᶜ : Set X)).comp e.toFun := rfl
  rw [he, FundamentalGroup.map_comp]
  exact (fundamentalGroup_map_compl_singleton_bijective hE (φ.symm 0) (e x)).comp
    (e.fundamentalGroup_map_bijective x)

/-- The complement of an open coordinate ball is simply connected in a simply connected
manifold of real dimension at least three. -/
theorem isSimplyConnected_compl_chartBall (hE : 2 < Module.rank ℝ E)
    [SimplyConnectedSpace X] (φ : OpenPartialHomeomorph X E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : E) r ⊆ φ.target) :
    IsSimplyConnected (φ.symm '' ball (0 : E) r)ᶜ := by
  let : SimplyConnectedSpace ({φ.symm 0}ᶜ : Set X) :=
    isSimplyConnected_compl_finite hE (finite_singleton _)
  exact (chartBallComplementHomotopyEquiv φ hr hball).simplyConnectedSpace

end Smoothability

namespace Smoothability

universe u
variable {E X : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

/-- The actual low-degree integral homology map is unchanged by deleting an open
coordinate ball. Compactness and simple connectivity are not required. -/
theorem integralHomologyMap_compl_chartBall_bijective (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2)
    (φ : OpenPartialHomeomorph X E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : E) r ⊆ φ.target) :
    Function.Bijective (integralSingularHomologyMap k
      (singularSubspaceInclusion (φ.symm '' ball (0 : E) r)ᶜ)) := by
  let e := chartBallComplementHomotopyEquiv φ hr hball
  have he : singularSubspaceInclusion (φ.symm '' ball (0 : E) r)ᶜ =
      (singularSubspaceInclusion ({φ.symm 0}ᶜ : Set X)).comp e.toFun := rfl
  rw [he, integralSingularHomologyMap_comp]
  exact (integralHomologyMap_compl_singleton_bijective n k hd hk (φ.symm 0)).comp
    (integralSingularHomologyHomotopyEquiv k e).bijective

end Smoothability

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [SimplyConnectedSpace M]

/-- The actual H² restriction is bijective after deleting an open coordinate ball
from a simply connected topological four-manifold. -/
theorem integralH2Map_compl_chartBall_bijective
    (φ : OpenPartialHomeomorph M Model4) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : Model4) r ⊆ φ.target) :
    Function.Bijective (integralSingularCohomologyMap 2
      (singularSubspaceInclusion (φ.symm '' ball (0 : Model4) r)ᶜ)) := by
  have hdim : 2 < Module.rank ℝ Model4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Model4]
  let : SimplyConnectedSpace ↥((φ.symm '' ball (0 : Model4) r)ᶜ) :=
    isSimplyConnected_compl_chartBall hdim φ hr hball
  exact integralH2Map_bijective_of_homologyMap _
    (integralHomologyMap_compl_chartBall_bijective 2 2 (by simp) (by omega) φ hr hball)

/-- Restriction to the ball complement, as an actual integral H² equivalence. -/
@[expose] def integralH2ComplementChartBallEquiv
    (φ : OpenPartialHomeomorph M Model4) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : Model4) r ⊆ φ.target) :
    IntegralH2 M ≃ₗ[ℤ] IntegralH2 ↥((φ.symm '' ball (0 : Model4) r)ᶜ) :=
  LinearEquiv.ofBijective _ (integralH2Map_compl_chartBall_bijective φ hr hball)

@[simp]
theorem integralH2ComplementChartBallEquiv_apply
    (φ : OpenPartialHomeomorph M Model4) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : Model4) r ⊆ φ.target) (a : IntegralH2 M) :
    integralH2ComplementChartBallEquiv φ hr hball a =
      integralSingularCohomologyMap 2
        (singularSubspaceInclusion (φ.symm '' ball (0 : Model4) r)ᶜ) a := rfl

end Smoothability
