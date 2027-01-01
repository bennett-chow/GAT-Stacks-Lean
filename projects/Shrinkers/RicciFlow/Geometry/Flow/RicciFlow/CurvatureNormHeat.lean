/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity

/-!
# The actual curvature-square heat inequality

This specialization exposes the zeroth-order inequality needed by local
curvature estimates. The derivative is within the physical time carrier.
Its coefficient depends only on dimension, not on a global curvature bound.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Full curvature-square evolution, including the negative gradient-square
term, derived from the actual Ricci flow equation. -/
theorem curvatureNormSq_heat_inequality
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s => normSq0S (S.base.metric s) x 4 (S.base.rm04 s x))
        d D.carrier t ∧
      d ≤ laplacian (S.family.connection t) (S.base.metric t)
          (fun y => normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) x -
        2 * nablaKRm04NormSqIntrinsic S 1 t x +
        rmTowerCost (Module.finrank ℝ E) 0 *
          Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) *
          normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) := by
  obtain ⟨d, hd, hle⟩ := towerHeatBoundOn_of_solution S hS 0 ⟨t, ht⟩ x
  let u := nablaKRm04NormSqIntrinsic S 0 t x
  have hu : 0 ≤ u := nablaKRm04NormSqIntrinsic_nonneg S 0 t x
  have hr : towerReactionSum (nablaKRm04NormSqIntrinsic S)
      (rmTowerCost (Module.finrank ℝ E) 0) 0 t x =
      rmTowerCost (Module.finrank ℝ E) 0 * Real.sqrt u * u := by
    simp only [towerReactionSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero]
    change _ * Real.sqrt u * Real.sqrt u * Real.sqrt u = _
    calc
      _ = rmTowerCost (Module.finrank ℝ E) 0 * Real.sqrt u * (Real.sqrt u) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu]
  rw [hr] at hle
  refine ⟨d, ?_, ?_⟩
  · simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using hd
  · change d ≤ laplacian (S.family.connection t) (S.base.metric t)
        (fun y => normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) x +
        (-2 * nablaKRm04NormSqIntrinsic S 1 t x +
          rmTowerCost (Module.finrank ℝ E) 0 *
            Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) *
            normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) at hle
    linarith

/-- On any controlled point the cubic reaction is at most a linear reaction.
The assumed norm bound is explicitly local to that point and time. -/
theorem curvatureNormSq_heat_le_of_norm_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t Q : ℝ} (ht : t ∈ D.regular) (x : M)
    (hQ : Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ Q) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s => normSq0S (S.base.metric s) x 4 (S.base.rm04 s x))
        d D.carrier t ∧
      d ≤ laplacian (S.family.connection t) (S.base.metric t)
          (fun y => normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) x -
        2 * nablaKRm04NormSqIntrinsic S 1 t x +
        (rmTowerCost (Module.finrank ℝ E) 0 * Q) *
          normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) := by
  obtain ⟨d, hd, hb⟩ := curvatureNormSq_heat_inequality S hS ht x
  refine ⟨d, hd, hb.trans ?_⟩
  gcongr
  · exact normSq0S_nonneg _ _ _ _
  · exact rmTowerCost_nonneg _ _

end DifferentialGeometry.PDE.RicciFlow
