/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTubeTests

/-! # Original curvature radius from physical tube curvature tests -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S V} (B : PhysicalSourceSlabs R)

theorem originalDist_triangle (j : ℕ) (t : ℝ) (x y z : S.Space) :
    B.originalDist j t x z ≤ B.originalDist j t x y + B.originalDist j t y z := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let : PseudoMetricSpace S.Space := (R.physicalMetricFamily (B.index j) t).toPseudoMetricSpace
  exact dist_triangle x y z

theorem originalDist_comm (j : ℕ) (t : ℝ) (x y : S.Space) :
    B.originalDist j t x y = B.originalDist j t y x := by
  rw [originalDist,originalDist,riemannianEDistOf_comm]

theorem originalDist_lt_of_edist_lt (j : ℕ) (t : ℝ) {x y : S.Space} {r : ℝ} (hr : 0 < r)
    (h : riemannianEDistOf (R.physicalMetricFamily (B.index j) t) x y < ENNReal.ofReal r) :
    B.originalDist j t x y < r := by
  exact ((ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.ofReal_ne_top).mpr h).trans_eq
    (ENNReal.toReal_ofReal hr.le)

variable {P : Type v} [MetricSpace P] {o : P} {u₀ η : ℝ} {z : ℕ → P → S.Space}
  {U : ℕ → Set S.Space} {B}

/-- A uniform positive physical radius applies to every bounded original ball,
including points outside the images of the sampled model labels. -/
theorem OriginalTubeTests.exists_original_radius (T : B.OriginalTubeTests o u₀ η z U)
    (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A : ℝ, ∀ᶠ j in atTop, ∀ t : ℝ, |t-u₀| ≤ η/2 →
      ∀ x : S.Space, B.originalDist j t (z j o) x ≤ A →
      ENNReal.ofReal ρ ≤ curvatureRadius (B.originalSolution j) x t := by
  obtain ⟨C,_,hcurv⟩ := T.curvature
  let ρ := min ((|C|+1)⁻¹) (Real.sqrt (η/2))
  have hρ : 0 < ρ := lt_min (inv_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (half_pos hη))
  have hbound : |C|+1 ≤ ρ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hρ (min_le_left ((|C|+1)⁻¹) (Real.sqrt (η/2)))
  have hR : C ≤ ρ⁻¹^2 := by nlinarith [le_abs_self C,abs_nonneg C,sq_nonneg (ρ⁻¹-1)]
  have hspan : ρ^2 ≤ η/2 := ((sq_le_sq₀ hρ.le (Real.sqrt_nonneg _)).mpr
    (min_le_right _ _)).trans_eq (Real.sq_sqrt (half_pos hη).le)
  refine ⟨ρ,hρ,fun A => ?_⟩
  filter_upwards [hcurv (A+ρ)] with j hj
  intro t ht x hx
  have had : IsCurvatureRadius (B.originalSolution j) x t ρ := by
    refine ⟨hρ,?_⟩
    intro w _ hw y hy
    have hwt : |w-u₀| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
        (abs_le.mp hw).1,(abs_le.mp hw).2]
    have hdist := (B.originalDist_triangle j t (z j o) x y).trans
      (add_le_add hx (B.originalDist_lt_of_edist_lt j t hρ hy).le)
    have h := (hj t (ht.trans (by linarith)) y hdist w hwt).1.trans hR
    exact (curvDerivNorm_zero_eq_sqrt_normSq _ _).symm.le.trans h
  exact had.le_radius

end BryantBlueprint.PhysicalSourceSlabs
