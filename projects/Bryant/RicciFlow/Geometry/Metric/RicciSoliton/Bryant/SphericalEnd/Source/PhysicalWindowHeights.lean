/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeatCenterEscape

/-! # Lipschitz constants for blowdowns of the unnormalized physical potential -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped ENNReal NNReal Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The original Hamilton energy bounds the Lipschitz constant on every
rescaled strict-past slice by its square root, uniformly in pole and scale. -/
theorem lipschitzWith_rescaled_steady_potential (S : SmoothCylindricalModel g f)
    (hd : ∀ t x y, edist (negativeCoordinates F e hI t x) (negativeCoordinates F e hI t y) =
      riemannianEDistOf g x y)
    {E : ℝ} (hE : 0 < E) (henergy : ∀ x, hamiltonEnergy g f x = E)
    (hb : (b : ℝ) ≤ 0) (s : (F.rescaledPointedPair b p l).times) :
    LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0)
      (fun y => (l : ℝ) * f (steadyPoint e b p l s y)) := by
  let _ := S.connected
  let a := F.pointedPhysicalTime b p l s
  let a' : Iio (0 : ℝ) :=
    ⟨a, (show (a : ℝ) < b from F.pointedPhysicalTime_lt_pole b p l s).trans_le hb⟩
  have hgrad (x : M) : normGradSqFun g f x ≤ (Real.sqrt E)^2 := by
    rw [Real.sq_sqrt hE.le, ← henergy x]
    exact le_add_of_nonneg_left (S.scalar_nonneg x)
  have hL := steady_potential_dist_le_in_coordinates (Real.sqrt_pos.mpr hE) hgrad hd a'
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := steadyPoint e b p l s
  let j := F.pointedPhysicalPoint b p l s
  have hxy : |f (u x) - f (u y)| ≤ Real.sqrt E * dist (j x) (j y) := by
    have hh : |f (u x) - f (u y)| ≤ Real.sqrt E *
        dist (e a ((e a).symm (j x))) (e a ((e a).symm (j y))) := hL (u x) (u y)
    simpa only [Homeomorph.apply_symm_apply] using hh
  have hdist : dist x y = (l : ℝ) * dist (j x) (j y) := by
    simpa only [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal]
      using congrArg ENNReal.toReal (F.edist_pointedPhysicalPoint b p l s x y)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg l.coe_nonneg, hdist]
  change _ ≤ Real.sqrt E * (_ * _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hxy l.coe_nonneg

end BryantBlueprint.SphericalEnd
