/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.PhysicalCoefficientField
import Mathlib.Algebra.Module.Equiv.Basic

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Native algebraic equivalence induced by the actual vector coefficient. -/
def vecCoefficientEquiv (h g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
  ((metricFlatMap g x).trans (metricFlatMap h x).symm).trans
    (LinearEquiv.smulOfNeZero ℝ _ (density h g x) (ne_of_gt (density_positive h g x)))
/-- This is an identification with the physical coefficient, not arbitrary isometry data. -/
theorem vecCoefficientEquiv_apply (h g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : vecCoefficientEquiv h g x v = vecCoefficient h g x v := by
  rfl
/-- The actual coefficient is linear and vanishes precisely at zero. -/
theorem vecCoefficient_eq_zero_iff (h g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : vecCoefficient h g x v = 0 ↔ v = 0 := by
  change vecCoefficientEquiv h g x v = 0 ↔ v = 0
  exact (vecCoefficientEquiv h g x).map_eq_zero_iff
/-- Opposite metric comparison is the actual inverse; no abstract inverse is assumed. -/
theorem vecCoefficient_inverse (h g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : vecCoefficient g h x (vecCoefficient h g x v) = v := by
  change density g h x • ((metricFlatMap g x).symm
    (metricFlatMap h x (density h g x • ((metricFlatMap h x).symm (metricFlatMap g x v))))) = v
  rw [map_smul, (metricFlatMap h x).apply_symm_apply, map_smul,
    (metricFlatMap g x).symm_apply_apply, smul_smul, density_reciprocal g h x, one_smul]
/-- The fixed-reference covector action has a native algebraic dual equivalence too. -/
def covAlgebraicEquiv (h g : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] ℝ) :=
  ((metricFlatMap g x).symm.trans (metricFlatMap h x)).trans
    (LinearEquiv.smulOfNeZero ℝ _ (density h g x) (ne_of_gt (density_positive h g x)))
/-- The CLM field and algebraic native musical composition have identical values. -/
theorem covCoefficient_algebraic (h g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    (covCoefficient h g x α).toLinearMap = covAlgebraicEquiv h g x α.toLinearMap := by
  rfl
/-- Actual inverse on the cotangent field, with both physical density factors. -/
theorem covCoefficient_inverse (h g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : covCoefficient g h x (covCoefficient h g x α) = α := by
  ext v
  change (density g h x • (metricFlatMap g x
    ((metricFlatMap h x).symm (density h g x •
      (metricFlatMap h x ((metricFlatMap g x).symm α.toLinearMap)))))) v = α v
  rw [map_smul, (metricFlatMap h x).symm_apply_apply, map_smul,
    (metricFlatMap g x).apply_symm_apply, smul_smul, density_reciprocal g h x, one_smul]
  rfl
/-- Support is exactly preserved, rather than replaced by a chosen compact enclosure. -/
theorem covAction_support (h g : SmoothRiemannianMetric I M) (u : CovectorField I M) :
    covectorSupport (covAction h g u) = covectorSupport u := by
  unfold covectorSupport
  congr 1
  ext x
  change covCoefficient h g x (u x) ≠ 0 ↔ u x ≠ 0
  have hz : covCoefficient h g x 0 = 0 := by
    simp [covCoefficient, metricSharp]
  constructor
  · intro hn he
    exact hn (he ▸ hz)
  · intro hn he
    have hi := covCoefficient_inverse h g x (u x)
    rw [he] at hi
    have hz' : covCoefficient g h x 0 = 0 := by simp [covCoefficient, metricSharp]
    exact hn (hi.symm.trans hz')

end Pro.MovingMass
