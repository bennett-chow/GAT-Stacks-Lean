/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.OriginalStatement
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-! SOURCE only: complete statements and unelaborated proof candidates. -/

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
/-- Actual density of the target physical volume relative to the fixed metric. -/
abbrev density (h g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  riemannianVolumeDensity h g x
/-- Covectors remain in the original cotangent fiber. -/
def covCoefficient (h g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x →L[ℝ] ℝ :=
  density h g x • h.inner x (metricSharp g x α.toLinearMap)
/-- Reverse-clock vectors use the metric rather than cometric comparison. -/
def vecCoefficient (h g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : TangentSpace I x :=
  density h g x • metricSharp h x (g.inner x v).toLinearMap
/-- Coefficient action on sections changes no base point or topology. -/
def covAction (h g : SmoothRiemannianMetric I M) (u : CovectorField I M) :=
  fun x => covCoefficient h g x (u x)
/-- The vector action is on the same tangent bundle. -/
def vecAction (h g : SmoothRiemannianMetric I M) (u : VectorField I M) :=
  fun x => vecCoefficient h g x (u x)
/-- Inverses are actual opposite-density musical coefficients. -/
def covInverse (h g : SmoothRiemannianMetric I M) := covCoefficient g h
/-- Same physical inverse for the tangent coefficient. -/
def vecInverse (h g : SmoothRiemannianMetric I M) := vecCoefficient g h
/-- Both complete fiber identities and physical pairing laws must be produced. -/
def FiberContract : Prop :=
  ∀ h g : SmoothRiemannianMetric I M, ∀ x : M,
    (∀ α, covCoefficient g h x (covCoefficient h g x α) = α) ∧
    (∀ α, covCoefficient h g x (covCoefficient g h x α) = α) ∧
    (∀ v, vecCoefficient g h x (vecCoefficient h g x v) = v) ∧
    (∀ v, vecCoefficient h g x (vecCoefficient g h x v) = v) ∧
    (∀ α β, covPair h x (covCoefficient h g x α) β =
      density h g x * covPair g x α β) ∧
    (∀ v w, h.inner x (vecCoefficient h g x v) w =
      density h g x * g.inner x v w)
/-- This statement uses native smooth bundle topology, not componentwise continuity only. -/
def SmoothActionContract : Prop :=
  ∀ h g : SmoothRiemannianMetric I M,
    (∀ u : CovectorField I M, CompactSmoothCovector u →
      CompactSmoothCovector (covAction h g u) ∧
      covectorSupport (covAction h g u) = covectorSupport u) ∧
    (∀ u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport (u : VectorField I M) →
      ∃ v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        (v : VectorField I M) = vecAction h g u ∧
        tsupport (v : VectorField I M) = tsupport (u : VectorField I M))
/-- A direct physical identity, before any completion. -/
theorem vecCoefficient_pair (h g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    h.inner x (vecCoefficient h g x v) w = density h g x * g.inner x v w := by
  simp only [vecCoefficient, map_smul, _root_.smul_apply, smul_eq_mul,
    inner_metricSharp]
  rfl
/-- The reference density is strictly positive, including dimension zero. -/
theorem density_positive (h g : SmoothRiemannianMetric I M) (x : M) :
    0 < density h g x := riemannianVolumeDensity_pos h g x
/-- Density inverse law is already native; no determinant reimplementation. -/
theorem density_reciprocal (h g : SmoothRiemannianMetric I M) (x : M) :
    density h g x * density g h x = 1 := riemannianVolumeDensity_mul_swap h g x
/-- Reference-vector identity does not require a chosen frame. -/
theorem vecCoefficient_self (h : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : vecCoefficient h h x v = v := by
  simp only [vecCoefficient, density, riemannianVolumeDensity_self, one_smul]
  exact (metricFlatMap h x).symm_apply_apply v

end Pro.MovingMass
