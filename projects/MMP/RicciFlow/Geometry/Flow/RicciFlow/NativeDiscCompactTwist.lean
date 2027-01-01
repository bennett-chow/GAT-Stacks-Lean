/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGramCeiling

/-! # Uniform coercivity of the positive terminal form on compact sets -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor

/-- Use positivity only on the specified compact set.
The form may degenerate at points outside it. -/
def nativeDiscCompactTwistContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (B : Form E M 2) (K : Set M), IsCompact K → (∀ x ∈ K, PosAt B x) →
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : TangentSpace II x,
      c * h.inner x v v ≤ B x ![v, J x v]

private def compact_twist_tensor (B : Form E M 2) :
    Tensor0SField (I := II) (M := M) ∞ 2 := by
  refine ⟨fun x => (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (B.twistedBilinear J x)).uncurryLeft), ?_⟩
  have h := joint_to02 (I := II) (M := M) (S := (univ : Set ℝ))
    (fun p => B.twistedBilinear J p.1)
    (((B.contMDiff_twistedBilinear J).comp contMDiff_fst).contMDiffOn)
  rw [univ_prod_univ, contMDiffOn_univ] at h
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

omit [SigmaCompactSpace M] in
/-- The compact unit bundle of the reference metric detects
the positive lower bound of the real twisted quadratic form. -/
theorem native_disc_compact_twist (h : SmoothRiemannianMetric II M) :
    nativeDiscCompactTwistContract h := by
  intro B K hK hp
  have he (x : M) (v : TangentSpace II x) :
      quad02 (I := II) (M := M) (compact_twist_tensor B x) v = B x ![v, J x v] := by
    change B.twistedBilinear J x v v = _
    exact B.twistedBilinear_apply J x v v
  obtain ⟨c, hc, hlow⟩ := tensor02_lower_on_of_positive_definite hK h (compact_twist_tensor B)
    (fun x hx v hv => (hp x hx v hv).trans_eq (he x v).symm)
  exact ⟨c, hc, fun x hx v => (hlow x hx v).trans_eq (he x v)⟩

end DifferentialGeometry.PDE.RicciFlow
end
