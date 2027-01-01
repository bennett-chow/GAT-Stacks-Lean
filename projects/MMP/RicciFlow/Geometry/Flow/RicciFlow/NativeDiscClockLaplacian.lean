/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockStokes

/-! # Taking the physical Laplacian of an affine comparison -/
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

/-- Trace the diagonal comparison against the actual metric.
The lower bound uses the real dimension. -/
def nativeDiscClockLaplacianContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
    ∀ (u v : C^∞⟮II, M; ℝ⟯) (θ : ℝ) (x : M),
      (∀ w : TangentSpace II x, let e := ![w, J x w]
        0 ≤ canonicalFundamentalForm g x e + θ * manifoldDdc J u u.contMDiff x e -
          manifoldDdc J v v.contMDiff x e) →
      -(Module.finrank ℝ E : ℝ) ≤ θ * ΔG g u x - ΔG g v x

open private trace_eq_orthonormal_sum from
  RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
open private frozen_form frozen_ddc from RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential

omit [SigmaCompactSpace M] in
private lemma clock_lap_sum (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x))
    (ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (u : C^∞⟮II, M; ℝ⟯) :
    ΔG g u x = ∑ i, manifoldDdc J u u.contMDiff x ![e i, J x (e i)] := by
  rw [laplacian_canonicalDC g hg.1 hg.2, frozen_ddc]
  unfold MixedTrace.complexTrace MixedTrace.realTrace
  rw [trace_eq_orthonormal_sum g x e ho, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Finset.sum_congr rfl fun i _ =>
    MixedTrace.inner_raisedEndomorphism g (frozen_form u) x (e i) (e i)

omit [SigmaCompactSpace M] in
/-- Sum in the real orthonormal frame. The trace of the physical
metric contributes one for each real direction. -/
theorem native_disc_clock_laplacian (g : SmoothRiemannianMetric II M) :
    nativeDiscClockLaplacianContract g := by
  intro hg u v θ x h
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  rw [clock_lap_sum g hg x e ho u, clock_lap_sum g hg x e ho v, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have he : -(Module.finrank ℝ E : ℝ) = ∑ _i : Fin (Module.finrank ℝ E), (-1 : ℝ) := by simp
  rw [he]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h (e i)
  dsimp only at hi
  rw [canonicalFundamentalForm_apply g hg.1, hg.1, ho, ite_eq_left rfl] at hi
  linarith only [hi]

end DifferentialGeometry.PDE.RicciFlow
end
