/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceGrowth

/-! # The physical energy in the original clock -/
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

/-- Keep both moving volume factors and the precise interval
when converting the exceptional gradient action to a positive integral. -/
def nativeDiscSchwarzEnergyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a b : ℝ) (L : C^∞⟮II, M; ℝ⟯),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    slabAction S a (b - a) (fun t => normGradSqFun (g t) L) →
    (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal
      ((g t).inner x (gradFun (g t) L x) (gradFun (g t) L x)) ∂μ t) =
      ENNReal.ofReal (∫ r, ∫ x, normGradSqFun (g (a + r)) L x ∂μ (a + r)
        ∂timeMeasure (b - a))

open private slab_translate from RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction

/-- Translate the time measure first. Spatial integrability is
only used at almost every elapsed time for that measure. -/
theorem native_disc_schwarz_energy {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscSchwarzEnergyContract S := by
  intro a b L g μ ha
  let F := fun t => normGradSqFun (g t) L
  let G := fun t => ∫⁻ x, ENNReal.ofReal (F t x) ∂μ t
  have hpos (t x) : 0 ≤ F t x := normGradSqFun_nonneg (g t) L x
  have hnn : 0 ≤ᵐ[timeMeasure (b - a)] fun r => ∫ x, F (a + r) x ∂μ (a + r) :=
    ae_of_all _ fun r => integral_nonneg (hpos (a + r))
  have htr := (slab_translate a b).lintegral_comp_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding G
  refine htr.symm.trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ha.2 hnn]
  apply lintegral_congr_ae
  filter_upwards [ha.1] with r hr
  exact (ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ (hpos (a + r)))).symm

end DifferentialGeometry.PDE.RicciFlow
end
