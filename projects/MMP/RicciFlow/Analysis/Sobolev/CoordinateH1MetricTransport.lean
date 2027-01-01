/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport

/-! # Metric-independent completed scalar coordinates: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A completed coordinate is fixed by its actual compact smooth core differential. -/
def coordinateH1Realization (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0) : Prop :=
  ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
    scalarH1ToL2 g (L (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
      =ᵐ[riemannianVolumeMeasure I M g] fun x => mvfderiv I ξ x (U.val x)

/-- Coordinates exist uniquely and commute with actual scalar and vector metric transport. -/
def coordinateH1TransportContract (g h : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∃! Lg, coordinateH1Realization g ξ Lg) ∧
  (∃! Lh, coordinateH1Realization h ξ Lh) ∧
  ∀ (Lg : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0)
    (Lh : TensorH1Compl h 1 0 →L[ℝ] TensorH1Compl h 0 0),
    coordinateH1Realization g ξ Lg → coordinateH1Realization h ξ Lh →
    ∀ (C K : ℝ) (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
      (hA : VectorConnectionBound g h K),
      Lh.comp (vectorH1MetricEquiv g h hb hA).toContinuousLinearMap =
        (scalarH1MetricEquiv g h hb).toContinuousLinearMap.comp Lg

open private exists_coordinate coordinate_core from
  RicciFlow.Analysis.Sobolev.CompletedFrameForcing
open private pairingCore scalar_core_ext from
  RicciFlow.Analysis.Sobolev.VectorH1GradientContraction

private lemma realized_core (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0)
    (hL : coordinateH1Realization g ξ L)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    L (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) =
      smoothToTensorH1Compl g 0 0 (pairingCore g (gradG g ξ) U) := by
  apply scalarH1ToL2_injective g
  exact Lp.ext ((hL U).trans (coordinate_core g ξ U).symm)

private lemma coordinate_unique (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (L₁ L₂ : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0)
    (h₁ : coordinateH1Realization g ξ L₁) (h₂ : coordinateH1Realization g ξ L₂) : L₁ = L₂ := by
  ext u
  refine (denseRange_compactTangentTensorH1 g).induction_on u
    (isClosed_eq L₁.continuous L₂.continuous) ?_
  intro U
  exact (realized_core g ξ L₁ h₁ U).trans (realized_core g ξ L₂ h₂ U).symm

private lemma coordinate_exists (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (hc : HasCompactSupport ξ) : ∃! L, coordinateH1Realization g ξ L := by
  obtain ⟨L, hL⟩ := exists_coordinate g ξ hc
  have hr : coordinateH1Realization g ξ L := by
    intro U
    rw [hL U]
    exact coordinate_core g ξ U
  exact ⟨L, hr, fun L' hL' => coordinate_unique g ξ L' L hL' hr⟩

omit [SigmaCompactSpace M] in
private lemma pairing_core_transport (g h : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    scalarH1MetricCore g h (pairingCore g (gradG g ξ) U) =
      pairingCore h (gradG h ξ) U := by
  apply scalar_core_ext h
  funext x
  simp only [scalarH1MetricCore, pairingCore, LinearMap.coe_mk, AddHom.coe_mk,
    SmoothCcTensor.scalar0_ofScalar]
  exact (inner_gradFun g ξ x (U.val x)).trans (inner_gradFun h ξ x (U.val x)).symm

/-- The actual differential determines both coordinates and commutes with metric transport. -/
theorem coordinate_h1_metric_transport (g h : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport ξ) :
    coordinateH1TransportContract g h ξ := by
  refine ⟨coordinate_exists g ξ hc, coordinate_exists h ξ hc, ?_⟩
  intro Lg Lh hg hh C K hb hA
  ext u
  refine (denseRange_compactTangentTensorH1 g).induction_on u
    (isClosed_eq (Lh.continuous.comp (vectorH1MetricEquiv g h hb hA).continuous)
      ((scalarH1MetricEquiv g h hb).continuous.comp Lg.continuous)) ?_
  intro U
  change Lh (vectorH1MetricEquiv g h hb hA
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) = _
  rw [vectorH1MetricEquiv_core]
  change Lh (smoothToTensorH1Compl h 1 0 ⟨compactTangentTensorEquiv h U⟩) = _
  rw [realized_core h ξ Lh hh U]
  change _ = scalarH1MetricMap g h hb
    (Lg (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  rw [realized_core g ξ Lg hg U, scalarH1MetricMap_core, pairing_core_transport]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
