/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalMovingFrameCoefficientSources
import RicciFlow.Analysis.Sobolev.CoordinateH1MetricTransport
import RicciFlow.Analysis.Sobolev.MovingFrameForcingCoefficients
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing
import RicciFlow.Analysis.Sobolev.ScalarH1Directional
import RicciFlow.Analysis.Sobolev.LocalFrameForcing
import RicciFlow.Analysis.Sobolev.CompactFrameForcing
import RicciFlow.Geometry.Manifold.CompactChartFrame
import RicciFlow.Analysis.Sobolev.CompactVectorForcingLeibniz
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateInterior
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarInteriorRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarSpacetime
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace MovingForcingConsumers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private canonicalContractionApplication from OriginalInverseMassContractionSources
open private canonicalGeneratorForcingApplication from OriginalGeneratorForcingSources

open private canonicalChartGreenApplication from OriginalChartGreenSources

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open private canonicalScalarChartSpacetimeApplication from OriginalScalarChartSources

open private canonicalScalarNormalizedChartApplication from OriginalNormalizedChartSources

open private canonicalScalarInteriorApplication from OriginalScalarInteriorSources

open private originalCarrierCoframes from OriginalCoordinateCoframeSources

open private originalCarrierForcingLeibniz from OriginalForcingLeibnizSources

open private originalCarrierCompactFrames from OriginalCompactCoordinateFrameSources

open private originalCarrierFrameForcing from OriginalFrameForcingSources

open private originalCarrierLocalForcing from OriginalLocalFrameForcingSources

open private originalCarrierScalarDirectional from OriginalScalarDirectionalSources

open private originalCarrierCompletedForcing from OriginalCompletedFrameForcingSources

open private originalCarrierMovingCoefficients from OriginalMovingFrameCoefficientSources

/-- The existing canonical PDE slab transports the very same scalar coordinate representatives. -/
private def canonicalCoordinateTransport {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let _ : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let q := (S.family.metric c).restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT := (hw V).choose
    ∀ (ξ : C^∞⟮I, V.val; ℝ⟯), HasCompactSupport ξ →
    ∃ Lq : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0,
      coordinateH1Realization q ξ Lq ∧
      ∀ t : Icc (c - T) c,
        let Ht := vectorH1MetricEquiv q (g t)
          (F.metricBound t t.property) (F.connectionBound t t.property)
        let St := scalarH1MetricEquiv q (g t) (F.metricBound t t.property)
        ∃ Lt : TensorH1Compl (g t) 1 0 →L[ℝ] TensorH1Compl (g t) 0 0,
          coordinateH1Realization (g t) ξ Lt ∧
          Lt.comp Ht.toContinuousLinearMap = St.toContinuousLinearMap.comp Lq ∧
          (∀ u,
            (scalarH1ToL2 (g t) (Lt (Ht u)) =ᵐ[riemannianVolumeMeasure I V.val q]
              scalarH1ToL2 q (Lq u)) ∧
            (scalarH1ToL2 (g t) (Lt (Ht u)) =ᵐ[riemannianVolumeMeasure I V.val (g t)]
              scalarH1ToL2 q (Lq u))) ∧
          ∀ (n : ℕ) (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := V.val))
            (frame : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := V.val))
            (η : Fin n → C^∞⟮I, V.val; ℝ⟯) (W : Set V.val)
            (hc : completedFrameForcingContract (g t) Γ A frame η W) (j : Fin n),
            η j = ξ → hc.choose_spec.choose j = Lt

private lemma coordinate_transport_family (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T C K : ℝ}
    (hm : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound q (g t) K)
    (ξ : C^∞⟮I, M; ℝ⟯) (hξ : HasCompactSupport ξ) :
    ∃ Lq : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0,
      coordinateH1Realization q ξ Lq ∧
      ∀ t : Icc (c - T) c,
        let Ht := vectorH1MetricEquiv q (g t)
          (hm t t.property) (hA t t.property)
        let St := scalarH1MetricEquiv q (g t) (hm t t.property)
        ∃ Lt : TensorH1Compl (g t) 1 0 →L[ℝ] TensorH1Compl (g t) 0 0,
          coordinateH1Realization (g t) ξ Lt ∧
          Lt.comp Ht.toContinuousLinearMap = St.toContinuousLinearMap.comp Lq ∧
          (∀ u,
            (scalarH1ToL2 (g t) (Lt (Ht u)) =ᵐ[riemannianVolumeMeasure I M q]
              scalarH1ToL2 q (Lq u)) ∧
            (scalarH1ToL2 (g t) (Lt (Ht u)) =ᵐ[riemannianVolumeMeasure I M (g t)]
              scalarH1ToL2 q (Lq u))) ∧
          ∀ (n : ℕ) (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M))
            (frame : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
            (η : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M)
            (hc : completedFrameForcingContract (g t) Γ A frame η W) (j : Fin n),
            η j = ξ → hc.choose_spec.choose j = Lt := by
  have hq : coordinateH1TransportContract q q ξ :=
    coordinate_h1_metric_transport q q ξ hξ
  let Lq := hq.1.exists.choose
  have hLq : coordinateH1Realization q ξ Lq := hq.1.exists.choose_spec
  refine ⟨Lq, hLq, ?_⟩
  intro t Ht St
  have hp := coordinate_h1_metric_transport (I := I) (M := M) q (g t) ξ hξ
  let Lt := hp.2.1.exists.choose
  have hLt : coordinateH1Realization (g t) ξ Lt := hp.2.1.exists.choose_spec
  have huniq : ∀ L, coordinateH1Realization (g t) ξ L → L = Lt :=
    fun L hL => hp.2.1.unique hL hLt
  have he := hp.2.2 Lq Lt hLq hLt _ _
    (hm t t.property) (hA t t.property)
  refine ⟨Lt, hLt, he, ?_, ?_⟩
  · intro u
    have hev := congrArg (fun L : TensorH1Compl q 1 0 →L[ℝ]
      TensorH1Compl (g t) 0 0 => L u) he
    change Lt (Ht u) = St (Lq u) at hev
    rw [hev]
    exact scalarH1MetricEquiv_ae q (g t) (hm t t.property) (Lq u)
  · intro n Γ A frame η W hc j hj
    apply huniq
    intro U
    have hh := hc.choose_spec.choose_spec.1.1 j U
    apply hh.trans
    exact Filter.Eventually.of_forall fun x =>
      congrArg (fun f : C^∞⟮I, M; ℝ⟯ => mvfderiv I f x (U.val x)) hj

private theorem canonical_coordinate_transport {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    canonicalCoordinateTransport S k hT ht hw := by
  intro V _σ q g F ξ hξ
  exact coordinate_transport_family q g F.metricBound F.connectionBound ξ hξ

theorem original_unit_sources_coordinate_metric_transport {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
        nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw ∧
        canonicalContractionApplication S k hT ht ∧
        canonicalGeneratorForcingApplication S k hT ht ∧
        canonicalChartGreenApplication (c := c) S hT ∧
        nativeCanonicalScalarSpacetimeContract S k hT ht ∧
        canonicalScalarChartSpacetimeApplication S k hT ht ∧
        canonicalScalarNormalizedChartApplication S k hT ht ∧
        canonicalScalarInteriorApplication S k hT ht ∧
        originalCarrierCoframes S c ∧
        nativeCanonicalCoordinateInteriorContract S k hT ht ∧
        nativeCanonicalCoordinateFirstJetContract S k hT ht ∧
        originalCarrierForcingLeibniz S ∧
        originalCarrierCompactFrames S c ∧
        originalCarrierFrameForcing S c ∧
        originalCarrierLocalForcing S c ∧
        originalCarrierScalarDirectional S ∧
        originalCarrierCompletedForcing S c ∧
        originalCarrierMovingCoefficients S c ∧
        canonicalCoordinateTransport S k hT ht hw := by
  intro hki hkm
  have hp := original_unit_sources_moving_frame_coefficients S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, hinterior, hcf, hci, hj, hfl, hfr, hff, hlf, hsd, hcomp,
    hmove, canonical_coordinate_transport S k hT ht hw⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_coordinate_metric_transport))
end MovingForcingConsumers
