/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalReferenceChartForcingSources
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ReferenceChartForcing
import RicciFlow.Analysis.Sobolev.ScalarChartDirectional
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

open private canonicalCoordinateTransport from OriginalCoordinateMetricTransportSources

open private originalCarrierChartDirectional from OriginalChartDirectionalSources

open private originalCarrierReferenceForcing from OriginalReferenceChartForcingSources

/-- Coordinates of any actual localized vector agree on the original inner chart. -/
private def originalCarrierCoordinateLocalization {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let _ : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let q := (S.family.metric c).restrictOpen V.val
    ∀ (α : V.val) (O O₀ : Set Eucl), IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α →
      ∀ hO₀ : IsOpen O₀, closure O₀ ⊆ O →
      ∀ hcf : nativeCompactCoordinateCoframeContract q α O O₀,
      let ξ := fun j : Fin (Module.finrank ℝ E) =>
        (⟨Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y j),
          (hcf.choose_spec.2.2.2.2.1 j).1⟩ : C^∞⟮I, V.val; ℝ⟯)
      let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      ∃ hO₀c : IsCompact (closure O₀),
      ∃ hO₀s : closure O₀ ⊆ Chart.chartTargetEuclid (I := I) α,
        (∀ j, ∃! L : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0,
          coordinateH1Realization q (ξ j) L ∧ coordinateH1LocalizationContract q (ξ j) L) ∧
        ∀ (i : Fin (Module.finrank ℝ E))
          (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val)),
          (∀ x, X.val x = gradFun q (ξ i) x) →
          ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ),
          (∀ x ∈ tsupport X.val, ∀ᶠ z in 𝓝 x, χ (z : M) = 1) →
          (∀ y ∈ O₀, χ (κ y) = 1) ∧
          ∀ (j : Fin (Module.finrank ℝ E))
            (L : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0),
            coordinateH1Realization q (ξ j) L →
            ∀ (B : ℝ) (hB : 0 ≤ B)
              (hb : ∀ x, Real.sqrt (q.inner x (gradFun q (ξ j) x) (gradFun q (ξ j) x)) ≤ B)
              (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A)
              (u : TensorH1Compl q 1 0) (v : TensorL2 1 0 q),
              TensorH1ComplToTensorL2 q 1 0 u = vectorL2Mul q (fun x : V.val => χ x)
                (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x) v →
              chartRestrictionLp q α hO₀.measurableSet hO₀c hO₀s 2 (scalarH1ToL2 q (L u))
                =ᵐ[volume.restrict O₀] fun y =>
                  vectorL2GradientContraction q (ξ j) (ξ j).property B hB hb v (κ y)

private theorem localization_on_original_carriers {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) :
    originalCarrierCoordinateLocalization S c := by
  intro V _σ q α O O₀ hOc hOs hO₀ hO₀O hcf ξ κ
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hO₀s : closure O₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hO₀O.trans (subset_closure.trans hOs)
  have hc (j : Fin (Module.finrank ℝ E)) : HasCompactSupport (ξ j : V.val → ℝ) := by
    exact (hcf.choose_spec.2.2.2.2.1 j).2.1
  refine ⟨hO₀c, hO₀s, ?_, ?_⟩
  · intro j
    have hp : coordinateH1TransportContract q q (ξ j) :=
      coordinate_h1_metric_transport q q (ξ j) (hc j)
    let L := hp.1.exists.choose
    have hL : coordinateH1Realization q (ξ j) L := hp.1.exists.choose_spec
    exact ⟨L, ⟨hL, coordinate_h1_localization q (ξ j) L (hc j) hL⟩,
      fun L' hL' => hp.1.unique hL'.1 hL⟩
  · intro i X hX χ hχ hnear
    have hone (y : Eucl) (hy : y ∈ O₀) : χ (κ y) = 1 := by
      have hp : q.inner (κ y) (X.val (κ y))
          (chartBasisVecFiber (I := I) α i (κ y)) = 1 := by
        rw [hX]
        exact (hcf.choose_spec.2.2.2.2.2.2.1 y hy i i).trans (ite_eq_left rfl)
      have hn : X.val (κ y) ≠ 0 := by
        intro hz
        rw [hz, map_zero, zero_apply] at hp
        exact zero_ne_one hp
      exact (hnear (κ y) (subset_closure hn)).self_of_nhds
    refine ⟨hone, ?_⟩
    intro j L hL B hB hb A hA ha u v hlocal
    exact ((coordinate_h1_localization q (ξ j) L (hc j) hL).2 B hB hb).2
      (fun x : V.val => χ x) (hχ.comp contMDiff_subtype_val) A hA
      (fun x => ha x) u v hlocal |>.2 α O₀ hO₀ hO₀c hO₀s hone

theorem original_unit_sources_coordinate_localization {D : RealTimeInterval}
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
        canonicalCoordinateTransport S k hT ht hw ∧
        originalCarrierChartDirectional S c ∧
        originalCarrierReferenceForcing S c ∧
        originalCarrierCoordinateLocalization S c := by
  intro hki hkm
  have hp := original_unit_sources_reference_chart_forcing S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, hinterior, hcf, hci, hj, hfl, hfr, hff, hlf, hsd, hcomp,
    hmove, htrans, hdir, href, localization_on_original_carriers S c⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_coordinate_localization))
end MovingForcingConsumers
