/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalCompactCoordinateFrameSources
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

/-- Actual forcing coefficients in exactly the original compact coordinate frame. -/
private def originalCarrierFrameForcing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let _ : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    ∀ (r : ℝ) (α : V.val) (O O₀ : Set Eucl),
      closure O ⊆ Chart.chartTargetEuclid (I := I) α →
      ∀ hcf : nativeCompactCoordinateCoframeContract ((S.family.metric c).restrictOpen V.val)
        α O O₀, ∀ hf : Geometry.compactChartFrameContract (I := I) α hcf.choose,
      let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      ∃ ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯,
        (∀ i x, ξ i x = Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y i) x) ∧
        ∀ Γ A : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          compactFrameForcingContract ((S.family.metric r).restrictOpen V.val)
            Γ A hf.choose ξ (κ '' O₀)

private theorem frame_forcing_on_original_carriers {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : originalCarrierFrameForcing S c := by
  intro V _σ r α O O₀ hOs hcf hf
  dsimp only
  let η := hcf.choose
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hd := hcf.choose_spec
  dsimp only at hd
  obtain ⟨_hη, _hηc, _hηs, hnear, hξ, _hvalues, _hpair, hrec⟩ := hd
  let ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯ :=
    fun i => ⟨Chart.chartPullback I α (fun y : Eucl => η y * y i), (hξ i).1⟩
  refine ⟨ξ, fun _ _ => rfl, ?_⟩
  intro Γ A
  apply compact_frame_forcing
  rintro x ⟨y, hy, rfl⟩ v
  have hηy : η y = 1 :=
    (show η =ᶠ[𝓝 y] (fun _ => 1) from hnear y (subset_closure hy)).eq_of_nhds
  have hηsupp : y ∈ tsupport η := subset_closure (Function.mem_support.mpr (by
    rw [hηy]
    exact one_ne_zero))
  have hyt : y ∈ Chart.chartTargetEuclid (I := I) α :=
    hOs (subset_closure (_hηs hηsupp))
  have hframe (i) : (hf.choose i).val (κ y) = chartBasisVecFiber (I := I) α i (κ y) := by
    have hh := hf.choose_spec.2.2.1 y hyt i
    change (hf.choose i).val (κ y) = η y • chartBasisVecFiber (I := I) α i (κ y) at hh
    exact hh.trans (by rw [hηy, one_smul])
  have hh := hrec y hy v
  simp only [inner_gradFun] at hh
  change v = ∑ l, mvfderiv I (ξ l) (κ y) v • chartBasisVecFiber (I := I) α l (κ y) at hh
  change v = ∑ l, mvfderiv I (ξ l) (κ y) v • (hf.choose l).val (κ y)
  simpa only [hframe] using hh

theorem original_unit_sources_frame_forcing {D : RealTimeInterval}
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
        originalCarrierFrameForcing S c := by
  intro hki hkm
  have hp := original_unit_sources_compact_coordinate_frame S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj, hfl, hfr⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, hinterior, hcf, hci, hj, hfl, hfr, frame_forcing_on_original_carriers S c⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_frame_forcing))
end MovingForcingConsumers
