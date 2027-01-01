/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalCompletedFrameForcingSources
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

/-- Actual inverse-mass fields and generators give all coefficient jets on original charts. -/
private def originalCarrierMovingCoefficients {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c : ℝ) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let _ : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let q := (S.family.metric c).restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
    ∃ Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
      (∀ t x, (A t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
        ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
    ∀ (α : V.val) (O O₀ : Set Eucl), IsOpen O₀ →
      ∀ hcf : nativeCompactCoordinateCoframeContract ((S.family.metric c).restrictOpen V.val)
        α O O₀, ∀ hf : Geometry.compactChartFrameContract (I := I) α hcf.choose,
      let W := (extChartAt I α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀
      ∃ ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯,
        (∀ i x, ξ i x = Chart.chartPullback I α (fun y : Eucl => hcf.choose y * y i) x) ∧
        IsOpen W ∧
        (∀ y ∈ O₀ ∩ Chart.chartTargetEuclid (I := I) α,
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ W) ∧
        movingFrameForcingCoefficientContract g D Γ A hf.choose ξ W

private theorem moving_coefficients_on_original_carriers {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (c : ℝ) :
    originalCarrierMovingCoefficients S c := by
  intro V _σ q g X
  have hg : MetricFamilySmoothOn D g := (isSolutionOn_restrictOpen S hS V.val).smoothMetric
  obtain ⟨Γ, hΓ, _, hΓs, _⟩ := inverse_mass_covariant_regularity q g D hg X
  obtain ⟨A, hA, _, _, _⟩ := compact_moving_vector_generator g D hg Γ hΓs
  refine ⟨Γ, A, hΓ, hA, ?_⟩
  intro α O O₀ hO₀ hcf hf
  dsimp only
  let η := hcf.choose
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hd := hcf.choose_spec
  dsimp only at hd
  obtain ⟨_hη, _hηc, _hηs, hnear, hξ, _hvalues, _hpair, hrec⟩ := hd
  let ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, V.val; ℝ⟯ :=
    fun i => ⟨Chart.chartPullback I α (fun y : Eucl => η y * y i), (hξ i).1⟩
  have hW : IsOpen ((extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O₀) :=
    isOpen_extChartAt_preimage' α (hO₀.preimage (toEuclidean (E := E)).continuous)
  refine ⟨ξ, fun _ _ => rfl, hW, ?_, ?_⟩
  · intro y hy
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rcases hy.2 with ⟨z, hz, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    refine ⟨(extChartAt I α).map_target hyt, ?_⟩
    change toEuclidean (extChartAt I α ((extChartAt I α).symm _)) ∈ O₀
    rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
    exact hy.1
  · have hξc : ∀ j, HasCompactSupport (ξ j) := fun j => (hξ j).2.1
    apply inverse_mass_frame_forcing_coefficients q g D hg X Γ A hΓ hA
      (Module.finrank ℝ E) hf.choose ξ _ hW hξc
    intro x hx
    let y := toEuclidean (extChartAt I α x)
    have hy : y ∈ O₀ := hx.2
    have hyt : y ∈ Chart.chartTargetEuclid (I := I) α :=
      ⟨extChartAt I α x, (extChartAt I α).map_source hx.1, rfl⟩
    have hκ : κ y = x := by
      change (extChartAt I α).symm ((toEuclidean (E := E)).symm
        (toEuclidean (extChartAt I α x))) = x
      rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv hx.1]
    have hηy : η y = 1 :=
      (show η =ᶠ[𝓝 y] (fun _ => 1) from hnear y (subset_closure hy)).eq_of_nhds
    have hframe (i) : (hf.choose i).val (κ y) = chartBasisVecFiber (I := I) α i (κ y) := by
      have hh := hf.choose_spec.2.2.1 y hyt i
      change (hf.choose i).val (κ y) = η y • chartBasisVecFiber (I := I) α i (κ y) at hh
      exact hh.trans (by rw [hηy, one_smul])
    have hs : ∀ v : TangentSpace I (κ y),
        v = ∑ l, mvfderiv I (ξ l) (κ y) v • (hf.choose l).val (κ y) := by
      intro v
      have hh := hrec y hy v
      simp only [inner_gradFun] at hh
      change v = ∑ l, mvfderiv I (ξ l) (κ y) v • chartBasisVecFiber (I := I) α l (κ y) at hh
      simpa only [hframe] using hh
    exact hκ ▸ hs

theorem original_unit_sources_moving_frame_coefficients {D : RealTimeInterval}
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
        originalCarrierMovingCoefficients S c := by
  intro hki hkm
  have hp := original_unit_sources_completed_frame_forcing S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, hinterior, hcf, hci, hj, hfl, hfr, hff, hlf, hsd, hcomp,
    moving_coefficients_on_original_carriers S hS c⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_moving_frame_coefficients))
end MovingForcingConsumers
