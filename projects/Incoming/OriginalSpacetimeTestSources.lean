/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalDiffusionPairingSources
import RicciFlow.Analysis.Sobolev.VectorInverseMassSpacetimeTest

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace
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

open private forcingApplication from OriginalMovingForcingSources
open private normalizedComponentApplication from OriginalScalarNormalizationSources
open private diffusionApplication from OriginalDiffusionPairingSources

/-- The actual inverse-mass spacetime tests on the same canonical row's proper slab. -/
private def spacetimeTestApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  ∀ V : O,
    let F := (hw V).choose
    vectorInverseMassSpacetimeTestContract (solutionOnRestrictOpen S V.val)
      (q.restrictOpen V.val) hT F.metricBound F.ricciBound F.scalarBound

private lemma spacetime_tests_on_original_slab {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    spacetimeTestApplication S k hT ht hw := by
  unfold spacetimeTestApplication
  intro q O _σO V F
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hr : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hr
  exact exists_vectorInverseMass_spacetime_test (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) (q.restrictOpen V.val) hT hKD
    F.metricBound F.ricciBound F.scalarBound

set_option maxHeartbeats 1200000 in
-- Retained completed default run exhausted the full original-conclusion conjunction.
theorem original_unit_sources_spacetime_tests {D : RealTimeInterval}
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
    ((((((((((((((((((∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hW : nativeCanonicalWeightedL2Contract S k hT ht,
        ∃ hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose,
          ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
            nativeCanonicalGlobalGradientActionContract S k hT ht hW hG ∧
            nativeCompactVectorTestLocalityContract (c := c) S hT ∧
            nativeCanonicalVectorMassTraceContract S k hT ht hw ∧
            nativeCanonicalVectorLocalDualContract S k hT ht hw ∧
            nativeCanonicalVectorTimeTestingContract S k hT ht hw ∧
            nativeCanonicalVectorGeometricTestingContract S k hT ht hw ∧
            nativeCanonicalVectorReferenceTestingContract S k hT ht hw ∧
            nativeCanonicalVectorAdjointTestingContract S k hT ht hw ∧
            nativeCanonicalVectorGeneratorTestingContract S k hT ht hw ∧
            nativeCanonicalVectorComponentTestingContract S k hT ht hw ∧
            nativeCanonicalVectorComponentExpansionContract S k hT ht hw) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
        (_hc : HasCompactSupport φ),
        vectorH1GradientContractionContract ((S.family.metric c).restrictOpen V.val) φ hφ ∧
        ∃ (B : ℝ) (hB : 0 ≤ B)
          (hb : ∀ x, Real.sqrt (((S.family.metric c).restrictOpen V.val).inner x
            (gradFun ((S.family.metric c).restrictOpen V.val) φ x)
            (gradFun ((S.family.metric c).restrictOpen V.val) φ x)) ≤ B),
          vectorGradientContractionTestContract ((S.family.metric c).restrictOpen V.val)
            φ hφ B hB hb)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        vectorInverseMassTimeTestContract ((S.family.metric c).restrictOpen V.val)
          (fun r => (S.family.metric r).restrictOpen V.val) hT F.metricBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        vectorInverseMassFiberDerivativeContract (solutionOnRestrictOpen S V.val)
          ((S.family.metric c).restrictOpen V.val) c ∧
        vectorInverseMassTestRateContract (solutionOnRestrictOpen S V.val)
          ((S.family.metric c).restrictOpen V.val) F.metricBound F.ricciBound F.scalarBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT),
        (∀ r : Icc (c - T) c,
          vectorAdjointCompactGeneratorContract ((S.family.metric r).restrictOpen V.val)
            (F.ricciBound r r.property) (F.scalarBound r r.property)) ∧
        vectorAdjointCompactGeneratorFamilyContract ((S.family.metric c).restrictOpen V.val)
          (fun r => (S.family.metric r).restrictOpen V.val)
          F.metricBound F.connectionBound F.ricciBound F.scalarBound)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (r : Icc (c - T) c),
        tensorRoughLaplacianLeibnizContract ((S.family.metric r).restrictOpen V.val) ∧
        vectorAdjointGeneratorLeibnizContract ((S.family.metric r).restrictOpen V.val))) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (a : V.val) (U : TopologicalSpace.Opens V.val), a ∈ U →
        DifferentialGeometry.Geometry.compactChartDifferentialsContract (I := I) a U)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      ∀ (V : O) (a : V.val) (U : TopologicalSpace.Opens V.val), a ∈ U →
        DifferentialGeometry.Geometry.compactChartVectorReconstructionContract (I := I) a U)) ∧
    (let P := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : P, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : P) (α : V.val) (O : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        (hO : IsOpen O) (hOc : IsCompact (closure O))
        (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
        (lo hi : ℝ), lo < hi → Icc lo hi ⊆ Icc (0 : ℝ) T →
        ∀ (a b : ℝ), lo < a → b < hi →
        ∀ O₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          IsOpen O₀ → closure O₀ ⊆ O →
          nativeMetricWeakInteriorRegularityContract ((S.family.metric c).restrictOpen V.val)
            (fun r => (S.family.metric (c - r)).restrictOpen V.val)
            lo hi α hO hOc hOs a b O₀)) ∧
    (∀ (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT),
      nativeCanonicalVectorWeakEquationContract S k hT ht →
        nativeCanonicalVectorScalarH1Contract S k hT ht)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (t : Icc (c - T) c) (r s : ℕ)
        (A : SmoothCcTensor ((S.family.metric t).restrictOpen V.val) r s),
        compactTensorL2ContractionContract ((S.family.metric t).restrictOpen V.val) r s A)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ (V : O) (t : Icc (c - T) c)
        (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := V.val)),
        compactVectorFirstOrderForcingContract ((S.family.metric t).restrictOpen V.val) Γ A)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        movingCovariantFieldRegularityContract
          (fun t => (S.family.metric t).restrictOpen V.val) D ∧
        inverseMassCovariantRegularityContract ((S.family.metric c).restrictOpen V.val)
          (fun t => (S.family.metric t).restrictOpen V.val) D)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        let q := (S.family.metric c).restrictOpen V.val
        let g := fun t => (S.family.metric t).restrictOpen V.val
        movingVectorSecondOrderContract g D ∧ compactMovingVectorRoughContract g D ∧
        ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          ∃ Γ L : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
            (∀ t, tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            (∀ t, compactTangentTensorEquiv (g t) (L t) =
              vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t))) ∧
            (∀ t x, (L t).val x = -TensorMetric.vectorReconstructionAt x
              (DifferentialGeometry.Geometry.Connection.rawTensorConnLap (g t) 1 0
                (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x)) ∧
            (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
              (fun p : ℝ × V.val => (⟨p.2, (L p.1).val p.2⟩ : TangentBundle I V.val))
              (D.regular ×ˢ (univ : Set V.val))) ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ D.regular →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : V.val,
                (g t).inner x ((L t).val x) ((L t).val x) ≤ C)) ∧
    (let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
      let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      ∀ V : O,
        let q := (S.family.metric c).restrictOpen V.val
        let g := fun t => (S.family.metric t).restrictOpen V.val
        movingRicciCoefficientContract g D ∧ compactMovingVectorGeneratorContract g D ∧
        ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          ∃ Γ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
            (∀ t, tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            (∀ t x, (G t).val x = -TensorMetric.vectorReconstructionAt x
              (DifferentialGeometry.Geometry.Connection.rawTensorConnLap (g t) 1 0
                (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
              ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
            (∀ t, tsupport ((G t).val : ∀ x, TangentSpace I x) ⊆
              tsupport ((Γ t).val : ∀ x, TangentSpace I x)) ∧
            (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
              (fun p : ℝ × V.val => (⟨p.2, (G p.1).val p.2⟩ : TangentBundle I V.val))
              (D.regular ×ˢ (univ : Set V.val))) ∧
            (∀ J : Set ℝ, IsCompact J → J ⊆ D.regular →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : V.val,
                (g t).inner x ((G t).val x) ((G t).val x) ≤ C) ∧
            ∀ (t KR KS : ℝ)
              (hR : ∀ (x : V.val) (v : TangentSpace I x),
                |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
              (hSc : ∀ x : V.val, |metricScalarAt (g t) x| ≤ KS)
              (a : TensorH1Compl (g t) 1 0),
              vectorH1AdjointForm (g t) hR hSc a
                (smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) (Γ t)⟩) =
                ⟪TensorH1ComplToTensorL2 (g t) 1 0 a,
                  (compactTangentTensorEquiv (g t) (G t) : TensorL2 1 0 (g t))⟫_ℝ)) ∧
    (∀ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      nativeCanonicalVectorWeakEquationContract S k hT ht → forcingApplication S k hT ht)) ∧
    (∀ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      nativeCanonicalVectorWeakEquationContract S k hT ht →
        normalizedComponentApplication S k hT ht)) ∧
    (∀ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      nativeCanonicalVectorWeakEquationContract S k hT ht →
        diffusionApplication S k hT ht)) ∧
    (∀ (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
      (hw : nativeCanonicalVectorWeakEquationContract S k hT ht),
        spacetimeTestApplication S k hT ht hw) := by
  intro hki hkm
  refine ⟨original_unit_sources_diffusion_pairing S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm, ?_⟩
  intro ht hw
  exact spacetime_tests_on_original_slab S hS k hT hreg ht hw

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_spacetime_tests))
end MovingForcingConsumers
