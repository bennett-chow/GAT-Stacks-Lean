/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalScalarNormalizationSources
import RicciFlow.Analysis.Sobolev.VectorAdjointDiffusionPairing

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

/-- Completed diffusion paired with the same actual forcing and canonical H1 realization. -/
private def diffusionApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      ∃ Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) qV x (X.val x)) ∧
        (∀ t x, (A t).val x = -TensorMetric.vectorReconstructionAt x
          (DifferentialGeometry.Geometry.Connection.rawTensorConnLap (g t) 1 0
            (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
          ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
        ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
          movingVectorFirstOrderForcingContract.{0, _, _, _} qV g Γ A
            F.metricBound F.connectionBound ∧
          (∀ t : Icc (c - T) c, vectorAdjointDiffusionPairingContract (g t)
            (F.ricciBound t t.property) (F.scalarBound t t.property) (Γ t) (A t)) ∧
          ∃ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ ∧
            tsupport χ ⊆ (V.val : Set M) ∧
            (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) ∧
            ∃ (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |χ x| ≤ B),
              ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
                ∃ Y : timeL2 (TensorH1Compl qV 1 0) T,
                  ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
                    fun r => vectorL2Mul qV (fun x : V.val => χ x)
                      (hχ.comp contMDiff_subtype_val) B hB (fun x => hb x)
                        (hc.choose V Z (pt r))) ∧
                  MemLp (fun r => vectorMetricFamilyFirstOrderForcing qV g Γ A
                    F.metricBound F.connectionBound (pr r) (Y r)) 2 (timeMeasure T) ∧
                  ∃! G : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V.val qV)),
                    (∀ᵐ r ∂timeMeasure T,
                      ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I V.val qV]
                        vectorMetricFamilyFirstOrderForcing qV g Γ A
                          F.metricBound F.connectionBound (pr r) (Y r)) ∧
                      ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
                        (compact_vector_first_order_forcing (g (pr r)) (Γ (pr r))
                          (A (pr r))).choose_spec.2.choose
                            (vectorH1MetricEquiv qV (g (pr r))
                              (F.metricBound (pr r) (pr r).property)
                              (F.connectionBound (pr r) (pr r).property) (Y r)))) ∧
                    (∫ p, G p ^ 2 ∂(timeMeasure T).prod (riemannianVolumeMeasure I V.val qV)) ≤ N


set_option maxHeartbeats 1200000 in
-- Retained completed default run exhausted canonical-witness normalization.
private lemma diffusion_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hf : forcingApplication S k hT ht) : diffusionApplication S k hT ht := by
  unfold diffusionApplication
  intro q O _σO Test hc pt pr V qV g X
  obtain ⟨Γ, A, hΓ, hA, F, hF, hrest⟩ := hf V X
  refine ⟨Γ, A, hΓ, hA, F, hF, ?_, hrest⟩
  intro t
  exact vector_adjoint_diffusion_pairing (g t) (F.ricciBound t t.property)
    (F.scalarBound t t.property) (Γ t) (A t) (hA t)

set_option maxHeartbeats 1200000 in
-- Retained completed default run exhausted the full original-conclusion conjunction.
theorem original_unit_sources_diffusion_pairing {D : RealTimeInterval}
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
    (((((((((((((((((∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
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
        diffusionApplication S k hT ht) := by
  intro hki hkm
  have hp := original_unit_sources_scalar_normalization S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  refine ⟨hp, ?_⟩
  intro ht hw
  exact diffusion_on_canonical_row S k hT ht (hp.1.2 ht hw)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_diffusion_pairing))
end MovingForcingConsumers
