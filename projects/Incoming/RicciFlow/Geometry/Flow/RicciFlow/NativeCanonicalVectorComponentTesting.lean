/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorGeneratorTesting
import RicciFlow.Analysis.Sobolev.VectorH1GradientContraction

/-! # Actual scalar component testing of the canonical vector row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Actual compact vector dual test for contraction by a physical scalar gradient. -/
def vectorGradientContractionTestContract (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B) : Prop :=
  ∀ F : SmoothCcTensorH1 q 0 0,
    ∃! X : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x, X.val x = TensorRSField.scalar0 F.toCcTensor.toSection x • gradFun q φ x) ∧
      (tsupport (X.val : ∀ x, TangentSpace I x) ⊆
        tsupport (TensorRSField.scalar0 F.toCcTensor.toSection)) ∧
      ∀ J : TensorL2 1 0 q,
        ⟪vectorL2GradientContraction q φ hφ B hB hb J,
          scalarH1ToL2 q (smoothToTensorH1Compl q 0 0 F)⟫_ℝ =
          ⟪J, compactVectorToL2 q X⟫_ℝ

private def componentTest (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (F : SmoothCcTensorH1 q 0 0) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) := by
  let f := TensorRSField.scalar0 F.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth F.toCcTensor.toSection
  refine ⟨⟨fun x => f x • gradFun q φ x, hf.smul_section (gradG q ⟨φ, hφ⟩).contMDiff⟩, ?_⟩
  apply (SmoothCcTensor.scalar0_hasCompactSupport q F.toCcTensor).mono
  intro x hx hz
  apply hx
  change tangentSpaceModelContinuousLinearEquiv (I := I) x (f x • gradFun q φ x) = 0
  rw [show f x = 0 from hz, zero_smul, map_zero]

omit [SigmaCompactSpace M] in
private lemma componentTest_support (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (F : SmoothCcTensorH1 q 0 0) :
    tsupport ((componentTest q φ hφ F).val : ∀ x, TangentSpace I x) ⊆
      tsupport (TensorRSField.scalar0 F.toCcTensor.toSection) := by
  apply closure_mono
  intro x hx hz
  apply hx
  change TensorRSField.scalar0 F.toCcTensor.toSection x • gradFun q φ x = 0
  rw [hz, zero_smul]

private lemma componentTest_pairing (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (F : SmoothCcTensorH1 q 0 0) (J : TensorL2 1 0 q) :
    ⟪vectorL2GradientContraction q φ hφ B hB hb J,
      scalarH1ToL2 q (smoothToTensorH1Compl q 0 0 F)⟫_ℝ =
      ⟪J, compactVectorToL2 q (componentTest q φ hφ F)⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 q).induction_on J
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2GradientContraction_core, scalarH1ToL2_smoothToTensorH1Compl, L2.inner_def]
  have hcore := inner_vectorCoreToTensor q
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U (componentTest q φ hφ F)
  change ⟪(compactTangentTensorEquiv q U : TensorL2 1 0 q),
    compactVectorToL2 q (componentTest q φ hφ F)⟫_ℝ = _ at hcore
  rw [hcore]
  apply integral_congr_ae
  filter_upwards [(memLp_compactTangent_contraction q φ hφ U).coeFn_toLp,
    (SmoothCcTensor.memLp_scalar0 q F.toCcTensor 2).coeFn_toLp] with x hu hf
  rw [hu, hf, Real.inner_apply]
  change q.inner x (gradFun q φ x) (U.val x) * TensorRSField.scalar0 F.toCcTensor.toSection x =
    q.inner x (U.val x) (TensorRSField.scalar0 F.toCcTensor.toSection x • gradFun q φ x)
  rw [map_smul, smul_eq_mul]
  have hsym := (tangentMetricData q x).metric.inner_comm (gradFun q φ x) (U.val x)
  change q.inner x (gradFun q φ x) (U.val x) = q.inner x (U.val x) (gradFun q φ x) at hsym
  rw [hsym, mul_comm]

/-- The actual compact tangent dual test, with exact support and completed scalar pairing. -/
theorem vector_gradient_contraction_test (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B) :
    vectorGradientContractionTestContract q φ hφ B hB hb := by
  intro F
  refine ⟨componentTest q φ hφ F, ⟨fun _ => rfl, componentTest_support q φ hφ F,
    componentTest_pairing q φ hφ B hB hb F⟩, ?_⟩
  intro Y hY
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact hY.1 x

set_option maxHeartbeats 1200000 in
-- Elaborate original canonical witnesses after the completed default isDefEq timeout.
/-- The actual scalar gradient component has the same native trace and generator weak equation. -/
def nativeCanonicalVectorComponentTestingContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) : Prop :=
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
    let F := (hw V).choose
    let b := (hw V).choose_spec.choose
    ∀ (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      ∀ (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (_hcφ : HasCompactSupport φ),
        ∃ (B : ℝ) (hB : 0 ≤ B)
          (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV φ x) (gradFun qV φ x)) ≤ B),
        ∀ Z : Test,
          let u := (exists_unique_native_source_open_extension q V.val
            Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
          ∀ (F0 : SmoothCcTensorH1 qV 0 0)
            (_hχF : ∀ x ∈ tsupport (TensorRSField.scalar0 F0.toCcTensor.toSection), χ x = 1),
            let fL := scalarH1ToL2 qV (smoothToTensorH1Compl qV 0 0 F0)
            let L := vectorL2GradientContraction qV φ hφ B hB hb
            ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
              (∀ x, X.val x =
                TensorRSField.scalar0 F0.toCcTensor.toSection x • gradFun qV φ x) ∧
              (tsupport (X.val : ∀ x, TangentSpace I x) ⊆
                tsupport (TensorRSField.scalar0 F0.toCcTensor.toSection)) ∧
              (∀ J : TensorL2 1 0 qV, ⟪L J, fL⟫_ℝ = ⟪J, compactVectorToL2 qV X⟫_ℝ) ∧
              ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
                (∀ r x, (W r).val x =
                  Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
                (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
                  tsupport (X.val : ∀ x, TangentSpace I x)) ∧
                ∃ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
                  (∀ r x, (G r).val x =
                    -TensorMetric.vectorReconstructionAt x
                      (Geometry.Connection.rawTensorConnLap (g (pr r)) 1 0
                        (fun y =>
                          (compactTangentTensorEquiv (g (pr r)) (W (pt r))).toSection y) x) +
                      ricciSharp (g (pr r)) x ((W (pt r)).val x) +
                      metricScalarAt (g (pr r)) x • (W (pt r)).val x) ∧
                  (∀ r, tsupport ((G r).val : ∀ x, TangentSpace I x) ⊆
                    tsupport (X.val : ∀ x, TangentSpace I x)) ∧
                  let P := fun t : Icc (0 : ℝ) T =>
                    ⟪L (hc.choose V Z t), fL⟫_ℝ
                  let R := fun r : ℝ =>
                    -vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                      (compactVectorToL2 qV (G r))
                  ∃! z : timeH1 ℝ T,
                    z.initial = ⟪L u, fL⟫_ℝ ∧
                    (z.deriv =ᵐ[timeMeasure T] R) ∧
                    (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                    (∀ a b : Icc (0 : ℝ) T,
                      IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 4800000 in
-- Normalize original canonical witnesses after the completed default whnf timeout.
/-- Construct the compact component bound and preserve the original row, source and clocks. -/
theorem native_canonical_vector_component_testing
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hgen : nativeCanonicalVectorGeneratorTestingContract S k hT ht hw) :
    nativeCanonicalVectorComponentTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorComponentTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp φ hφ hcφ
  obtain ⟨A, B, _hA, hB, _ha, hb⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport qV φ hφ hcφ
  refine ⟨B, hB, hb, ?_⟩
  intro Z u F0 hχF fL L
  let hp := vector_gradient_contraction_test qV φ hφ B hB hb F0
  let X := hp.choose
  have hx := hp.choose_spec.1
  refine ⟨X, hx.1, hx.2.1, hx.2.2, ?_⟩
  have hχX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), χ x = 1 :=
    fun x hh => hχF x (hx.2.1 hh)
  have htest :
    ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ r x, (W r).val x =
        Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
      (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
        tsupport (X.val : ∀ x, TangentSpace I x)) ∧
      ∃ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        (∀ r x, (G r).val x =
          -TensorMetric.vectorReconstructionAt x
            (Geometry.Connection.rawTensorConnLap (g (pr r)) 1 0
              (fun y => (compactTangentTensorEquiv (g (pr r)) (W (pt r))).toSection y) x) +
            ricciSharp (g (pr r)) x ((W (pt r)).val x) +
            metricScalarAt (g (pr r)) x • (W (pt r)).val x) ∧
        (∀ r, tsupport ((G r).val : ∀ x, TangentSpace I x) ⊆
          tsupport (X.val : ∀ x, TangentSpace I x)) ∧
        let P := fun t : Icc (0 : ℝ) T =>
          ⟪hc.choose V Z t, compactVectorToL2 qV X⟫_ℝ
        let R := fun r : ℝ =>
          -vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
            (compactVectorToL2 qV (G r))
        ∃! z : timeH1 ℝ T,
          z.initial = ⟪u, compactVectorToL2 qV X⟫_ℝ ∧
          (z.deriv =ᵐ[timeMeasure T] R) ∧
          (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
          (∀ a b : Icc (0 : ℝ) T,
            IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    hgen V χ hχ hcomp hsupp Z X hχX
  let W := htest.choose
  have hW := htest.choose_spec.1
  have hWs := htest.choose_spec.2.1
  let hG := htest.choose_spec.2.2
  let G := hG.choose
  have hGv := hG.choose_spec.1
  have hGs := hG.choose_spec.2.1
  have hpath := hG.choose_spec.2.2
  refine ⟨W, hW, hWs, G, hGv, hGs, ?_⟩
  intro P R
  have hpair (J : TensorL2 1 0 qV) :
      ⟪L J, fL⟫_ℝ = ⟪J, compactVectorToL2 qV X⟫_ℝ := hx.2.2 J
  simpa only [P, R, hpair] using hpath

end DifferentialGeometry.PDE.RicciFlow
end
