/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorComponentTesting
import RicciFlow.Analysis.Sobolev.VectorAdjointGeneratorLeibniz

/-! # Expanded canonical scalar component generator -/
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


private def coefficientGradientCore (h q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) := by
  let U := gradG q ⟨φ, hφ⟩
  let V := Pro.MovingMass.vecAction h q U
  have hs : Function.support (fun x => V x) ⊆ tsupport φ := by
    intro x hx
    apply support_gradFun_subset q φ
    intro hz
    apply hx
    change Pro.MovingMass.vecCoefficient h q x (gradFun q φ x) = 0
    exact (Pro.MovingMass.vecCoefficient_eq_zero_iff h q x _).mpr hz
  have hc : HasCompactSupport (fun x => V x) :=
    HasCompactSupport.of_support_subset_isCompact hcφ hs
  refine ⟨⟨V, Pro.MovingMass.smooth_vecAction h q U⟩, ?_⟩
  apply hc.mono
  intro x hx hz
  apply hx
  change tangentSpaceModelContinuousLinearEquiv (I := I) x (V x) = 0
  exact (congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
    (show V x = (0 : TangentSpace I x) from hz)).trans (map_zero _)

private lemma coefficientGradientCore_support (h q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ) :
    tsupport ((coefficientGradientCore h q φ hφ hcφ).val : ∀ x, TangentSpace I x) ⊆
      tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  apply support_gradFun_subset q φ
  intro hz
  apply hx
  change Pro.MovingMass.vecCoefficient h q x (gradFun q φ x) = 0
  exact (Pro.MovingMass.vecCoefficient_eq_zero_iff h q x _).mpr hz

omit [I.Boundaryless] in
private lemma coefficient_gradient_density (h q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (x : M) :
    Pro.MovingMass.vecCoefficient h q x (gradFun q φ x) =
      Pro.MovingMass.density h q x • gradFun h φ x := by
  have he : (q.inner x (gradFun q φ x)).toLinearMap =
      (mfderiv I 𝓘(ℝ) φ x).toLinearMap := by
    ext v
    exact inner_gradFun q φ x v
  rw [Pro.MovingMass.vecCoefficient, he]
  rfl

set_option maxHeartbeats 1200000 in
-- Elaborate the complete original witnesses after the retained default whnf timeout.
/-- The actual scalar gradient component has the same native trace and generator weak equation. -/
def nativeCanonicalVectorComponentExpansionContract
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
        ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
          (∀ r x, (Γ r).val x =
            Pro.MovingMass.vecCoefficient (g (c - r)) qV x (gradFun qV φ x)) ∧
          (∀ r x, (Γ r).val x = Pro.MovingMass.density (g (c - r)) qV x •
            gradFun (g (c - r)) φ x) ∧
          (∀ r, tsupport ((Γ r).val : ∀ x, TangentSpace I x) ⊆ tsupport φ) ∧
          ∃ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ r x, (A r).val x =
              -TensorMetric.vectorReconstructionAt x
                (Geometry.Connection.rawTensorConnLap (g (pr r)) 1 0
                  (fun y => (compactTangentTensorEquiv (g (pr r)) (Γ (pt r))).toSection y) x) +
                ricciSharp (g (pr r)) x ((Γ (pt r)).val x) +
                metricScalarAt (g (pr r)) x • (Γ (pt r)).val x) ∧
            (∀ r, tsupport ((A r).val : ∀ x, TangentSpace I x) ⊆ tsupport φ) ∧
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
                (∀ r x, (W r).val x =
                  TensorRSField.scalar0 F0.toCcTensor.toSection x • (Γ r).val x) ∧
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
                  (∀ r x, (G r).val x =
                    TensorRSField.scalar0 F0.toCcTensor.toSection x • (A r).val x -
                    Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g (pr r)))
                      (g (pr r)) (TensorRSField.scalar0 F0.toCcTensor.toSection) x •
                        (Γ (pt r)).val x -
                    (2 : ℝ) • TensorMetric.vectorReconstructionAt x
                      ((TensorRSNabla.tensorRSCovariantDerivative I V.val 1 0
                          (Geometry.Connection.LeviCivita (g (pr r)))).toFun
                        (fun y => (compactTangentTensorEquiv (g (pr r)) (Γ (pt r))).toSection y)
                        x (Geometry.Operator.gradientFun (g (pr r))
                          (TensorRSField.scalar0 F0.toCcTensor.toSection) x))) ∧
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
-- Normalize the original witnesses after the retained completed default whnf timeout.
/-- Expand the original component generator with its actual inverse-mass gradient. -/
theorem native_canonical_vector_component_expansion
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hcomponent : nativeCanonicalVectorComponentTestingContract S k hT ht hw) :
    nativeCanonicalVectorComponentExpansionContract S k hT ht hw := by
  unfold nativeCanonicalVectorComponentExpansionContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp φ hφ hcφ
  obtain ⟨B, hB, hb, hdata⟩ := hcomponent V χ hχ hcomp hsupp φ hφ hcφ
  let Γ := fun r : ℝ => coefficientGradientCore (g (c - r)) qV φ hφ hcφ
  have hΓ (r : ℝ) (x : V.val) : (Γ r).val x =
      Pro.MovingMass.vecCoefficient (g (c - r)) qV x (gradFun qV φ x) := rfl
  have hΓs (r : ℝ) : tsupport ((Γ r).val : ∀ x, TangentSpace I x) ⊆ tsupport φ :=
    coefficientGradientCore_support (g (c - r)) qV φ hφ hcφ
  let hp := fun r : ℝ => vector_adjoint_compact_generator (g (pr r))
    (F.ricciBound (pr r) (pr r).property) (F.scalarBound (pr r) (pr r).property) (Γ (pt r))
  let A := fun r : ℝ => (hp r).choose
  refine ⟨B, hB, hb, Γ, hΓ, ?_, hΓs, A, ?_, ?_, ?_⟩
  · intro r x
    exact (hΓ r x).trans (coefficient_gradient_density (g (c - r)) qV φ x)
  · intro r x
    exact (hp r).choose_spec.1.1 x
  · intro r
    exact (hp r).choose_spec.1.2.1.trans (hΓs (pt r))
  intro Z u F0 hχF fL L
  obtain ⟨X, hX, hXs, hpair, W, hW, hWs, G, hG, hGs, hpath⟩ := hdata Z F0 hχF
  let f := TensorRSField.scalar0 F0.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth F0.toCcTensor.toSection
  have hmul (r : ℝ) (x : V.val) : (W r).val x = f x • (Γ r).val x := by
    rw [hW, hX, hΓ]
    exact (Pro.MovingMass.vecCoefficientEquiv (g (c - r)) qV x).map_smul (f x) _
  have hWeq (r : ℝ) : W r = compactTangentMul f hf (Γ r) := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    exact hmul r
  refine ⟨X, hX, hXs, hpair, W, hW, hmul, hWs, G, hG, ?_, hGs, hpath⟩
  intro r x
  rw [hG, hWeq]
  rw [vector_adjoint_generator_leibniz (g (pr r)) f hf (Γ (pt r)) x]
  rw [show (A r).val x = _ from (hp r).choose_spec.1.1 x]

end DifferentialGeometry.PDE.RicciFlow
end
