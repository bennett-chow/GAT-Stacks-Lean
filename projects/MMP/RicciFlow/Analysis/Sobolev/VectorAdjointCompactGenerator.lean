/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeakConnectionLaplacian
import RicciFlow.Analysis.Sobolev.VectorAdjointForm
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth

/-! # The actual compact smooth geometric adjoint generator -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.TensorMetric

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def roughField (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Core (I := I) (M := M) :=
  (compactTangentTensorEquiv g).symm
    (vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g X))

omit [SigmaCompactSpace M] in
private lemma rough_value (g : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) (x : M) :
    (roughField g X).val x = -vectorReconstructionAt x
      (rawTensorConnLap g 1 0 (fun y => (compactTangentTensorEquiv g X).toSection y) x) := by
  by_cases hd : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    let : ∀ x : M, Subsingleton (TangentSpace I x) := fun _ => by
      change Subsingleton E
      infer_instance
    exact Subsingleton.elim _ _
  let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
  let T := compactTangentTensorEquiv g X
  change vectorReconstructionAt x ((vectorH1GreenTest g T - T).toSection x) = _
  rw [vectorH1GreenTest, dite_eq_right hd]
  have he : T - rawTensorConnLapSmooth g 1 0 T - T = -rawTensorConnLapSmooth g 1 0 T := by
    abel
  rw [he]
  change vectorReconstructionAt x (-(rawTensorConnLapSmooth g 1 0 T).toSection x) = _
  rw [map_neg, rawTensorConnLapSmooth_toSection_apply]

omit [SigmaCompactSpace M] in
private lemma rough_support (g : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) :
    tsupport ((roughField g X).val : ∀ x, TangentSpace I x) ⊆
      tsupport (X.val : ∀ x, TangentSpace I x) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hz : roughField g X = 0 := by
      simp only [roughField, vectorWeakConnectionCoreOutput, vectorH1GreenTest,
        dite_eq_left hd, sub_self, map_zero]
    rw [hz]
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact (hx rfl).elim
  let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
  have hs : tsupport (fun x => TensorRSSpace.toModel
      ((compactTangentTensorEquiv g X).toSection x)) ⊆
        tsupport (X.val : ∀ x, TangentSpace I x) := by
    apply closure_mono
    intro x hx hz
    apply hx
    have ht : (compactTangentTensorEquiv g X).toSection x = 0 := by
      change vectorEvaluationEquiv x (X.val x) = 0
      exact (congrArg (fun v : TangentSpace I x => vectorEvaluationEquiv x v) hz).trans
        ((vectorEvaluationEquiv x).map_zero)
    exact (congrArg (fun v : TensorRSSpace 1 0 I x => TensorRSSpace.toModel v) ht).trans
      TensorRSSpace.toModel_zero
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have ht := rawTensorConnLap_eq_zero_of_not_mem_tsupport g 1 0
    (compactTangentTensorEquiv g X).toSection (fun hh => hn (hs hh))
  apply hx
  rw [rough_value, ht, map_zero, neg_zero]
  rfl

private def ricciField (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Core (I := I) (M := M) := by
  let R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => ricciSharp g x (X.val x), (ricciSharp_contMDiff g).clm_bundle_apply X.val.contMDiff⟩
  refine ⟨R, ?_⟩
  change IsCompact (closure {x : M | ricciSharp g x (X.val x) ≠ 0})
  apply (compactlySupportedSmoothTangentSections_support X).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  exact (congrArg (fun v : TangentSpace I x => ricciSharp g x v) hz).trans
    ((ricciSharp g x).map_zero)

private def generator (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Core (I := I) (M := M) :=
  roughField g X + ricciField g X + compactTangentMul _ (metricScalar_smooth g) X

omit [SigmaCompactSpace M] in
private lemma generator_value (g : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) (x : M) :
    (generator g X).val x = -vectorReconstructionAt x
      (rawTensorConnLap g 1 0 (fun y => (compactTangentTensorEquiv g X).toSection y) x) +
      ricciSharp g x (X.val x) + metricScalarAt g x • X.val x := by
  change (roughField g X).val x + ricciSharp g x (X.val x) +
    metricScalarAt g x • X.val x = _
  rw [rough_value]

omit [SigmaCompactSpace M] in
private lemma generator_support (g : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) :
    tsupport ((generator g X).val : ∀ x, TangentSpace I x) ⊆
      tsupport (X.val : ∀ x, TangentSpace I x) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hX : X.val x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hN : (roughField g X).val x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hn (rough_support g X hh))
  apply hx
  change (roughField g X).val x + ricciSharp g x (X.val x) +
    metricScalarAt g x • X.val x = 0
  rw [hN, hX, map_zero, smul_zero, add_zero, add_zero]

private lemma energy_pairing (g : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) (a : TensorH1Compl g 1 0) :
    vectorH1Energy g a (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩) =
      ⟪TensorH1ComplToTensorL2 g 1 0 a,
        (compactTangentTensorEquiv g (roughField g X) : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorH1Energy_symm, vectorH1Energy_apply, vectorH1_inner_greenTest,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  simp only [roughField, LinearEquiv.apply_symm_apply, vectorWeakConnectionCoreOutput,
    UniformSpace.Completion.coe_sub, inner_sub_right]
  congr 1 <;> exact real_inner_comm _ _

private lemma ricci_pairing (g : SmoothRiemannianMetric I M) {KR : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (X : Core (I := I) (M := M)) (w : TensorL2 1 0 g) :
    vectorL2RicciForm g hR w (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
      ⟪w, (compactTangentTensorEquiv g (ricciField g X) : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorL2RicciForm_symm, ← real_inner_comm w _]
  refine (denseRange_compactTangentTensorL2 g).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  rw [(vectorL2RicciForm_core g hR X Y).2, inner_reconstructVectorField]
  simp only [compactTangentTensorEquiv_apply]
  erw [reconstructVectorField_vectorCoreToTensor, reconstructVectorField_vectorCoreToTensor]
  apply integral_congr_ae
  filter_upwards with x
  exact (inner_ricciSharp g x (X.val x) (Y.val x)).symm

omit [I.Boundaryless] in
private lemma scalar_pairing (g : SmoothRiemannianMetric I M) {KS : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (X : Core (I := I) (M := M)) (w : TensorL2 1 0 g) :
    vectorL2ScalarForm g hS w (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
      ⟪w, (compactTangentTensorEquiv g
        (compactTangentMul _ (metricScalar_smooth g) X) : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorL2ScalarForm_symm, ← real_inner_comm w _]
  refine (denseRange_compactTangentTensorL2 g).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  rw [(vectorL2ScalarForm_core g hS X Y).2, inner_reconstructVectorField]
  simp only [compactTangentTensorEquiv_apply]
  erw [reconstructVectorField_vectorCoreToTensor, reconstructVectorField_vectorCoreToTensor]
  apply integral_congr_ae
  filter_upwards with x
  change metricScalarAt g x * g.inner x (X.val x) (Y.val x) =
    g.inner x (metricScalarAt g x • X.val x) (Y.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]

private lemma generator_pairing (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (X : Core (I := I) (M := M)) (a : TensorH1Compl g 1 0) :
    vectorH1AdjointForm g hR hS a
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩) =
      ⟪TensorH1ComplToTensorL2 g 1 0 a,
        (compactTangentTensorEquiv g (generator g X) : TensorL2 1 0 g)⟫_ℝ := by
  rw [vectorH1AdjointForm_apply, energy_pairing,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, ricci_pairing, scalar_pairing]
  simp only [generator, map_add, UniformSpace.Completion.coe_add, inner_add_right]

/-- The literal rough-Laplacian/Ricci/scalar output, its support, and all-native-H1 pairing. -/
def vectorAdjointCompactGeneratorContract (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) : Prop :=
  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃! G : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x : M, G.val x =
        -TensorMetric.vectorReconstructionAt x
          (rawTensorConnLap g 1 0 (fun y => (compactTangentTensorEquiv g X).toSection y) x) +
          ricciSharp g x (X.val x) + metricScalarAt g x • X.val x) ∧
      tsupport (G.val : ∀ x, TangentSpace I x) ⊆
        tsupport (X.val : ∀ x, TangentSpace I x) ∧
      ∀ a : TensorH1Compl g 1 0,
        vectorH1AdjointForm g hR hS a
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩) =
          ⟪TensorH1ComplToTensorL2 g 1 0 a,
            (compactTangentTensorEquiv g G : TensorL2 1 0 g)⟫_ℝ

/-- Produce the literal geometric generator, its support and every native H1 pairing. -/
theorem vector_adjoint_compact_generator (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) :
    vectorAdjointCompactGeneratorContract g hR hS := by
  intro X
  refine ⟨generator g X, ⟨generator_value g X, generator_support g X,
    generator_pairing g hR hS X⟩, ?_⟩
  intro Y hY
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact (hY.1 x).trans (generator_value g X x).symm

private lemma family_pairing
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hS : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (t : K) (X G : Core (I := I) (M := M))
    (hG : ∀ a : TensorH1Compl (g t) 1 0,
      vectorH1AdjointForm (g t) (hR t t.property) (hS t t.property) a
        (smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) X⟩) =
        ⟪TensorH1ComplToTensorL2 (g t) 1 0 a,
          (compactTangentTensorEquiv (g t) G : TensorL2 1 0 (g t))⟫_ℝ)
    (a : TensorH1Compl q 1 0) :
    vectorMetricFamilyAdjoint q g hb hA hR hS t a
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
      vectorL2FamilyMass q g hb t (TensorH1ComplToTensorL2 q 1 0 a)
        (compactTangentTensorEquiv q G : TensorL2 1 0 q) := by
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let L := vectorL2MetricEquiv q (g t) (hb t t.property)
  have hx : F (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
      smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) X⟩ :=
    vectorH1MetricEquiv_tangent q (g t) (hb t t.property) (hA t t.property) X
  have hGmap : L (compactTangentTensorEquiv q G : TensorL2 1 0 q) =
      (compactTangentTensorEquiv (g t) G : TensorL2 1 0 (g t)) :=
    vectorL2MetricEquiv_tangent q (g t) (hb t t.property) G
  have hj := congrArg (fun f => f a)
    (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property))
  change TensorH1ComplToTensorL2 (g t) 1 0 (F a) =
    L (TensorH1ComplToTensorL2 q 1 0 a) at hj
  change vectorH1AdjointForm (g t) (hR t t.property) (hS t t.property) (F a)
    (F (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩)) =
      ⟪L (TensorH1ComplToTensorL2 q 1 0 a), L (compactTangentTensorEquiv q G)⟫_ℝ
  rw [hx, hG, hj, hGmap]

private lemma mass_cutoff
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hS : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (t : K) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (A : ℝ) (hA0 : 0 ≤ A)
    (ha : ∀ x, |ψ x| ≤ A) (G : Core (I := I) (M := M))
    (hψG : ∀ x ∈ tsupport (G.val : ∀ x, TangentSpace I x), ψ x = 1)
    (J : TensorL2 1 0 q) :
    vectorL2FamilyMass q g hb t (vectorL2Mul q ψ hψ A hA0 ha J)
      (compactTangentTensorEquiv q G : TensorL2 1 0 q) =
      vectorL2FamilyMass q g hb t J (compactTangentTensorEquiv q G : TensorL2 1 0 q) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on J
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2Mul_core,
    (vectorL2FamilyMass_core q g hb hR hS t (compactTangentMul ψ hψ U) G).2.2.1,
    (vectorL2FamilyMass_core q g hb hR hS t U G).2.2.1]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport (G.val : ∀ x, TangentSpace I x)
  · change (g t).inner x (ψ x • U.val x) (G.val x) = _
    rw [hψG x hx, one_smul]
  · have hz : G.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    have he (v : TangentSpace I x) : (g t).inner x v (G.val x) = 0 :=
      (congrArg (fun w : TangentSpace I x => (g t).inner x v w) hz).trans (map_zero _)
    exact (he _).trans (he _).symm

/-- The same literal generator after native metric transport and legitimate cutoff removal. -/
def vectorAdjointCompactGeneratorFamilyContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hS : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS) : Prop :=
  ∀ (t : K) (X : compactlySupportedSmoothTangentSections (I := I) (M := M)),
    ∃! G : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x : M, G.val x =
        -TensorMetric.vectorReconstructionAt x
          (rawTensorConnLap (g t) 1 0
            (fun y => (compactTangentTensorEquiv (g t) X).toSection y) x) +
          ricciSharp (g t) x (X.val x) + metricScalarAt (g t) x • X.val x) ∧
      tsupport (G.val : ∀ x, TangentSpace I x) ⊆
        tsupport (X.val : ∀ x, TangentSpace I x) ∧
      (∀ a : TensorH1Compl q 1 0,
        vectorMetricFamilyAdjoint q g hb hA hR hS t a
          (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
          vectorL2FamilyMass q g hb t (TensorH1ComplToTensorL2 q 1 0 a)
            (compactTangentTensorEquiv q G : TensorL2 1 0 q)) ∧
      ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (A : ℝ) (hA0 : 0 ≤ A)
        (ha : ∀ x, |ψ x| ≤ A)
        (_hψX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), ψ x = 1)
        (a : TensorH1Compl q 1 0) (J : TensorL2 1 0 q),
        TensorH1ComplToTensorL2 q 1 0 a = vectorL2Mul q ψ hψ A hA0 ha J →
          vectorMetricFamilyAdjoint q g hb hA hR hS t a
            (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
            vectorL2FamilyMass q g hb t J (compactTangentTensorEquiv q G : TensorL2 1 0 q)

/-- Preserve the actual geometric output under native metric transport and cutoff locality. -/
theorem vector_adjoint_compact_generator_family
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hS : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS) :
    vectorAdjointCompactGeneratorFamilyContract q g hb hA hR hS := by
  intro t X
  obtain ⟨G, hG, _⟩ := vector_adjoint_compact_generator (g t)
    (hR t t.property) (hS t t.property) X
  have hp := family_pairing q g hb hA hR hS t X G hG.2.2
  refine ⟨G, ⟨hG.1, hG.2.1, hp, ?_⟩, ?_⟩
  · intro ψ hψ A hA0 ha hψX a J hJ
    rw [hp, hJ]
    exact mass_cutoff q g hb hR hS t ψ hψ A hA0 ha G
      (fun x hx => hψX x (hG.2.1 hx)) J
  · intro Y hY
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hY.1 x).trans (hG.1 x).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
