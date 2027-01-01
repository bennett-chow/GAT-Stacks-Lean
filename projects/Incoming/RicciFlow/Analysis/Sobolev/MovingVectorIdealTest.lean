/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorMeasurableIdealTest
import RicciFlow.Analysis.Sobolev.MovingVectorH1Length
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyForms
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source
import RicciFlow.Analysis.Sobolev.ScalarMetricFamilyForms
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Analysis.Sobolev.VectorAdjointForm

/-! # Joint moving-metric native radial tests -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private theorem closed_graph_choice {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [Zero Y]
    (R : X → Y → Prop) (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ W : X → Y, @Measurable _ _ (borel _) (borel _) W ∧
      (∀ x y, R x y → W x = y) ∧ (∀ x, (¬ ∃ y, R x y) → W x = 0) := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let G := {p : X × Y | R p.1 p.2}
  let : CompleteSpace G := hc.isComplete.completeSpace_coe
  let f : G → X := fun p => p.val.1
  have hf : MeasurableEmbedding f := by
    apply (continuous_fst.comp continuous_subtype_val).measurableEmbedding
    intro p q hpq
    change p.val.1 = q.val.1 at hpq
    apply Subtype.ext
    apply Prod.ext hpq
    have hq : R q.val.1 q.val.2 := q.property
    rw [← hpq] at hq
    exact hu p.val.1 p.val.2 q.val.2 p.property hq
  cases isEmpty_or_nonempty G with
  | inl he =>
    let := he
    refine ⟨fun _ => 0, measurable_const, ?_, fun _ _ => rfl⟩
    intro x y hxy
    exact isEmptyElim (⟨(x, y), hxy⟩ : G)
  | inr he =>
    let := he
    have hr : Set.range f = {x | ∃ y, R x y} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.val.2, p.property⟩
      · rintro ⟨y, hxy⟩
        exact ⟨⟨(x, y), hxy⟩, rfl⟩
    have hset : MeasurableSet {x | ∃ y, R x y} := hr ▸ hf.measurableSet_range
    let W : X → Y := fun x => if ∃ y, R x y then (hf.invFun x).val.2 else 0
    refine ⟨W, Measurable.ite hset
      (measurable_snd.comp (measurable_subtype_coe.comp hf.measurable_invFun))
      measurable_const, ?_, fun x hx => ite_eq_right hx⟩
    intro x y hxy
    let p : G := ⟨(x, y), hxy⟩
    have hinv : hf.invFun x = p := hf.leftInverse_invFun p
    change (if ∃ y, R x y then (hf.invFun x).val.2 else 0) = y
    rw [ite_eq_left ⟨y, hxy⟩, hinv]

private lemma alignment_graph_closed {T V S H : Type*}
    [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace S]
    [TopologicalSpace H] [Preorder H] [OrderClosedTopology H] [T2Space H] [Zero H]
    (j : S → H) (L : T × V → H) (m : T × (V × V) → ℝ) (s : T × (H × H) → ℝ)
    (hj : Continuous j) (hL : Continuous L) (hm : Continuous m) (hs : Continuous s) :
    IsClosed {p : (T × (V × S)) × V |
      (0 ≤ j p.1.2.2 ∧ j p.1.2.2 ≤ L (p.1.1, p.1.2.1)) ∧
      L (p.1.1, p.2) = j p.1.2.2 ∧
      m (p.1.1, (p.1.2.1, p.2)) = s (p.1.1, (L (p.1.1, p.1.2.1), j p.1.2.2))} := by
  have ct : Continuous (fun p : (T × (V × S)) × V => p.1.1) :=
    continuous_fst.comp continuous_fst
  have ca : Continuous (fun p : (T × (V × S)) × V => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have cb : Continuous (fun p : (T × (V × S)) × V => j p.1.2.2) :=
    hj.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  exact ((isClosed_le continuous_const cb).inter
    (isClosed_le cb (hL.comp (ct.prodMk ca)))).inter
    ((isClosed_eq (hL.comp (ct.prodMk continuous_snd)) cb).inter
      (isClosed_eq (hm.comp (ct.prodMk (ca.prodMk continuous_snd)))
        (hs.comp (ct.prodMk ((hL.comp (ct.prodMk ca)).prodMk cb)))))

private lemma integrable_moving_form {T V Ω : Type*}
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [NormedAddCommGroup V]
    [MeasurableSpace Ω] (μ : Measure Ω) (F : T × (V × V) → ℝ) (hF : Continuous F)
    (A : ℝ) (hA : ∀ t u v, |F (t, (u, v))| ≤ A * ‖u‖ * ‖v‖)
    (τ : Ω → T) (hτ : Measurable τ) (u v : Ω → V) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun r => F (τ r, (u r, v r))) μ := by
  have hm := hF.comp_aestronglyMeasurable
    (hτ.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
  have hi := (hu.norm.integrable_mul hv.norm).const_mul A
  apply hi.mono' hm
  filter_upwards with r
  rw [Real.norm_eq_abs]
  exact (hA (τ r) (u r) (v r)).trans_eq (mul_assoc _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma inner_eq_of_norm_eq {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : V →L[ℝ] X) (B : V →L[ℝ] Y) (h : ∀ a, ‖A a‖ = ‖B a‖) (a b : V) :
    ⟪A a, A b⟫_ℝ = ⟪B a, B b⟫_ℝ := by
  have hA := norm_sub_sq_real (A a) (A b)
  rw [← map_sub, h (a - b), h a, h b] at hA
  have hB := norm_sub_sq_real (B a) (B b)
  rw [← map_sub] at hB
  linarith only [hA, hB]

private def connectionHodgeEquiv
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hK : 0 ≤ K) (hRic : ScalarComparison.RicciLower g K) :
    TensorH1Compl g 0 1 ≃L[ℝ] ScalarComparison.HodgeDomain g where
  toFun := ScalarComparison.connectionH1ToHodge g
  invFun := ScalarComparison.hodgeToConnectionH1 g
  left_inv := ScalarComparison.connectionH1ToHodge_rightInverse g K hK hRic
  right_inv := ScalarComparison.connectionH1ToHodge_leftInverse g K hK hRic
  map_add' := (ScalarComparison.connectionH1ToHodge g).map_add
  map_smul' := (ScalarComparison.connectionH1ToHodge g).map_smul
  continuous_toFun := (ScalarComparison.connectionH1ToHodge g).continuous
  continuous_invFun := (ScalarComparison.hodgeToConnectionH1 g).continuous

private lemma h1_norm_split (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : TensorH1Compl g r s) :
    ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g r s a‖ ^ 2 + ‖tensorCovGradL2Compl g r s a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g r s).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g r s).continuous.norm.pow 2))) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    SmoothCcTensorH1.norm_sq_eq_inner_self, SmoothCcTensor.norm_sq_eq_inner_self,
    SmoothCcTensor.norm_sq_eq_inner_self, tensorH1Inner_def]
  congr 1
  rw [tensorL2Inner]
  apply integral_congr_ae
  filter_upwards with x
  exact tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad g r s S.toCcTensor S.toCcTensor x

private lemma native_energy_grad (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 a, tensorCovGradL2Compl g 1 0 b⟫_ℝ = vectorH1Energy g a b := by
  have ha := h1_norm_split g 1 0 a
  have hb := h1_norm_split g 1 0 b
  have hd := h1_norm_split g 1 0 (a - b)
  have h₁ := norm_sub_sq_real a b
  have h₂ := norm_sub_sq_real (TensorH1ComplToTensorL2 g 1 0 a)
    (TensorH1ComplToTensorL2 g 1 0 b)
  have h₃ := norm_sub_sq_real (tensorCovGradL2Compl g 1 0 a) (tensorCovGradL2Compl g 1 0 b)
  rw [← map_sub] at h₂ h₃
  rw [vectorH1Energy_apply]
  linarith only [ha, hb, hd, h₁, h₂, h₃]

private theorem slice_tests (g : SmoothRiemannianMetric I M) {K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (L : TensorH1Compl g 1 0 → TensorH1Compl g 0 0)
    (hL : ∀ a, scalarH1ToL2 g (L a) = N (TensorH1ComplToTensorL2 g 1 0 a))
    (a : TensorH1Compl g 1 0) (b : TensorH1Compl g 0 0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 a) x) :
    ∃ w : TensorH1Compl g 1 0,
      N (TensorH1ComplToTensorL2 g 1 0 w) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 w⟫_ℝ =
        ⟪N (TensorH1ComplToTensorL2 g 1 0 a), scalarH1ToL2 g b⟫_ℝ ∧
      scalarMinimalEnergy g (L a) b ≤ vectorH1Energy g a w ∧
      ‖w‖ ^ 2 ≤ (1 + K) * ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 11 * (1 + K) * ((Module.finrank ℝ E : ℝ) + 2) * ‖a‖ ^ 2) ∧
      ∀ w' : TensorH1Compl g 1 0,
        N (TensorH1ComplToTensorL2 g 1 0 w') = scalarH1ToL2 g b →
        ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 w'⟫_ℝ =
          ⟪N (TensorH1ComplToTensorL2 g 1 0 a), scalarH1ToL2 g b⟫_ℝ → w' = w := by
  have hRic : ScalarComparison.RicciLower g K := by
    intro x v
    rw [neg_mul]
    exact neg_le_of_abs_le (hR x v)
  obtain ⟨F₀, F₁, hcore, hcomm, hgrad⟩ := exists_vector_covector_metric_duality g
  let H₁ := F₁.toContinuousLinearEquiv.trans (connectionHodgeEquiv g hK hRic)
  have hH (a : TensorH1Compl g 1 0) :
      ScalarComparison.hodgeToConnectionH1 g (H₁ a) = F₁ a :=
    ScalarComparison.connectionH1ToHodge_rightInverse g K hK hRic (F₁ a)
  have hreal (a : TensorH1Compl g 1 0) :
      realize (ScalarComparison.baseCore g) (H₁ a) =
        F₀ (TensorH1ComplToTensorL2 g 1 0 a) := by
    rw [← ScalarComparison.hodgeToConnectionH1_realize g K hK hRic, hH, hcomm]
  have henergy (a z : TensorH1Compl g 1 0) :
      ⟪tensorCovGradL2Compl g 0 1 (ScalarComparison.hodgeToConnectionH1 g (H₁ a)),
        tensorCovGradL2Compl g 0 1 (ScalarComparison.hodgeToConnectionH1 g (H₁ z))⟫_ℝ =
        vectorH1Energy g a z := by
    rw [hH, hH]
    exact (inner_eq_of_norm_eq ((tensorCovGradL2Compl g 0 1).comp
      F₁.toContinuousLinearEquiv.toContinuousLinearMap)
      (tensorCovGradL2Compl g 1 0) hgrad a z).trans
        (native_energy_grad g a z)
  let N₀ := fun u => ScalarComparison.physicalNorm g (F₀ u)
  have hN₀ : LipschitzWith 1 N₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hh := (ScalarComparison.physicalNorm_lipschitz g).dist_le_mul (F₀ u) (F₀ v)
    simp only [NNReal.coe_one, one_mul] at hh ⊢
    exact hh.trans_eq (F₀.dist_map u v)
  have hn (S : SmoothCcTensor g 1 0) :
      N₀ (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))) := by
    let X := (compactTangentTensorEquiv g).symm S
    have hX : compactTangentTensorEquiv g X = S := (compactTangentTensorEquiv g).apply_symm_apply S
    obtain ⟨α, hα, h₀, _⟩ := hcore X
    rw [← hX]
    change ScalarComparison.physicalNorm g (F₀ (compactTangentTensorEquiv g X)) =ᵐ[_] _
    rw [h₀, ScalarComparison.physicalNorm_oneL2]
    have h := ScalarComparison.coreNormL2_ae g α
    apply h.trans
    filter_upwards with x
    have hs : metricSharp g x (asCovector α.val x).toLinearMap = X.val x := by
      rw [hα]
      apply (metricFlatMap g x).injective
      exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) (X.val x))
    change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
    rw [covectorPair, hs, hα]
    simp only [metricFlat]
    rw [compactTangentTensorEquiv_apply]
    erw [reconstructVectorField_vectorCoreToTensor]
    rfl
  have hNeq : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous hN₀.continuous
    funext S
    exact Lp.ext ((hNc S).trans (hn S).symm)
  have hLeq (z : TensorH1Compl g 1 0) :
      L z = ScalarComparison.formNorm g K hK hRic (H₁ z) := by
    apply scalarH1ToL2_injective g
    rw [hL, (ScalarComparison.formNorm_spec g K hK hRic _).1, hreal, hNeq]
  have hbound : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤
        ScalarComparison.physicalNorm g (realize (ScalarComparison.baseCore g) (H₁ a)) x := by
    rw [hreal]
    simpa only [hNeq] using hb
  obtain ⟨W, _, _, hWn, hWa, _⟩ :=
    ScalarComparison.measurable_connection_ideal_tests.{_, _, _, 0} g K hK hRic
  let uH := W (H₁ a, b)
  let w := H₁.symm uH
  have hw : H₁ w = uH := H₁.apply_symm_apply _
  have hwA : ScalarComparison.Aligned g (ScalarComparison.physicalNorm g)
      (realize (ScalarComparison.baseCore g) (H₁ a))
      (realize (ScalarComparison.baseCore g) uH) (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (ScalarComparison.formNorm g K hK hRic (H₁ a)) b ≤
        ⟪tensorCovGradL2Compl g 0 1 (ScalarComparison.hodgeToConnectionH1 g (H₁ a)),
          tensorCovGradL2Compl g 0 1 (ScalarComparison.hodgeToConnectionH1 g uH)⟫_ℝ :=
    hWa (H₁ a) b hbound
  have hwAlign := hwA.1
  rw [← hw, ScalarComparison.Aligned, hreal, hreal, F₀.inner_map_map] at hwAlign
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hNeq] using hwAlign.1
  · simpa only [hNeq] using hwAlign.2
  · rw [hLeq]
    have h := hwA.2
    rw [← hw, henergy] at h
    exact h
  · have hinv : ‖w‖ ^ 2 ≤ (1 + K) * ‖uH‖ ^ 2 := by
      have h := ScalarComparison.hodgeToConnectionH1_norm_le g K hK hRic uH
      have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [← hw, hH, F₁.norm_map, mul_pow, Real.sq_sqrt (by linarith)] at hs
      simpa only [hw] using hs
    have hfor : ‖H₁ a‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) * ‖a‖ ^ 2 := by
      have hbnd (v : TensorH1Compl g 0 1) :
          ‖ScalarComparison.connectionH1ToHodge g v‖ ≤
            Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) * ‖v‖ := by
        refine (ScalarComparison.connectionLift_dense g).induction_on v
          (isClosed_le ((ScalarComparison.connectionH1ToHodge g).continuous.norm)
            (continuous_const.mul continuous_norm)) ?_
        intro α
        change ‖ScalarComparison.connectionH1ToHodge g (ScalarComparison.connectionLift g α)‖ ≤
          Real.sqrt ((Module.finrank ℝ E : ℝ) + 2) * ‖ScalarComparison.connectionLift g α‖
        rw [ScalarComparison.connectionH1ToHodge_core]
        exact ScalarComparison.coreInclusion_norm_le_connectionLift g α
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hbnd (F₁ a)) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), F₁.norm_map] at hs
      exact hs
    have htest := hWn (H₁ a) b
    apply hinv.trans
    calc
      (1 + K) * ‖uH‖ ^ 2 ≤ (1 + K) *
          (((Module.finrank ℝ E : ℝ) + 2) *
            (3 * ‖b‖ ^ 2 + 11 * (1 + K) * ‖H₁ a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htest (by linarith)
      _ ≤ (1 + K) * ((Module.finrank ℝ E : ℝ) + 2) *
          (3 * ‖b‖ ^ 2 + 11 * (1 + K) * ((Module.finrank ℝ E : ℝ) + 2) * ‖a‖ ^ 2) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add le_rfl (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hfor
            (by positivity : 0 ≤ 11 * (1 + K)))
  · intro w' hnorm hinner
    apply H₁.injective
    apply ScalarComparison.ideal_test_unique g (H₁ a) (H₁ w') (H₁ w) b hbound
    · rw [ScalarComparison.Aligned, hreal, hreal, F₀.inner_map_map]
      simpa only [hNeq] using And.intro hnorm hinner
    · rw [hw]
      exact hwA.1

private theorem transported_tests
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) (hKR : 0 ≤ KR)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x))))
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) :
    ∃ AW : ℝ, 1 ≤ AW ∧ ∀ (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
      ∃ w : TensorH1Compl q 1 0,
        L (t, w) = b ∧
        vectorMetricFamilyMass q g hb hA t a w = scalarMetricFamilyMass q g hb t (L (t, a)) b ∧
        scalarMetricFamilyEnergy q g hb t (L (t, a)) b ≤ vectorMetricFamilyEnergy q g hb hA t a w ∧
        ‖w‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
        ∀ w', L (t, w') = b →
          vectorMetricFamilyMass q g hb hA t a w' = scalarMetricFamilyMass q g hb t (L (t, a)) b →
          w' = w := by
  let n := (Module.finrank ℝ E : ℝ) + 2
  let S := Real.sqrt (C ^ Module.finrank ℝ E) * C
  let V := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let U := V * (1 + KR) * n
  let Q := 11 * (1 + KR) * n
  let AW := |U * Q * V| + |U * 3 * S| + 1
  refine ⟨AW, by dsimp only [AW]; linarith [abs_nonneg (U * Q * V), abs_nonneg (U * 3 * S)], ?_⟩
  intro t a b hab
  let T := scalarH1MetricEquiv q (g t) (hb t t.property)
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let Lt := fun a => T (L (t, F.symm a))
  have hLt (a : TensorH1Compl (g t) 1 0) :
      scalarH1ToL2 (g t) (Lt a) = N t (TensorH1ComplToTensorL2 (g t) 1 0 a) := by
    have h := hL t (F.symm a)
    change scalarH1ToL2 (g t) (Lt a) = N t (TensorH1ComplToTensorL2 (g t) 1 0 (F (F.symm a))) at h
    simpa only [F.apply_symm_apply] using h
  have hac : (riemannianVolumeMeasure I M (g t)).AbsolutelyContinuous
      (riemannianVolumeMeasure I M q) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q (g t)
      (zero_lt_one.trans_le (hb t t.property).1)
        (fun x v => ((hb t t.property).2 x (mem_univ x) v).2))
  have hab' : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
      0 ≤ scalarH1ToL2 (g t) (T b) x ∧
        scalarH1ToL2 (g t) (T b) x ≤ N t (TensorH1ComplToTensorL2 (g t) 1 0 (F a)) x := by
    rw [← hL t a]
    filter_upwards [hac.ae_le hab, (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2,
      (scalarH1MetricEquiv_ae q (g t) (hb t t.property) (L (t, a))).2] with x hx hb' hla
    change 0 ≤ scalarH1ToL2 (g t) (T b) x ∧
      scalarH1ToL2 (g t) (T b) x ≤ scalarH1ToL2 (g t) (T (L (t, a))) x
    rw [hb', hla]
    exact hx
  obtain ⟨w, hn, hm, he, hnorm, huniq⟩ :=
    slice_tests (g t) hKR (hR t t.property) (N t) (hN t).1 (hN t).2 Lt hLt (F a) (T b) hab'
  let z := F.symm w
  have hz : F z = w := F.apply_symm_apply _
  have hlen : L (t, z) = b := by
    apply T.injective
    apply scalarH1ToL2_injective (g t)
    rw [hL t z, hz]
    exact hn
  have hmass : vectorMetricFamilyMass q g hb hA t a z =
      scalarMetricFamilyMass q g hb t (L (t, a)) b := by
    change ⟪TensorH1ComplToTensorL2 (g t) 1 0 (F a),
      TensorH1ComplToTensorL2 (g t) 1 0 (F z)⟫_ℝ =
      ⟪scalarH1ToL2 (g t) (T (L (t, a))), scalarH1ToL2 (g t) (T b)⟫_ℝ
    rw [hz, hL]
    exact hm
  refine ⟨z, hlen, hmass, ?_, ?_, ?_⟩
  · change scalarMinimalEnergy (g t) (T (L (t, a))) (T b) ≤ vectorH1Energy (g t) (F a) (F z)
    rw [hz]
    simpa only [Lt, F.symm_apply_apply] using he
  · have hC : 0 ≤ C := zero_le_one.trans (hb t t.property).1
    have hS : 0 ≤ S := by dsimp only [S]; positivity
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    have hU : 0 ≤ U := by dsimp only [U, n]; positivity
    have hQ : 0 ≤ Q := by dsimp only [Q, n]; positivity
    have hv := (vectorH1MetricEquiv_norm_sq_le q (g t) (hb t t.property) (hA t t.property)).2 w
    have ha := (vectorH1MetricEquiv_norm_sq_le q (g t) (hb t t.property) (hA t t.property)).1 a
    have hbs := (scalarH1MetricEquiv_norm_sq_le q (g t) (hb t t.property)).1 b
    change ‖z‖ ^ 2 ≤ V * ‖w‖ ^ 2 at hv
    change ‖F a‖ ^ 2 ≤ V * ‖a‖ ^ 2 at ha
    change ‖T b‖ ^ 2 ≤ S * ‖b‖ ^ 2 at hbs
    have hw : ‖z‖ ^ 2 ≤ U * (3 * (S * ‖b‖ ^ 2) + Q * (V * ‖a‖ ^ 2)) := by
      apply hv.trans
      have hh := mul_le_mul_of_nonneg_left hnorm hV
      change V * ‖w‖ ^ 2 ≤ V * ((1 + KR) * n * (3 * ‖T b‖ ^ 2 + Q * ‖F a‖ ^ 2)) at hh
      apply hh.trans
      rw [← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hU
      exact add_le_add (mul_le_mul_of_nonneg_left hbs (by norm_num))
        (mul_le_mul_of_nonneg_left ha hQ)
    have hca : U * Q * V ≤ AW := by
      dsimp only [AW]
      linarith [le_abs_self (U * Q * V), abs_nonneg (U * 3 * S)]
    have hcb : U * 3 * S ≤ AW := by
      dsimp only [AW]
      linarith [le_abs_self (U * 3 * S), abs_nonneg (U * Q * V)]
    calc
      ‖z‖ ^ 2 ≤ U * (3 * (S * ‖b‖ ^ 2) + Q * (V * ‖a‖ ^ 2)) := hw
      _ = (U * Q * V) * ‖a‖ ^ 2 + (U * 3 * S) * ‖b‖ ^ 2 := by ring
      _ ≤ AW * ‖a‖ ^ 2 + AW * ‖b‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hca (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hcb (sq_nonneg _))
      _ = AW * (‖a‖ ^ 2 + ‖b‖ ^ 2) := (mul_add _ _ _).symm
  · intro z' hz' hm'
    apply F.injective
    rw [hz]
    apply huniq
    · rw [← hL t z', hz']
    · change ⟪TensorH1ComplToTensorL2 (g t) 1 0 (F a),
        TensorH1ComplToTensorL2 (g t) 1 0 (F z')⟫_ℝ =
        ⟪scalarH1ToL2 (g t) (T (L (t, a))), scalarH1ToL2 (g t) (T b)⟫_ℝ at hm'
      rw [hL t a] at hm'
      exact hm'

private lemma mass_l2_eq (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a b : TensorH1Compl g₀ 0 0) :
    scalarMetricFamilyMass g₀ g hb t a b =
      scalarL2MetricFamilyMass g₀ g hb t (scalarH1ToL2 g₀ a) (scalarH1ToL2 g₀ b) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t _ _).2]
  change ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) b)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) b).2] with x ha hb'
  simp only [Real.inner_apply,ha,hb']

private theorem moving_alignment_selection
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hK : IsCompact K) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p)))
    (hMc : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyMass q g hb hA p.1 p.2.1 p.2.2))
    (htests : ∀ (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
      ∃ w : TensorH1Compl q 1 0,
        L (t, w) = b ∧
        vectorMetricFamilyMass q g hb hA t a w = scalarMetricFamilyMass q g hb t (L (t, a)) b ∧
        ∀ w', L (t, w') = b →
          vectorMetricFamilyMass q g hb hA t a w' = scalarMetricFamilyMass q g hb t (L (t, a)) b →
          w' = w) :
    ∃ W : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0,
      @Measurable _ _ (borel _) (borel _) W ∧
      (∀ t a b, (¬ ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
        W (t, (a, b)) = 0) ∧
      (∀ t a b, (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
        L (t, W (t, (a, b))) = b ∧
        vectorMetricFamilyMass q g hb hA t a (W (t, (a, b))) =
          scalarMetricFamilyMass q g hb t (L (t, a)) b) := by
  classical
  let : CompleteSpace K := hK.isClosed.isComplete.completeSpace_coe
  let X := K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0)
  let allowed : X → Prop := fun p =>
    (0 : Lp ℝ 2 (riemannianVolumeMeasure I M q)) ≤ scalarH1ToL2 q p.2.2 ∧
      scalarH1ToL2 q p.2.2 ≤ scalarH1ToL2 q (L (p.1, p.2.1))
  have haiff (p : X) : allowed p ↔ (∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ scalarH1ToL2 q p.2.2 x ∧
        scalarH1ToL2 q p.2.2 x ≤ scalarH1ToL2 q (L (p.1, p.2.1)) x) := by
    dsimp only [allowed]
    rw [← Lp.coeFn_nonneg, ← Lp.coeFn_le]
    exact eventually_and.symm
  let R : X → TensorH1Compl q 1 0 → Prop := fun p w => allowed p ∧
    scalarH1ToL2 q (L (p.1, w)) = scalarH1ToL2 q p.2.2 ∧
    vectorMetricFamilyMass q g hb hA p.1 p.2.1 w =
      scalarL2MetricFamilyMass q g hb p.1 (scalarH1ToL2 q (L (p.1, p.2.1)))
        (scalarH1ToL2 q p.2.2)
  have hRiff (p : X) (w : TensorH1Compl q 1 0) : R p w ↔ allowed p ∧
      L (p.1, w) = p.2.2 ∧ vectorMetricFamilyMass q g hb hA p.1 p.2.1 w =
        scalarMetricFamilyMass q g hb p.1 (L (p.1, p.2.1)) p.2.2 := by
    dsimp only [R]
    rw [(scalarH1ToL2_injective q).eq_iff, mass_l2_eq q g hb]
  have hRc : IsClosed {p : X × TensorH1Compl q 1 0 | R p.1 p.2} :=
    alignment_graph_closed (scalarH1ToL2 q) (fun p => scalarH1ToL2 q (L p))
      (fun p => vectorMetricFamilyMass q g hb hA p.1 p.2.1 p.2.2)
      (fun p => scalarL2MetricFamilyMass q g hb p.1 p.2.1 p.2.2)
      (scalarH1ToL2 q).continuous hLc hMc
      (scalarL2MetricFamilyMass_continuous q g hb hg hKD)
  have hRu (p : X) (y z : TensorH1Compl q 1 0) (hy : R p y) (hz : R p z) : y = z := by
    obtain ⟨hay, hly, hmy⟩ := (hRiff p y).mp hy
    obtain ⟨_, hlz, hmz⟩ := (hRiff p z).mp hz
    obtain ⟨w, _, _, hu⟩ := htests p.1 p.2.1 p.2.2 ((haiff p).mp hay)
    exact (hu y hly hmy).trans (hu z hlz hmz).symm
  obtain ⟨W, hm, hw, hz⟩ := closed_graph_choice R hRc hRu
  refine ⟨W, hm, ?_, ?_⟩
  · intro t a b hab
    apply hz (t, (a, b))
    rintro ⟨w, hw⟩
    have hallowed : allowed (t, (a, b)) := hw.1
    exact hab ((haiff (t, (a, b))).mp hallowed)
  · intro t a b hab
    obtain ⟨w, hl, hmass, _⟩ := htests t a b hab
    have heq := hw (t, (a, b)) w ((hRiff _ w).mpr ⟨(haiff _).mpr hab, hl, hmass⟩)
    rw [heq]
    exact ⟨hl, hmass⟩

private theorem moving_selection
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hK : IsCompact K) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p)))
    (hMc : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyMass q g hb hA p.1 p.2.1 p.2.2))
    {AW : ℝ} (hAW : 1 ≤ AW)
    (htests : ∀ (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
      ∃ w : TensorH1Compl q 1 0,
        L (t, w) = b ∧
        vectorMetricFamilyMass q g hb hA t a w = scalarMetricFamilyMass q g hb t (L (t, a)) b ∧
        scalarMetricFamilyEnergy q g hb t (L (t, a)) b ≤ vectorMetricFamilyEnergy q g hb hA t a w ∧
        ‖w‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
        ∀ w', L (t, w') = b →
          vectorMetricFamilyMass q g hb hA t a w' = scalarMetricFamilyMass q g hb t (L (t, a)) b →
          w' = w) :
    ∃ W : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0,
      @Measurable _ _ (borel _) (borel _) W ∧
      (∀ t a b, ‖W (t, (a, b))‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ∧
      (∀ t a b, (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
        L (t, W (t, (a, b))) = b ∧
        vectorMetricFamilyMass q g hb hA t a (W (t, (a, b))) =
          scalarMetricFamilyMass q g hb t (L (t, a)) b ∧
        scalarMetricFamilyEnergy q g hb t (L (t, a)) b ≤
          vectorMetricFamilyEnergy q g hb hA t a (W (t, (a, b)))) := by
  classical
  obtain ⟨W, hm, hz, ha⟩ := moving_alignment_selection q g hg hK hKD hb hA L hLc hMc
    (fun t a b hab => by
      obtain ⟨w, hl, hm, _, _, hu⟩ := htests t a b hab
      exact ⟨w, hl, hm, hu⟩)
  have hchosen (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0)
      (hab : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) :
      scalarMetricFamilyEnergy q g hb t (L (t, a)) b ≤
        vectorMetricFamilyEnergy q g hb hA t a (W (t, (a, b))) ∧
      ‖W (t, (a, b))‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    obtain ⟨w, _, _, he, hn, hu⟩ := htests t a b hab
    have hw := ha t a b hab
    have heq := hu (W (t, (a, b))) hw.1 hw.2
    rw [heq]
    exact ⟨he, hn⟩
  refine ⟨W, hm, ?_, ?_⟩
  · intro t a b
    by_cases hab : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x
    · exact (hchosen t a b hab).2
    · rw [hz t a b hab, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (zero_le_one.trans hAW) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro t a b hab
    exact ⟨(ha t a b hab).1, (ha t a b hab).2, (hchosen t a b hab).1⟩

/-- Joint native radial tests preserve actual moving mass and sharp connection energy. -/
theorem exists_moving_vector_ideal_tests
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B KR KS : ℝ}
    (hg : MetricFamilySmoothOn D g) (hK : IsCompact K) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS) :
    ∃ AL AW : ℝ, 1 ≤ AL ∧ 1 ≤ AW ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (W : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        @Measurable _ _ (borel _) (borel _) W ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) ∧
          ‖L (t, a)‖ ≤ AL * ‖a‖) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
          ‖W (t, (a, b))‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q,
            0 ≤ scalarH1ToL2 q b x ∧ scalarH1ToL2 q b x ≤ scalarH1ToL2 q (L (t, a)) x) →
          L (t, W (t, (a, b))) = b ∧
          vectorMetricFamilyMass q g hb hA t a (W (t, (a, b))) =
            scalarMetricFamilyMass q g hb t (L (t, a)) b ∧
          scalarMetricFamilyEnergy q g hb t (L (t, a)) b ≤
            vectorMetricFamilyEnergy q g hb hA t a (W (t, (a, b)))) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
          ∀ (u : Ω → TensorH1Compl q 1 0) (b : Ω → TensorH1Compl q 0 0),
            MemLp u 2 μ → MemLp b 2 μ →
            MemLp (fun r => L (τ r, u r)) 2 μ ∧
            MemLp (fun r => W (τ r, (u r, b r))) 2 μ ∧
            (∫ r, ‖W (τ r, (u r, b r))‖ ^ 2 ∂μ) ≤
              AW * ((∫ r, ‖u r‖ ^ 2 ∂μ) + ∫ r, ‖b r‖ ^ 2 ∂μ) ∧
            Integrable (fun r => scalarMetricFamilyEnergy q g hb (τ r) (L (τ r, u r)) (b r)) μ ∧
            Integrable (fun r => vectorMetricFamilyEnergy q g hb hA (τ r)
              (u r) (W (τ r, (u r, b r)))) μ ∧
            ((∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
              0 ≤ scalarH1ToL2 q (b r) x ∧
                scalarH1ToL2 q (b r) x ≤ scalarH1ToL2 q (L (τ r, u r)) x) →
              (∫ r, scalarMetricFamilyEnergy q g hb (τ r) (L (τ r, u r)) (b r) ∂μ) ≤
                ∫ r, vectorMetricFamilyEnergy q g hb hA (τ r) (u r)
                  (W (τ r, (u r, b r))) ∂μ) := by
  classical
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  obtain ⟨AL, hAL, N, L, hN, hLc, hLm, hL, _⟩ :=
    exists_moving_vector_h1_length.{_, _, _, 0} q g hg hKD hb hA
  obtain ⟨AW, hAW, htests⟩ := transported_tests q g hb hA hKR hR N hN L
    (fun t a => (hL t a).1)
  obtain ⟨hMc, hEc, _⟩ := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hKD hKR hKS
  obtain ⟨W, hWm, hWn, hWa⟩ := moving_selection q g hg hK hKD hb hA L hLc hMc hAW htests
  refine ⟨AL, AW, hAL, hAW, N, L, W, hN, hLc, hLm, hWm,
    fun t a => ⟨(hL t a).1, (hL t a).2.1⟩, hWn, hWa, ?_⟩
  intro Ω _ μ τ hτ u b hu hb'
  have hLm' : Measurable L := hLm.mono OpensMeasurableSpace.borel_le le_rfl
  have hWm' : Measurable W := hWm.mono OpensMeasurableSpace.borel_le le_rfl
  have hLl : MemLp (fun r => L (τ r, u r)) 2 μ := by
    have hm : AEStronglyMeasurable (fun r => L (τ r, u r)) μ :=
      (hLm'.comp_aemeasurable
        (hτ.aemeasurable.prodMk hu.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    exact (hu.norm.const_mul AL).mono' hm (ae_of_all _ fun r => (hL (τ r) (u r)).2.1)
  have hWms : AEStronglyMeasurable (fun r => W (τ r, (u r, b r))) μ :=
    (hWm'.comp_aemeasurable
      (hτ.aemeasurable.prodMk
        (hu.aestronglyMeasurable.aemeasurable.prodMk
          hb'.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hbi := (memLp_two_iff_integrable_sq_norm hb'.aestronglyMeasurable).mp hb'
  have hBi := (hui.add hbi).const_mul AW
  have hWi : Integrable (fun r => ‖W (τ r, (u r, b r))‖ ^ 2) μ :=
    hBi.mono' (hWms.norm.pow 2) (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hWn (τ r) (u r) (b r))
  have hWl := (memLp_two_iff_integrable_sq_norm hWms).mpr hWi
  have hsi : Integrable (fun r => scalarMetricFamilyEnergy q g hb (τ r) (L (τ r, u r)) (b r)) μ :=
    integrable_moving_form μ (fun p => scalarMetricFamilyEnergy q g hb p.1 p.2.1 p.2.2)
      (scalarMetricFamilyForms_continuous q hg hKD hb).2
      (Real.sqrt (C ^ Module.finrank ℝ E) * C)
      (fun t a b => (scalarMetricFamilyForms_bound q g hb t a b).2)
      τ hτ (fun r => L (τ r, u r)) b hLl hb'
  obtain ⟨A, _, hAb⟩ := vectorMetricFamilyForms_bound q g hb hA hR hSc hKR hKS
  have hvi : Integrable (fun r => vectorMetricFamilyEnergy q g hb hA (τ r) (u r)
      (W (τ r, (u r, b r)))) μ :=
    integrable_moving_form μ (fun p => vectorMetricFamilyEnergy q g hb hA p.1 p.2.1 p.2.2)
      hEc A (fun t a w => (hAb t a w).2.1)
      τ hτ u (fun r => W (τ r, (u r, b r))) hu hWl
  refine ⟨hLl, hWl, ?_, hsi, hvi, ?_⟩
  · have hi := integral_mono hWi hBi fun r => hWn (τ r) (u r) (b r)
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add hui hbi] at hi
    exact hi
  · intro hab
    apply integral_mono_ae hsi hvi
    filter_upwards [hab] with r hr
    exact (hWa (τ r) (u r) (b r) hr).2.2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
