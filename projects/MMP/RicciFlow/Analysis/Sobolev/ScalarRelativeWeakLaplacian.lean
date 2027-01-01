/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacianLocality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Native relative weak Laplacians

Physical energy and gradient transport for the existing open-domain isometry.
The ambient weak equation is local to the open set; extension does not assert a
boundary-free global ambient equation. Graph topology is relative native H¹ × L².
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private abbrev openSigma (U : TopologicalSpace.Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I U.isOpen)

private lemma ae_open_of_ae (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {P : M → Prop} (h : ∀ᵐ x ∂riemannianVolumeMeasure I M g, P x) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ᵐ x : U ∂riemannianVolumeMeasure I U (g.restrictOpen U), P x := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  have he : MeasurableEmbedding (Subtype.val : U → M) := U.isOpenEmbedding'.measurableEmbedding
  apply he.ae_map_iff.mp
  rw [map_riemannianVolumeMeasure_restrictOpen g U]
  exact ae_restrict_of_ae h

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_limit_unique (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (z : ℕ → TangentSpace I x)
    (hv : Tendsto (fun n => Real.sqrt (g.inner x (z n - v) (z n - v))) atTop (𝓝 0))
    (hw : Tendsto (fun n => Real.sqrt (g.inner x (z n - w) (z n - w))) atTop (𝓝 0)) :
    v = w := by
  have hb (n : ℕ) : Real.sqrt (g.inner x (v - w) (v - w)) ≤
      Real.sqrt (g.inner x (z n - v) (z n - v)) +
        Real.sqrt (g.inner x (z n - w) (z n - w)) := by
    have ht := sqrt_inner_add_le g x (v - z n) (z n - w)
    rw [sub_add_sub_cancel] at ht
    have hn : g.inner x (v - z n) (v - z n) = g.inner x (z n - v) (z n - v) := by
      rw [← neg_sub (z n) v]
      simp only [map_neg, neg_apply, neg_neg]
    rwa [hn] at ht
  have hle : Real.sqrt (g.inner x (v - w) (v - w)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hv.add hw)
      (Eventually.of_forall hb)
  by_contra hne
  have hp := Real.sqrt_pos.mpr (g.pos x (v - w) (sub_ne_zero.mpr hne))
  linarith

private lemma ae_subseq_of_norm_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℕ → X → ℝ) (h : Tendsto (fun n => eLpNorm (q n) 2 μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => q (k n) x) atTop (𝓝 0) := by
  have ht : TendstoInMeasure μ q atTop (0 : X → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simpa only [sub_zero] using h)
  exact ht.exists_seq_tendsto_ae

-- This is only the existing compact scalar zero-extension used for a core sequence.
private def extendedCore (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (S : SmoothCcTensorH1 (g.restrictOpen U) 0 0) : SmoothCcTensorH1 g 0 0 :=
  let u := TensorRSField.scalar0 S.toCcTensor.toSection
  let hz := zeroExtend_compactTest g U u (TensorRSField.scalar0_smooth _)
    (SmoothCcTensor.scalar0_hasCompactSupport _ _)
  ⟨SmoothCcTensor.ofScalar g ((Subtype.val : U → M).extend u 0) hz.1 hz.2.1⟩

private lemma extendedCore_image (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ S : SmoothCcTensorH1 (g.restrictOpen U) 0 0,
      smoothToTensorH1Compl g 0 0 (extendedCore g U S) = scalarOpenH1Isometry g U
        (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro S
  have h := scalarOpenH1Isometry_ofScalar g U (TensorRSField.scalar0 S.toCcTensor.toSection)
    (TensorRSField.scalar0_smooth _) (SmoothCcTensor.scalar0_hasCompactSupport _ _)
  rw [← SmoothCcTensorH1.eq_ofScalar_scalar0 (g.restrictOpen U) S] at h
  exact h.symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma extendedCore_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (S : SmoothCcTensorH1 (g.restrictOpen U) 0 0) (x : U) :
    gradFun g (TensorRSField.scalar0 (extendedCore g U S).toCcTensor.toSection) (x : M) =
      gradFun (g.restrictOpen U) (TensorRSField.scalar0 S.toCcTensor.toSection) x := by
  have hz := (zeroExtend_compactTest g U (TensorRSField.scalar0 S.toCcTensor.toSection)
    (TensorRSField.scalar0_smooth _) (SmoothCcTensor.scalar0_hasCompactSupport _ _)).2.2.2.2.2.1 x
  rw [mfderiv_subtype_val_apply] at hz
  simpa only [extendedCore, SmoothCcTensor.scalar0_ofScalar] using hz.symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The actual derivative of the open inclusion preserves the inherited metric. -/
theorem scalarOpen_inclusion_inner (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) (v w : TangentSpace I x) :
    g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x v)
      (mfderiv I I (Subtype.val : U → M) x w) = (g.restrictOpen U).inner x v w := by
  simp only [mfderiv_subtype_val_apply]
  rfl

/-- Restriction of the extended native gradient is the actual open-manifold gradient
through the derivative of inclusion. The proof uses metric core convergence on both sides. -/
theorem scalarOpenH1Isometry_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      ∀ᵐ x : U ∂riemannianVolumeMeasure I U (g.restrictOpen U),
        mfderiv I I (Subtype.val : U → M) x (scalarGlobalGradient (g.restrictOpen U) a x) =
          scalarGlobalGradient g (scalarOpenH1Isometry g U a) (x : M) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a
  obtain ⟨S, hS, hU⟩ := exists_core_sequence_scalarGlobalGradient_tendsto (g.restrictOpen U) a
  let T := fun n => extendedCore g U (S n)
  have hT : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (T n)) atTop
      (𝓝 (scalarOpenH1Isometry g U a)) := by
    simp only [T, extendedCore_image]
    exact (scalarOpenH1Isometry g U).continuous.continuousAt.tendsto.comp hS
  have hM := scalarGlobalGradient_core_tendsto g (scalarOpenH1Isometry g U a) T hT
  obtain ⟨k, hk, hka⟩ := ae_subseq_of_norm_zero (riemannianVolumeMeasure I M g) _ hM.2.2.1
  obtain ⟨l, hl, hla⟩ := ae_subseq_of_norm_zero
    (riemannianVolumeMeasure I U (g.restrictOpen U)) _ (hU.2.2.1.comp hk.tendsto_atTop)
  filter_upwards [ae_open_of_ae g U hka, hla] with x hx hy
  rw [mfderiv_subtype_val_apply]
  apply metric_limit_unique g (x : M) _ _
    (fun n => gradFun (g.restrictOpen U)
      (TensorRSField.scalar0 (S (k (l n))).toCcTensor.toSection) x)
  · exact hy
  · simpa only [Function.comp_def, T, extendedCore_gradient] using hx.comp hl.tendsto_atTop

/-- Outside the open domain, the actual extended gradient vanishes almost everywhere. -/
theorem scalarOpenH1Isometry_gradient_zero_off (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U →
        scalarGlobalGradient g (scalarOpenH1Isometry g U a) x = 0 := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a
  filter_upwards [scalarOpenH1Isometry_zero_off g U a,
    scalarGlobalGradient_eq_zero_on_zero g (scalarOpenH1Isometry g U a)] with x hx hg hnot
  exact hg (hx hnot)

/-- The existing H¹ and scalar L² isometries preserve the native energy. -/
theorem scalarOpenH1Isometry_energy (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a b : TensorH1Compl (g.restrictOpen U) 0 0,
      scalarMinimalEnergy g (scalarOpenH1Isometry g U a) (scalarOpenH1Isometry g U b) =
        scalarMinimalEnergy (g.restrictOpen U) a b := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a b
  have hs (v : TensorH1Compl (g.restrictOpen U) 0 0) :
      scalarH1ToL2 g (scalarOpenH1Isometry g U v) =
        scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) v) :=
    scalarOpenH1Isometry_scalar g U v
  change ⟪scalarOpenH1Isometry g U a, scalarOpenH1Isometry g U b⟫_ℝ -
    ⟪scalarH1ToL2 g (scalarOpenH1Isometry g U a),
      scalarH1ToL2 g (scalarOpenH1Isometry g U b)⟫_ℝ =
    ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 (g.restrictOpen U) a, scalarH1ToL2 (g.restrictOpen U) b⟫_ℝ
  rw [(scalarOpenH1Isometry g U).inner_map_map, hs a, hs b,
    (scalarOpenL2Isometry g U).inner_map_map]

/-- Energy transport is equality of the actual integrable physical gradient pairings. -/
theorem scalarOpenH1Isometry_gradient_integral (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a b : TensorH1Compl (g.restrictOpen U) 0 0,
      Integrable (fun x => g.inner x (scalarGlobalGradient g (scalarOpenH1Isometry g U a) x)
        (scalarGlobalGradient g (scalarOpenH1Isometry g U b) x)) (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => (g.restrictOpen U).inner x (scalarGlobalGradient (g.restrictOpen U) a x)
        (scalarGlobalGradient (g.restrictOpen U) b x))
        (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
      (∫ x, g.inner x (scalarGlobalGradient g (scalarOpenH1Isometry g U a) x)
        (scalarGlobalGradient g (scalarOpenH1Isometry g U b) x) ∂riemannianVolumeMeasure I M g) =
      ∫ x, (g.restrictOpen U).inner x (scalarGlobalGradient (g.restrictOpen U) a x)
        (scalarGlobalGradient (g.restrictOpen U) b x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a b
  obtain ⟨hM, eM⟩ := scalarMinimalEnergy_eq_integral_globalGradient g
    (scalarOpenH1Isometry g U a) (scalarOpenH1Isometry g U b)
  obtain ⟨hU, eU⟩ := scalarMinimalEnergy_eq_integral_globalGradient (g.restrictOpen U) a b
  exact ⟨hM, hU, eM.symm.trans ((scalarOpenH1Isometry_energy g U a b).trans eU)⟩

/-- The relative weak Laplacian is the literal all-relative-test energy equation. -/
def HasScalarRelativeWeakLaplacian (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    scalarRelativeFormDomain g (U : Set M) →
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) → Prop :=
  letI : SigmaCompactSpace U := openSigma (I := I) U
  fun A f => ∀ B : scalarRelativeFormDomain g (U : Set M),
    scalarMinimalEnergy g (A : TensorH1Compl g 0 0) (B : TensorH1Compl g 0 0) =
      -⟪f, scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B)⟫_ℝ

private lemma relative_image (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ A : scalarRelativeFormDomain g (U : Set M),
      scalarOpenH1Isometry g U ((scalarOpenH1Equiv g U).symm A) = (A : TensorH1Compl g 0 0) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A
  rw [← scalarOpenH1Equiv_coe, (scalarOpenH1Equiv g U).apply_symm_apply]

private lemma relative_energy (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ A B : scalarRelativeFormDomain g (U : Set M),
      scalarMinimalEnergy g (A : TensorH1Compl g 0 0) (B : TensorH1Compl g 0 0) =
        scalarMinimalEnergy (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A)
          ((scalarOpenH1Equiv g U).symm B) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A B
  rw [← relative_image g U A, ← relative_image g U B, scalarOpenH1Isometry_energy]

/-- The relative equation is exactly the native open-manifold weak equation. -/
theorem hasScalarRelativeWeakLaplacian_iff_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A : scalarRelativeFormDomain g (U : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f ↔
        HasScalarWeakLaplacian (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A) f := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A f
  rw [hasScalarWeakLaplacian_iff_energy]
  constructor
  · intro h b
    have hb := h (scalarOpenH1Equiv g U b)
    rwa [relative_energy, (scalarOpenH1Equiv g U).symm_apply_apply] at hb
  · intro h B
    rw [relative_energy]
    exact h _

private lemma relative_scalar (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ B : scalarRelativeFormDomain g (U : Set M),
      scalarH1ToL2 g (B : TensorH1Compl g 0 0) = scalarOpenL2Isometry g U
        (scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro B
  rw [← relative_image g U B]
  exact scalarOpenH1Isometry_scalar g U _

private lemma core_pair (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    scalarMinimalEnergy g a (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩) =
      ∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g := by
  rw [(scalarMinimalEnergy_eq_integral_globalGradient g a _).2]
  apply integral_congr_ae
  have hg := scalarGlobalGradient_apply_core g
    (⟨SmoothCcTensor.ofScalar g φ hφ hc⟩ : SmoothCcTensorH1 g 0 0)
  simp only [SmoothCcTensor.scalar0_ofScalar] at hg
  filter_upwards [hg] with x hx
  rw [hx]

private lemma core_inner (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ⟪f, scalarH1ToL2 g
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩)⟫_ℝ =
      ∫ x, f x * φ x ∂riemannianVolumeMeasure I M g := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  simp only [L2.inner_def, Real.inner_apply, SmoothCcTensor.scalar0_ofScalar]
  apply integral_congr_ae
  have hr := (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g φ hφ hc) 2).coeFn_toLp
  simp only [SmoothCcTensor.scalar0_ofScalar] at hr
  filter_upwards [hr] with x hx
  rw [hx]

private lemma local_iff_relative_energy (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacianOn g D a f ↔
      ∀ B : scalarRelativeFormDomain g D,
        scalarMinimalEnergy g a (B : TensorH1Compl g 0 0) = -⟪f, scalarH1ToL2 g B⟫_ℝ := by
  constructor
  · intro h B
    have hB : (B : TensorH1Compl g 0 0) ∈ closure (scalarCompactCore g D) := by
      rw [← scalarRelativeFormDomain_coe]
      exact B.property
    apply closure_minimal (s := scalarCompactCore g D) (t :=
      {b | scalarMinimalEnergy g a b = -⟪f, scalarH1ToL2 g b⟫_ℝ}) ?_ ?_ hB
    · rintro b ⟨φ, hφ, hc, hD, rfl⟩
      change scalarMinimalEnergy g a _ = _
      rw [core_pair, core_inner]
      exact h φ hφ hc hD
    · exact isClosed_eq (scalarMinimalEnergy g a).continuous
        (continuous_const.inner (scalarH1ToL2 g).continuous).neg
  · intro h φ hφ hc hD
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩
    have hb : b ∈ scalarRelativeFormDomain g D := by
      rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe]
      exact subset_closure ⟨φ, hφ, hc, hD, rfl⟩
    have he := h ⟨b, hb⟩
    change scalarMinimalEnergy g a b = -⟪f, scalarH1ToL2 g b⟫_ℝ at he
    rwa [core_pair, core_inner] at he

/-- Zero extension identifies the relative equation with the existing ambient local
weak equation. No equation against tests meeting the boundary is inferred. -/
theorem hasScalarRelativeWeakLaplacian_iff_local (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A : scalarRelativeFormDomain g (U : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f ↔
        HasScalarWeakLaplacianOn g (U : Set M) (A : TensorH1Compl g 0 0)
          (scalarOpenL2Isometry g U f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A f
  rw [local_iff_relative_energy]
  unfold HasScalarRelativeWeakLaplacian
  apply forall_congr'
  intro B
  rw [relative_scalar, (scalarOpenL2Isometry g U).inner_map_map]

/-- Zero is a relative weak-Laplacian pair. -/
theorem hasScalarRelativeWeakLaplacian_zero (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) : HasScalarRelativeWeakLaplacian g U 0 0 := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  rw [hasScalarRelativeWeakLaplacian_iff_open]
  simpa only [map_zero] using hasScalarWeakLaplacian_zero (g.restrictOpen U)

/-- The relative relation respects real linear combinations on its actual native carriers. -/
theorem hasScalarRelativeWeakLaplacian_linear_combination (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A B : scalarRelativeFormDomain g (U : Set M))
      (f h : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) (r s : ℝ),
      HasScalarRelativeWeakLaplacian g U A f → HasScalarRelativeWeakLaplacian g U B h →
      HasScalarRelativeWeakLaplacian g U (r • A + s • B) (r • f + s • h) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A B f h r s hA hB
  rw [hasScalarRelativeWeakLaplacian_iff_open] at hA hB ⊢
  simpa only [map_add, map_smul] using hasScalarWeakLaplacian_linear_combination
    (g.restrictOpen U) _ _ f h r s hA hB

/-- The native open L² tests make the relative right-hand side unique. -/
theorem hasScalarRelativeWeakLaplacian_unique (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A : scalarRelativeFormDomain g (U : Set M))
      (f h : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f → HasScalarRelativeWeakLaplacian g U A h → f = h := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A f h hf hh
  exact hasScalarWeakLaplacian_unique (g.restrictOpen U) _ f h
    ((hasScalarRelativeWeakLaplacian_iff_open g U A f).mp hf)
    ((hasScalarRelativeWeakLaplacian_iff_open g U A h).mp hh)

/-- Relative graph pairs have symmetric physical scalar L² pairings. -/
theorem hasScalarRelativeWeakLaplacian_symm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A B : scalarRelativeFormDomain g (U : Set M))
      (f h : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f → HasScalarRelativeWeakLaplacian g U B h →
      ⟪f, scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B)⟫_ℝ =
        ⟪scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A), h⟫_ℝ := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A B f h hA hB
  exact hasScalarWeakLaplacian_symm (g.restrictOpen U) _ _ f h
    ((hasScalarRelativeWeakLaplacian_iff_open g U A f).mp hA)
    ((hasScalarRelativeWeakLaplacian_iff_open g U B h).mp hB)

/-- The plus-div-grad relative generator has nonpositive self-pairing. -/
theorem hasScalarRelativeWeakLaplacian_nonpos (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A : scalarRelativeFormDomain g (U : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f →
      ⟪f, scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A)⟫_ℝ =
        -scalarMinimalEnergy g (A : TensorH1Compl g 0 0) (A : TensorH1Compl g 0 0) ∧
      ⟪f, scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A)⟫_ℝ ≤ 0 := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A f h
  have he := h A
  have hn := scalarMinimalEnergy_nonneg g (A : TensorH1Compl g 0 0)
  constructor <;> linarith

/-- The relative weak-Laplacian linear graph in the native relative H¹ × open L² product. -/
def scalarRelativeWeakLaplacianGraph (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    Submodule ℝ (scalarRelativeFormDomain g (U : Set M) ×
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :=
  letI : SigmaCompactSpace U := openSigma (I := I) U
  { carrier := {p | HasScalarRelativeWeakLaplacian g U p.1 p.2}
    zero_mem' := hasScalarRelativeWeakLaplacian_zero g U
    add_mem' := by
      intro p q hp hq
      change HasScalarRelativeWeakLaplacian g U (p.1 + q.1) (p.2 + q.2)
      simpa only [one_smul] using
        hasScalarRelativeWeakLaplacian_linear_combination g U p.1 q.1 p.2 q.2 1 1 hp hq
    smul_mem' := by
      intro r p hp
      change HasScalarRelativeWeakLaplacian g U (r • p.1) (r • p.2)
      simpa only [zero_smul, add_zero] using
        hasScalarRelativeWeakLaplacian_linear_combination g U p.1 0 p.2 0 r 0 hp
          (hasScalarRelativeWeakLaplacian_zero g U) }

/-- Graph membership is exactly the literal relative energy relation. -/
theorem mem_scalarRelativeWeakLaplacianGraph (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ A f, (A, f) ∈ scalarRelativeWeakLaplacianGraph g U ↔
      HasScalarRelativeWeakLaplacian g U A f := by
  intro A f
  rfl

/-- The graph is closed in the actual relative H¹ × open L² topology. -/
theorem isClosed_scalarRelativeWeakLaplacianGraph (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    IsClosed (scalarRelativeWeakLaplacianGraph g U :
      Set (scalarRelativeFormDomain g (U : Set M) ×
        Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  change IsClosed {p : scalarRelativeFormDomain g (U : Set M) ×
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) |
    HasScalarRelativeWeakLaplacian g U p.1 p.2}
  simp_rw [hasScalarRelativeWeakLaplacian_iff_open]
  exact (isClosed_scalarWeakLaplacianGraph (g.restrictOpen U)).preimage
    (((scalarOpenH1Equiv g U).symm.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Whole sequences converging in relative H¹ and open L² retain the equation. -/
theorem hasScalarRelativeWeakLaplacian_tendsto (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A : ℕ → scalarRelativeFormDomain g (U : Set M))
      (f : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
      (B : scalarRelativeFormDomain g (U : Set M))
      (h : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      (∀ n, HasScalarRelativeWeakLaplacian g U (A n) (f n)) →
      Tendsto A atTop (𝓝 B) → Tendsto f atTop (𝓝 h) → HasScalarRelativeWeakLaplacian g U B h := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A f B h he hA hf
  rw [hasScalarRelativeWeakLaplacian_iff_open]
  exact hasScalarWeakLaplacian_tendsto (g.restrictOpen U)
    (fun n => (scalarOpenH1Equiv g U).symm (A n)) f
    ((scalarOpenH1Equiv g U).symm B) h
    (fun n => (hasScalarRelativeWeakLaplacian_iff_open g U (A n) (f n)).mp (he n))
    ((scalarOpenH1Equiv g U).symm.continuous.continuousAt.tendsto.comp hA) hf

/-- A supplied relative variational solution satisfies precisely the relative
Laplacian equation. This algebraic equivalence does not construct a solution. -/
theorem relative_variational_eq_iff_hasScalarRelativeWeakLaplacian
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (rate : ℝ) (F : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
      (A : scalarRelativeFormDomain g (U : Set M)),
      (∀ B : scalarRelativeFormDomain g (U : Set M),
        rate * ⟪scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A),
          scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B)⟫_ℝ +
        scalarMinimalEnergy g (A : TensorH1Compl g 0 0) (B : TensorH1Compl g 0 0) =
          ⟪F, scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B)⟫_ℝ) ↔
      HasScalarRelativeWeakLaplacian g U A
        (rate • scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm A) - F) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro rate F A
  unfold HasScalarRelativeWeakLaplacian
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  constructor <;> intro h B <;> have he := h B <;> linarith

/-- Relative Green pairing identifies the ambient physical energy integral with
its actual open-domain scalar right-hand side, with both products integrable. -/
theorem hasScalarRelativeWeakLaplacian_green (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (A B : scalarRelativeFormDomain g (U : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      HasScalarRelativeWeakLaplacian g U A f →
      Integrable (fun x => g.inner x (scalarGlobalGradient g (A : TensorH1Compl g 0 0) x)
        (scalarGlobalGradient g (B : TensorH1Compl g 0 0) x)) (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => f x * scalarH1ToL2 (g.restrictOpen U)
        ((scalarOpenH1Equiv g U).symm B) x) (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
      (∫ x, g.inner x (scalarGlobalGradient g (A : TensorH1Compl g 0 0) x)
        (scalarGlobalGradient g (B : TensorH1Compl g 0 0) x) ∂riemannianVolumeMeasure I M g) =
        -(∫ x, f x * scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm B) x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro A B f h
  have hpair := scalarMinimalEnergy_eq_integral_globalGradient g
    (A : TensorH1Compl g 0 0) (B : TensorH1Compl g 0 0)
  refine ⟨hpair.1, (Lp.memLp f).integrable_mul (Lp.memLp _), ?_⟩
  rw [← hpair.2, h B]
  simp only [L2.inner_def, Real.inner_apply]

/-- A native compact smooth open input has its actual domain Laplacian in the
relative graph after the existing H¹ isometry. -/
theorem hasScalarRelativeWeakLaplacian_smoothCc (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (u : U → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u),
      ∃ hΔ : MemLp (ΔG (g.restrictOpen U) ⟨u, hu⟩) 2
          (riemannianVolumeMeasure I U (g.restrictOpen U)),
        HasScalarRelativeWeakLaplacian g U
          (scalarOpenH1Equiv g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0
            ⟨SmoothCcTensor.ofScalar (g.restrictOpen U) u hu hc⟩))
          (hΔ.toLp (ΔG (g.restrictOpen U) ⟨u, hu⟩)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro u hu hc
  obtain ⟨hΔ, he⟩ := hasScalarWeakLaplacian_smoothCc (g.restrictOpen U) u hu hc
  refine ⟨hΔ, ?_⟩
  rw [hasScalarRelativeWeakLaplacian_iff_open, (scalarOpenH1Equiv g U).symm_apply_apply]
  exact he

/-- The empty open domain has only the zero native relative graph pair. -/
theorem hasScalarRelativeWeakLaplacian_bot (g : SmoothRiemannianMetric I M) :
    letI : SigmaCompactSpace (⊥ : TopologicalSpace.Opens M) := openSigma (I := I) ⊥
    ∀ (A : scalarRelativeFormDomain g ((⊥ : TopologicalSpace.Opens M) : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I (⊥ : TopologicalSpace.Opens M)
        (g.restrictOpen ⊥))), A = 0 ∧ f = 0 ∧ HasScalarRelativeWeakLaplacian g ⊥ A f := by
  let : SigmaCompactSpace (⊥ : TopologicalSpace.Opens M) := openSigma (I := I) ⊥
  intro A f
  have hA : A = 0 := by
    apply Subtype.ext
    have h := scalarOpenH1Isometry_bot g ((scalarOpenH1Equiv g ⊥).symm A)
    rwa [relative_image] at h
  have hf : f = 0 := by
    apply (scalarOpenL2Isometry g ⊥).injective
    rw [scalarOpenL2Isometry_bot, map_zero]
  exact ⟨hA, hf, hA ▸ hf ▸ hasScalarRelativeWeakLaplacian_zero g ⊥⟩

/-- For the whole open domain the local ambient equation is exactly the global one. -/
theorem hasScalarRelativeWeakLaplacian_top (g : SmoothRiemannianMetric I M) :
    letI : SigmaCompactSpace (⊤ : TopologicalSpace.Opens M) := openSigma (I := I) ⊤
    ∀ (A : scalarRelativeFormDomain g ((⊤ : TopologicalSpace.Opens M) : Set M))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I (⊤ : TopologicalSpace.Opens M)
        (g.restrictOpen ⊤))),
      HasScalarRelativeWeakLaplacian g ⊤ A f ↔
        HasScalarWeakLaplacian g (A : TensorH1Compl g 0 0) (scalarOpenL2Isometry g ⊤ f) := by
  let : SigmaCompactSpace (⊤ : TopologicalSpace.Opens M) := openSigma (I := I) ⊤
  intro A f
  rw [hasScalarRelativeWeakLaplacian_iff_local]
  exact hasScalarWeakLaplacianOn_univ g _ _

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
