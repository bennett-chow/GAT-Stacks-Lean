/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Sobolev.VectorH1CutoffLocalization
import RicciFlow.Geometry.Operator.ScalarCovectorFormComparison

/-! # Native vector H1 physical length and sharp covariant energy -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def flatForm (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : DifferentialForm I M 1 :=
  DifferentialForm.ofCotangent (fun x => g.inner x (X x))
    (g.contMDiff.clm_bundle_apply X.contMDiff)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma flatForm_covector (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    asCovector (flatForm g X) = metricFlat g X := by
  funext x
  ext v
  rw [asCovector_apply, flatForm, DifferentialForm.ofCotangent_apply]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma flatForm_norm (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    normSq g (flatForm g X) x = g.inner x (X x) (X x) := by
  simp only [normSq, covectorPair, flatForm_covector, metricFlat, sharp_flat]

private def compactFlat (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    compactForms (I := I) (M := M) 1 := by
  refine ⟨flatForm g X.val, ?_⟩
  change IsCompact (closure {x : M | flatForm g X.val x ≠ 0})
  apply (compactlySupportedSmoothTangentSections_support X).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  apply ContinuousAlternatingMap.ext
  intro v
  change g.inner x (X.val x) (v 0) = 0
  rw [hz]
  exact congrArg (fun l : TangentSpace I x →L[ℝ] ℝ => l (v 0)) (g.inner x).map_zero

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma hom_frame (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner A A =
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (A (smoothOrthoFrame g x i x)) (A (smoothOrthoFrame g x i x)) := by
  classical
  let b := smoothOrthoFrameBasis g x
  let gi : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis g x b gi := by
    intro i j
    have ho : ∀ k, g.inner x (b i) (b k) = if i = k then 1 else 0 := by
      intro k
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      simpa only [b, smoothOrthoFrameBasis_apply] using
        smoothOrthoFrame_orthonormal_at_center g x i k
    constructor <;> simpa [gi] using ho j
  change MetricFiberData.homFlatLinear (tangentMetricData g x).metric
    (tangentMetricData g x).metric A A = _
  rw [hom_inner_eq_basis g x b gi hinv]
  simp only [gi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b i = smoothOrthoFrame g x i x from smoothOrthoFrameBasis_apply g x i]
  rfl

omit [SigmaCompactSpace M] in
private lemma flatForm_energy (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    connectionEnergy g (flatForm g X) x =
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun X x).toLinearMap ((LeviCivita g).toFun X x).toLinearMap := by
  rw [hom_frame]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (cotangentCov (LeviCivita g)).toFun (asCovector (flatForm g X)) x
      (smoothOrthoFrame g x i x) =
      g.inner x ((LeviCivita g).toFun X x (smoothOrthoFrame g x i x)) := by
    rw [flatForm_covector]
    ext v
    exact cotangentCov_metricDuality g (X.contMDiff.mdifferentiableAt (by simp)) _ v
  simp only [hc, covectorPair, sharp_flat, ContinuousLinearMap.coe_coe]

private abbrev vectorLift (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :=
  smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X)

private lemma core_length (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    ∃ b : TensorH1Compl g 0 0,
      scalarH1ToL2 g b =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) ∧
      ‖b‖ ≤ ‖vectorLift g X‖ := by
  let α := compactFlat g X
  let b := ScalarComparison.coreNormH1 g α
  have hscalar : scalarH1ToL2 g b =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
    have h := ScalarComparison.coreNormH1_scalar_ae g α
    filter_upwards [h] with x hx
    change scalarH1ToL2 g b x = Real.sqrt (normSq g (flatForm g X.val) x) at hx
    rw [flatForm_norm] at hx
    exact hx
  refine ⟨b, hscalar, ?_⟩
  have hmass : ‖scalarH1ToL2 g b‖ ^ 2 =
      ∫ x, g.inner x (X.val x) (X.val x) ∂riemannianVolumeMeasure I M g := by
    rw [ScalarComparison.scalarL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hscalar] with x hx
    rw [hx, Real.sq_sqrt (metric_inner_self_nonneg g x _)]
  have he := ScalarComparison.coreNormH1_energy_le g α
  have heq : (∫ x, connectionEnergy g α.val x ∂riemannianVolumeMeasure I M g) =
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun X.val x).toLinearMap
        ((LeviCivita g).toFun X.val x).toLinearMap ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    exact ae_of_all _ (flatForm_energy g X.val)
  rw [heq] at he
  have hs := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g b
  rw [hmass] at hs
  have hv := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X
  rw [real_inner_self_eq_norm_sq] at hv
  change ‖vectorLift g X‖ ^ 2 = _ at hv
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change scalarMinimalEnergy g b b ≤ _ at he
  dsimp only [Submodule.coe_subtype] at hv
  linarith only [he, hs, hv]

omit [I.Boundaryless] in
private lemma norm_map_eq (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) : ∀ u, ‖N u‖ = ‖u‖ := by
  obtain ⟨N0, hN0, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm g
  have heq : N = N0 := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous hN0.1.continuous
    funext S
    apply Lp.ext
    exact (hcore S).trans (hN0.2.1 S).symm
  intro u
  rw [heq]
  exact (hN0.2.2.1 u).1

/-- Scalar native H1 admission of the actual vector norm, with sharp original covariant energy. -/
theorem exists_unique_vector_length_h1 (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (a : TensorH1Compl g 1 0) :
    ∃! b : TensorH1Compl g 0 0,
      scalarH1ToL2 g b = N (TensorH1ComplToTensorL2 g 1 0 a) ∧
      ‖b‖ ≤ ‖a‖ ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g b x)
        (scalarGlobalGradient g b x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) ≤ ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2
    := by
  have hNnorm := norm_map_eq g N hN hcore
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_compactTangentTensorH1 g).closure_range ▸ mem_univ a)
  choose X hX using hv
  have hXlim : Tendsto (fun n => vectorLift g (X n)) atTop (𝓝 a) :=
    hlim.congr' (Eventually.of_forall fun n => (hX n).symm)
  choose s hscalar hsn using fun n => core_length g (X n)
  have hmatch (n : ℕ) : scalarH1ToL2 g (s n) =
      N (TensorH1ComplToTensorL2 g 1 0 (vectorLift g (X n))) := by
    apply Lp.ext
    apply (hscalar n).trans
    dsimp only [vectorLift]
    erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1]
    have h := hcore (vectorCoreToTensor g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (X n))
    erw [reconstructVectorField_vectorCoreToTensor] at h
    exact h.symm
  have hscalarLim : Tendsto (fun n => scalarH1ToL2 g (s n)) atTop
      (𝓝 (N (TensorH1ComplToTensorL2 g 1 0 a))) := by
    simp only [hmatch]
    exact (hN.continuous.comp (TensorH1ComplToTensorL2 g 1 0).continuous).tendsto a |>.comp hXlim
  obtain ⟨R, hR, hbound⟩ := (Metric.isBounded_range_of_tendsto _ hXlim).exists_pos_norm_le
  have hsR : ∀ n, ‖s n‖ ≤ R := fun n => (hsn n).trans (hbound _ (mem_range_self n))
  obtain ⟨b, φ, _, hb, huniq, _, _, hlow, _⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g s
      (N (TensorH1ComplToTensorL2 g 1 0 a)) ⟨R, hR.le⟩ hsR hscalarLim
  have hlower : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖s n‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => sq_nonneg ‖s n‖)
  have hupper : Filter.liminf (fun n => ‖s n‖ ^ 2) atTop ≤ ‖a‖ ^ 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have ht := (hXlim.norm.pow 2).eventually (gt_mem_nhds (lt_add_of_pos_right (‖a‖ ^ 2) hε))
    apply liminf_le_of_frequently_le _ hlower
    apply Eventually.frequently
    filter_upwards [ht] with n hn
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hsn n)).trans hn.le
  have hnorm : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := hlow.trans hupper
  refine ⟨b, ⟨hb, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm,
    (scalarGlobalGradient_energy g b).1, ?_⟩, ?_⟩
  · have hs := (scalarGlobalGradient_energy g b).2.2
    have hv := vectorH1_norm_sq_eq_mass_add_covGrad g a
    rw [hb, hNnorm] at hs
    linarith only [hs, hv, hnorm]
  · intro b' hb'
    exact huniq b' hb'.1

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
