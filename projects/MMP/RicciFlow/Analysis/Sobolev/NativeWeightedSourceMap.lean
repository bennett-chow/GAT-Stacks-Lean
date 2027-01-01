/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Sobolev.NativeWeightedSourceDomination
import Mathlib.Analysis.InnerProductSpace.Adjoint
import RicciFlow.Geometry.Operator.CovectorL2Radial
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! # One native source map for all L2 weights of a measurable vector test -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma measurable_pairing (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Measurable (fun x => g.inner x (Z x) (V x)) := by
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  have hv : Continuous (fun p : TangentBundle I M =>
      (⟨p.proj, V p.proj⟩ : TangentBundle I M)) :=
    V.contMDiff.continuous.comp (FiberBundle.continuous_proj (F := E) (E := TangentSpace I))
  have hh : Continuous (fun p : TangentBundle I M => g.inner p.proj p.2 (V p.proj)) :=
    Continuous.inner_bundle (F := E) (B := M) (E := TangentSpace I)
      (b := fun p : TangentBundle I M => p.proj)
      (v := fun p => p.2) (w := fun p => V p.proj) continuous_id hv
  let : MeasurableSpace (TangentBundle I M) := borel _
  let : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  exact hh.measurable.comp hZ


omit [I.Boundaryless] in
private lemma length_memLp (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    MemLp (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
      (reconstructVectorField g S x))) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hc := (TangentBundle.continuous_g_inner_of_smooth_sections g
    (reconstructVectorField g S) (reconstructVectorField g S)).sqrt
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_reconstructVectorField g S)
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change Real.sqrt (g.inner x (reconstructVectorField g S x)
    (reconstructVectorField g S x)) = 0
  rw [hz]
  exact (congrArg Real.sqrt ((g.inner x (0 : TangentSpace I x)).map_zero)).trans
    Real.sqrt_zero

private lemma scalar_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

omit [I.Boundaryless] in
private lemma length_norm (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    ‖(length_memLp g S).toLp _‖ = ‖S‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalar_norm_sq, ← UniformSpace.Completion.norm_coe S,
    norm_sq_reconstructVectorField]
  apply integral_congr_ae
  filter_upwards [(length_memLp g S).coeFn_toLp] with x hx
  rw [hx]
  exact Real.sq_sqrt (metric_inner_self_nonneg g x _)

omit [I.Boundaryless] in
private lemma pairing_bound (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (V : ∀ x : M, TangentSpace I x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |g.inner x (Z x) (V x)| ≤ Real.sqrt (g.inner x (V x) (V x)) := by
  filter_upwards [hunit] with x hx
  have hz : Real.sqrt (g.inner x (Z x) (Z x)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hx
  exact (abs_inner_le_sqrt_mul_sqrt g x (Z x) (V x)).trans
    (by simpa using mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))

omit [I.Boundaryless] in
private lemma pairing_memLp (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (S : SmoothCcTensor g 1 0) :
    MemLp (fun x => g.inner x (Z x) (reconstructVectorField g S x)) 2
      (riemannianVolumeMeasure I M g) := by
  apply (length_memLp g S).mono (measurable_pairing g Z hZ _).aestronglyMeasurable
  filter_upwards [pairing_bound g Z hunit (reconstructVectorField g S)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hx

private def pairingCore (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun S := (pairing_memLp g Z hZ hunit S).toLp _
  map_add' S T := by
    apply Lp.ext
    filter_upwards [(pairing_memLp g Z hZ hunit (S+T)).coeFn_toLp,
      (pairing_memLp g Z hZ hunit S).coeFn_toLp,
      (pairing_memLp g Z hZ hunit T).coeFn_toLp,
      Lp.coeFn_add ((pairing_memLp g Z hZ hunit S).toLp _)
        ((pairing_memLp g Z hZ hunit T).toLp _)] with x hst hs ht ha
    rw [hst, ha]
    simp only [Pi.add_apply, hs, ht, map_add, ContMDiffSection.coe_add]
  map_smul' r S := by
    apply Lp.ext
    filter_upwards [(pairing_memLp g Z hZ hunit (r • S)).coeFn_toLp,
      (pairing_memLp g Z hZ hunit S).coeFn_toLp,
      Lp.coeFn_smul r ((pairing_memLp g Z hZ hunit S).toLp _)] with x hr hs hm
    simp only [RingHom.id_apply]
    rw [hr, hm]
    simp only [Pi.smul_apply, hs, map_smul, ContMDiffSection.coe_smul]

private def pairingContinuous (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    SmoothCcTensor g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (pairingCore g Z hZ hunit).mkContinuous 1 (by
    intro S
    rw [one_mul, ← length_norm g S]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(pairing_memLp g Z hZ hunit S).coeFn_toLp,
      (length_memLp g S).coeFn_toLp,
      pairing_bound g Z hunit (reconstructVectorField g S)] with x hp hl hb
    change ‖((pairing_memLp g Z hZ hunit S).toLp _) x‖ ≤ _
    rw [hp, hl, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hb)


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]

omit [I.Boundaryless] in
private lemma norm_core (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    N (compactTangentTensorEquiv g V) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (V.val x) (V.val x))) := by
  have he := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply V)
  change reconstructVectorField g (compactTangentTensorEquiv g V) = V.val at he
  simpa only [he] using hc (compactTangentTensorEquiv g V)

private lemma radial_dual_domination (g : SmoothRiemannianMetric I M)
    (u : CovectorL2 g) (K : ScalarL2 g)
    (hK : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ K x)
    (hb : ∀ v : CovectorL2 g, ⟪u, v⟫_ℝ ≤ ⟪K, physicalNorm g v⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, physicalNorm g u x ≤ K x := by
  let n := physicalNorm g u
  let b := Lp.posPart (n - K)
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure I M g, b x = max (n x - K x) 0 := by
    filter_upwards [Lp.coeFn_posPart (n - K), Lp.coeFn_sub n K] with x hx hy
    exact hx.trans (congrArg (fun t : ℝ => max t 0) hy)
  have hbn : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ n x := by
    filter_upwards [hp, hK, physicalNorm_nonneg g u] with x hx hk hn
    rw [hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hk) hn⟩
  obtain ⟨W, ⟨_hW, hW⟩, _⟩ := exists_unique_continuous_aligned_map g
  let p := (⟨(u, b), hbn⟩ : {p : CovectorL2 g × ScalarL2 g //
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ p.2 x ∧ p.2 x ≤ physicalNorm g p.1 x})
  have ha := (hW p).1
  have hle := hb (W p)
  rw [ha.1, ha.2] at hle
  have hs : ⟪n - K, b⟫_ℝ = ⟪b, b⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp, Lp.coeFn_sub n K] with x hx hy
    rw [hy, hx]
    simp only [Real.inner_apply, Pi.sub_apply]
    rcases le_total (n x - K x) 0 with h | h
    · simp only [max_eq_right h, mul_zero]
    · rw [max_eq_left h]
  have hz : b = 0 := by
    apply real_inner_self_nonpos.mp
    rw [← hs, inner_sub_left]
    exact sub_nonpos.mpr hle
  filter_upwards [hp, Lp.coeFn_zero (E := ℝ) (p := (2 : ENNReal))
    (μ := riemannianVolumeMeasure I M g)] with x hx hzero
  rw [hz, hzero] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)


private def sourceMap (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g :=
  (SmoothCcTensor.extendL2 (pairingContinuous g Z hZ hunit)).adjoint

omit [I.Boundaryless] in
private lemma sourceMap_core (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => k x * g.inner x (Z x) (V.val x))
      (riemannianVolumeMeasure I M g) ∧
    ⟪sourceMap g Z hZ hunit k, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g := by
  let T := SmoothCcTensor.extendL2 (pairingContinuous g Z hZ hunit)
  let S := compactTangentTensorEquiv g V
  have hs : reconstructVectorField g S = V.val :=
    congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply V)
  have ht : T (S : TensorL2 1 0 g) = (pairing_memLp g Z hZ hunit S).toLp _ :=
    SmoothCcTensor.extendL2_apply_toL2 (pairingContinuous g Z hZ hunit) S
  have hae : (fun x => k x * T (S : TensorL2 1 0 g) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => k x * g.inner x (Z x) (V.val x)) := by
    rw [ht]
    filter_upwards [(pairing_memLp g Z hZ hunit S).coeFn_toLp] with x hx
    rw [hx, hs]
  refine ⟨((Lp.memLp k).integrable_mul (Lp.memLp (T (S : TensorL2 1 0 g)))).congr hae, ?_⟩
  change ⟪T.adjoint k, (S : TensorL2 1 0 g)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  simpa only [Real.inner_apply, mul_comm] using integral_congr_ae hae

omit [I.Boundaryless] in
private lemma sourceMap_norm (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    ‖sourceMap g Z hZ hunit‖ ≤ 1 := by
  let T := SmoothCcTensor.extendL2 (pairingContinuous g Z hZ hunit)
  change ‖T.adjoint‖ ≤ 1
  rw [ContinuousLinearMap.adjoint.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  refine SmoothCcTensor.denseRange_toL2.induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [SmoothCcTensor.extendL2_apply_toL2]
  have h := (pairingCore g Z hZ hunit).mkContinuous_norm_le zero_le_one
    (fun S => by
      rw [one_mul, ← length_norm g S]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(pairing_memLp g Z hZ hunit S).coeFn_toLp,
        (length_memLp g S).coeFn_toLp,
        pairing_bound g Z hunit (reconstructVectorField g S)] with x hp hl hb
      change ‖((pairing_memLp g Z hZ hunit S).toLp _) x‖ ≤ _
      rw [hp, hl, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hb)
  have hb := (pairingContinuous g Z hZ hunit).le_opNorm S
  have hn : ‖pairingContinuous g Z hZ hunit‖ ≤ 1 := h
  simpa only [SmoothCcTensor.toL2_apply, UniformSpace.Completion.norm_coe, one_mul] using
    hb.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg S))

omit [I.Boundaryless] in
private lemma source_dual_bound (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (k K : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hK : ∀ᵐ x ∂riemannianVolumeMeasure I M g, K x = |k x|)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∀ v, ⟪sourceMap g Z hZ hunit k, v⟫_ℝ ≤ ⟪K, N v⟫_ℝ := by
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_le (by fun_prop) (continuous_const.inner hN.continuous)) ?_
  intro V
  rw [(sourceMap_core g Z hZ hunit k V).2, L2.inner_def]
  apply integral_mono_ae (sourceMap_core g Z hZ hunit k V).1 (L2.integrable_inner (𝕜 := ℝ) K _)
  filter_upwards [hK, norm_core g N hc V, pairing_bound g Z hunit V.val] with x hkx hn hz
  rw [hkx, hn]
  have hb : k x * g.inner x (Z x) (V.val x) ≤
      |k x| * Real.sqrt (g.inner x (V.val x) (V.val x)) := calc
    _ ≤ |k x * g.inner x (Z x) (V.val x)| := le_abs_self _
    _ = |k x| * |g.inner x (Z x) (V.val x)| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg (k x))
  simpa only [Real.inner_apply, mul_comm] using hb

private lemma sourceMap_domination (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (sourceMap g Z hZ hunit k) x ≤ |k x| := by
  let K := (Lp.memLp k).norm.toLp (fun x => ‖k x‖)
  have hK : ∀ᵐ x ∂riemannianVolumeMeasure I M g, K x = |k x| := by
    filter_upwards [(Lp.memLp k).norm.coeFn_toLp] with x hx
    exact hx.trans (Real.norm_eq_abs _)
  obtain ⟨F, _F1, hF, _, _⟩ := exists_vector_covector_metric_duality g
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext V
    obtain ⟨α, hα, hflat, _⟩ := hF V
    exact Lp.ext ((norm_core g N hc V).trans (flat_norm_ae g F V α hα hflat).symm)
  have hdual := source_dual_bound g Z hZ hunit k K hK N hN hc
  have hd := radial_dual_domination g (F (sourceMap g Z hZ hunit k)) K
    (by filter_upwards [hK] with x hx; rw [hx]; exact abs_nonneg _) (by
      intro v
      have hh := hdual (F.symm v)
      rw [← F.inner_map_map (sourceMap g Z hZ hunit k) (F.symm v), he] at hh
      simpa only [Function.comp_apply, F.apply_symm_apply] using hh)
  rw [he]
  filter_upwards [hd, hK] with x hx hkx
  exact hx.trans_eq hkx

theorem exists_unique_native_weighted_source_map
    (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    ∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g,
      (∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪W k, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor g 1 0,
          N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
              (reconstructVectorField g S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M g, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (W k - W l) x ≤ k x - l x) := by
  refine ⟨sourceMap g Z _hZ _hunit, ⟨sourceMap_core g Z _hZ _hunit,
    sourceMap_norm g Z _hZ _hunit, ?_⟩, ?_⟩
  · intro N hN hc
    have hd := sourceMap_domination g Z _hZ _hunit
    have hdiff (k l : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
        ∀ᵐ x ∂riemannianVolumeMeasure I M g,
          N (sourceMap g Z _hZ _hunit k - sourceMap g Z _hZ _hunit l) x ≤ |k x - l x| := by
      have h := hd (k - l) N hN hc
      rw [map_sub] at h
      filter_upwards [h, Lp.coeFn_sub k l] with x hx he
      exact hx.trans_eq (congrArg abs he)
    refine ⟨fun k => hd k N hN hc, hdiff, ?_⟩
    intro k l hkl
    filter_upwards [hdiff k l, hkl] with x hx he
    simpa only [abs_of_nonneg (sub_nonneg.mpr he)] using hx
  · intro W hW
    apply ContinuousLinearMap.ext
    intro k
    apply ext_inner_right ℝ
    intro v
    refine (denseRange_compactTangentTensorL2 g).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    exact (hW.1 k V).2.trans (sourceMap_core g Z _hZ _hunit k V).2.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
