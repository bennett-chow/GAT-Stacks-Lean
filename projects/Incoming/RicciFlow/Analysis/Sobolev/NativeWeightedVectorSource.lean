/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import Mathlib.Analysis.InnerProductSpace.Dual
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! # Actual native weighted initial data for bounded measurable vector tests -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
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


private lemma row_memLp (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A : ℝ) (ha : ∀ x, |k x| ≤ A) :
    MemLp k 2 (riemannianVolumeMeasure I M g) := by
  apply (memLp_two_iff_integrable_sq k.contMDiff.continuous.aestronglyMeasurable).mpr
  simpa only [sq] using hk.bdd_mul k.contMDiff.continuous.aestronglyMeasurable (ae_of_all _ ha)

private lemma source_exists (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A : ℝ) (ha : ∀ x, |k x| ≤ A)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    ∃ u : TensorL2 1 0 g,
      ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g := by
  let K := (row_memLp g k hk A ha).toLp k
  let T := SmoothCcTensor.extendL2 (pairingContinuous g Z hZ hunit)
  let f := (innerSL ℝ K).comp T
  let u := (InnerProductSpace.toDual ℝ (TensorL2 1 0 g)).symm f
  refine ⟨u, fun V => ?_⟩
  let S := compactTangentTensorEquiv g V
  have hs : reconstructVectorField g S = V.val := by
    exact congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply V)
  have ht : T (S : TensorL2 1 0 g) = (pairing_memLp g Z hZ hunit S).toLp _ :=
    SmoothCcTensor.extendL2_apply_toL2 (pairingContinuous g Z hZ hunit) S
  have hae : (fun x => K x * T (S : TensorL2 1 0 g) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => k x * g.inner x (Z x) (V.val x)) := by
    rw [ht]
    filter_upwards [(row_memLp g k hk A ha).coeFn_toLp,
      (pairing_memLp g Z hZ hunit S).coeFn_toLp] with x hkx hpx
    change K x = k x at hkx
    rw [hkx, hpx, hs]
  refine ⟨?_, ?_⟩
  · have hi := (Lp.memLp K).integrable_mul (Lp.memLp (T (S : TensorL2 1 0 g)))
    exact hi.congr hae
  · change ⟪(InnerProductSpace.toDual ℝ (TensorL2 1 0 g)).symm f,
        (S : TensorL2 1 0 g)⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change ⟪K, T (S : TensorL2 1 0 g)⟫_ℝ = _
    rw [L2.inner_def]
    simpa only [Real.inner_apply, mul_comm] using integral_congr_ae hae

private lemma inverse_multiplier (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (u : TensorL2 1 0 g) :
    vectorL2Mul g k k.contMDiff A hA ha
      (vectorL2Mul g (fun x => (k x)⁻¹)
        (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb u) = u := by
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro V
  rw [vectorL2Mul_core, vectorL2Mul_core]
  congr 2
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  change k x • ((k x)⁻¹ • V.val x) = V.val x
  rw [smul_smul, mul_inv_cancel₀ (hpos x).ne', one_smul]


private lemma source_energy_bound (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (Z : ∀ x : M, TangentSpace I x)
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (u : TensorL2 1 0 g)
    (hu : ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
      Integrable (fun x => k x * g.inner x (Z x) (V.val x))
        (riemannianVolumeMeasure I M g) ∧
      ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) :
    let L := vectorL2Mul g (fun x => (k x)⁻¹)
      (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb
    ⟪L u, u⟫_ℝ ≤ ∫ x, k x ∂riemannianVolumeMeasure I M g := by
  intro L
  let K := vectorL2Mul g k k.contMDiff A hA ha
  have hquad (v : TensorL2 1 0 g) :
      2 * ⟪u, v⟫_ℝ - ⟪K v, v⟫_ℝ ≤ ∫ x, k x ∂riemannianVolumeMeasure I M g := by
    refine (denseRange_compactTangentTensorL2 g).induction_on v
      (isClosed_le (by fun_prop) continuous_const) ?_
    intro V
    obtain ⟨hi, he⟩ := hu V
    obtain ⟨hj, hje⟩ := vectorL2Mul_pairing_core g k k.contMDiff A hA ha V V
    have hp : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        2 * (k x * g.inner x (Z x) (V.val x)) -
          k x * g.inner x (V.val x) (V.val x) ≤ k x := by
      filter_upwards [pairing_bound g Z hunit V.val] with x hx
      have hb0 := metric_inner_self_nonneg g x (V.val x)
      have hsq := Real.sq_sqrt hb0
      have hn := sq_nonneg (Real.sqrt (g.inner x (V.val x) (V.val x)) - 1)
      have hsmall : 2 * g.inner x (Z x) (V.val x) -
          g.inner x (V.val x) (V.val x) ≤ 1 := by
        nlinarith only [(le_abs_self _).trans hx, hsq, hn]
      have hh := mul_le_mul_of_nonneg_left hsmall (hpos x).le
      nlinarith only [hh]
    have hh := integral_mono_ae ((hi.const_mul 2).sub hj) hk hp
    simp only [Pi.sub_apply] at hh
    rw [integral_sub (hi.const_mul 2) hj, integral_const_mul, ← he, ← hje] at hh
    exact hh
  have hh := hquad (L u)
  have hinv : K (L u) = u := inverse_multiplier g k hpos A B hA hB ha hb u
  rw [hinv] at hh
  have hsym := real_inner_comm (L u) u
  linarith only [hh, hsym]

theorem exists_unique_native_weighted_vector_source
    (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    ∃! u : TensorL2 1 0 g,
      (∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) ∧
      let L := vectorL2Mul g (fun x => (k x)⁻¹)
        (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb
      0 ≤ ⟪L u, u⟫_ℝ ∧
        ⟪L u, u⟫_ℝ ≤ ∫ x, k x ∂riemannianVolumeMeasure I M g
 := by
  obtain ⟨u, hu⟩ := source_exists g k hk A ha Z hZ hunit
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · refine ⟨vectorL2Mul_pairing_nonneg g (fun x => (k x)⁻¹)
      (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb
      (fun x => inv_nonneg.mpr (hpos x).le) u, ?_⟩
    exact source_energy_bound g k hpos hk A B hA hB ha hb Z hunit u hu
  · intro v hv
    apply ext_inner_right ℝ
    intro a
    refine (denseRange_compactTangentTensorL2 g).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    exact (hv.1 V).2.trans (hu V).2.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
