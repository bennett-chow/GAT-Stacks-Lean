/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Measurable unit tests determine the full weighted forward weak limit -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same terminal tests determine every continuous linear observable and the vector. -/
def nativeForwardSharpWeakContract (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯) :
    Prop :=
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x))) →
    let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
      Z.property.1 Z.property.2).choose w
    ∀ (f : ℕ → TensorL2 1 0 q) (C : ℝ) (Y : TensorL2 1 0 q),
      (∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ C) →
      (∀ Z : Test, Tendsto (fun n => ⟪P Z, f n⟫_ℝ) atTop (𝓝 ⟪P Z, Y⟫_ℝ)) →
      (∀ l : TensorL2 1 0 q →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l Y))) ∧
      ∀ Y' : TensorL2 1 0 q, (∀ Z : Test, ⟪P Z, Y'⟫_ℝ = ⟪P Z, Y⟫_ℝ) → Y' = Y

private lemma weak_on_dense {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (X : J → V) (hX : DenseRange X) (f : ℕ → V) (Y : V) (C : ℝ)
    (hb : ∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ C)
    (ht : ∀ j, Tendsto (fun n => ⟪X j, f n⟫_ℝ) atTop (𝓝 ⟪X j, Y⟫_ℝ)) :
    ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l Y)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hB n : ‖f (n + N)‖ ≤ Real.sqrt C :=
    Real.le_sqrt_of_sq_le (hN _ (Nat.le_add_left N n))
  have he : Equicontinuous (fun n (x : V) => ⟪x, f (n + N)⟫_ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r * Real.sqrt C)
      (by
        have hm := (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const (Real.sqrt C)
        simpa only [id_eq, zero_mul] using hm)
    intro x y n
    rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
  have h (x : V) : Tendsto (fun n => ⟪x, f (n + N)⟫_ℝ) atTop (𝓝 ⟪x, Y⟫_ℝ) := by
    refine hX.induction_on x
      (he.isClosed_setOfPred_tendsto (show Continuous (fun y => ⟪y, Y⟫_ℝ) by fun_prop)) ?_
    exact fun j => (tendsto_add_atTop_iff_nat N).mpr (ht j)
  intro l
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [InnerProductSpace.toDual_symm_apply] using
    h ((InnerProductSpace.toDual ℝ V).symm l)

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma compact_section_scale (q : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, q.inner x (U.val x) (U.val x) ≤ A ^ 2 := by
  let K := tsupport (U.val : ∀ x, TangentSpace I x)
  have hc : IsCompact K := compactlySupportedSmoothTangentSections_support U
  have ht := TangentBundle.continuous_g_inner_of_smooth_sections q U.val U.val
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  have hb : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.sqrt (max 1 B), Real.sqrt_pos.mpr hb, fun x => ?_⟩
  rw [Real.sq_sqrt hb.le]
  by_cases hx : x ∈ K
  · exact (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  · have hz : U.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, map_zero]
    exact hb.le

open private smooth_positive_sqrt from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2 in
private lemma compact_as_weighted_test (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x)
    (w : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hw : w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x)))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ∃ (A : ℝ) (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
      compactVectorToL2 q X =
        A • (exists_unique_native_weighted_source_map q Z hZ hu).choose w := by
  let ψ := fun x => (Real.sqrt (k x))⁻¹
  have hs : ContMDiff I 𝓘(ℝ) ∞ ψ :=
    (smooth_positive_sqrt k hp).inv₀ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  let U := compactTangentMul ψ hs X
  obtain ⟨A, ha, hA⟩ := compact_section_scale q U
  let Z := compactTangentMul (fun _ : M => A⁻¹) contMDiff_const U
  have hm : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z.val x⟩ : TangentBundle I M)) := by
    let : MeasurableSpace (TangentBundle I M) := borel _
    let : BorelSpace (TangentBundle I M) := ⟨rfl⟩
    exact Z.val.contMDiff.continuous.measurable
  have hu : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z.val x) (Z.val x) ≤ 1 := by
    filter_upwards [] with x
    change q.inner x (A⁻¹ • U.val x) (A⁻¹ • U.val x) ≤ 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hA x
  refine ⟨A, Z.val, hm, hu, ?_⟩
  apply ext_inner_right ℝ
  intro Y
  refine (denseRange_compactTangentTensorL2 q).induction_on Y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro V
  have he := (exists_unique_native_weighted_source_map q Z.val hm hu).choose_spec.1.1 w V
  change ⟪compactVectorToL2 q X, compactVectorToL2 q V⟫_ℝ = _
  rw [inner_compactVectorToL2, real_inner_smul_left, he.2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  change _ = A * (Real.sqrt (k x) *
    q.inner x (A⁻¹ • (ψ x • X.val x)) (V.val x))
  simp only [ψ, map_smul, smul_apply, smul_eq_mul]
  have hne := (Real.sqrt_pos.mpr (hp x)).ne'
  field_simp

/-- Recover the full weak limit without any global positive lower bound for the weight. -/
theorem native_forward_sharp_weak (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) : nativeForwardSharpWeakContract q k := by
  unfold nativeForwardSharpWeakContract
  intro Test w hw P f C Y hb ht
  let X := compactVectorToL2 q
  have hr (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      ∃ (A : ℝ) (Z : Test), X U = A • P Z := by
    obtain ⟨A, Z, hm, hu, he⟩ := compact_as_weighted_test q k hp w hw U
    exact ⟨A, ⟨Z, hm, hu⟩, he⟩
  have hd : DenseRange X := denseRange_compactTangentTensorL2 q
  constructor
  · refine weak_on_dense X hd f Y C hb ?_
    intro U
    obtain ⟨A, Z, he⟩ := hr U
    simp only [he, real_inner_smul_left]
    exact (ht Z).const_mul A
  intro Y' he
  apply ext_inner_left ℝ
  intro v
  refine hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  obtain ⟨A, Z, hu⟩ := hr U
  rw [hu, real_inner_smul_left, real_inner_smul_left, he Z]
end DifferentialGeometry.PDE.RicciFlow
end
