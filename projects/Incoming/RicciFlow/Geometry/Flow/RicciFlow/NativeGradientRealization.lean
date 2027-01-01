/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

/-! # Identification of a completed vector by measurable weighted gradient tests -/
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- Identification by all unit sections with the exact squared norm and compact products. -/
def nativeGradientRealizationContract (q : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ x, 0 < k x) →
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x))) →
    let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
      Z.property.1 Z.property.2).choose w
    ∀ (u : C^∞⟮I, M; ℝ⟯) (Y : TensorL2 1 0 q) (C : ℝ), 0 ≤ C →
    (∀ x, normGradSqFun q u x ≤ C ^ 2) →
    let μ := riemannianVolumeMeasure I M q
    let B := fun x => gradFun q u x
    (∀ Z : Test,
      let f := fun x => k x * q.inner x (Z.val x) (B x)
      Integrable f μ ∧ ⟪P Z, Y⟫_ℝ = ∫ x, f x ∂μ) →
    compactVectorRealization q Y (fun x => Real.sqrt (k x) • B x) ∧
    Integrable (fun x => k x * normGradSqFun q u x) μ ∧
    ‖Y‖ ^ 2 = ∫ x, k x * normGradSqFun q u x ∂μ

omit [I.Boundaryless] in
private lemma unit_normalization (q : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : ℝ) (ha : 0 < A) (hb : ∀ x, q.inner x (U x) (U x) ≤ A ^ 2) :
    let Z := fun x => A⁻¹ • U x
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1 := by
  intro Z
  constructor
  · let : MeasurableSpace (TangentBundle I M) := borel _
    let : BorelSpace (TangentBundle I M) := ⟨rfl⟩
    exact (smoothSmul (fun _ : M => A⁻¹) contMDiff_const U).contMDiff.continuous.measurable
  filter_upwards with x
  simp only [Z, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hb x

private lemma normalized_core_pair (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (w : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hw : w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x)))
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : ℝ) (ha : 0 < A) (hb : ∀ x, q.inner x (U x) (U x) ≤ A ^ 2)
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let Z := fun x => A⁻¹ • U x
    let hz := unit_normalization q U A ha hb
    let P := (exists_unique_native_weighted_source_map q Z hz.1 hz.2).choose w
    ⟪A • P, compactVectorToL2 q V⟫_ℝ =
      ∫ x, Real.sqrt (k x) * q.inner x (U x) (V.val x) ∂riemannianVolumeMeasure I M q := by
  intro Z hz P
  have he := (exists_unique_native_weighted_source_map q Z hz.1 hz.2).choose_spec.1.1 w V
  rw [real_inner_smul_left, show ⟪P, compactVectorToL2 q V⟫_ℝ = _ from he.2,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  simp only [hx, Z, map_smul, smul_apply, smul_eq_mul]
  field_simp

open private compact_section_scale from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpWeak
open private smooth_positive_sqrt from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2

private lemma test_core (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x)
    (w : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hw : w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x)))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ∃ (A : ℝ) (Z : ∀ x : M, TangentSpace I x)
      (hm : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
      compactVectorToL2 q X =
        A • (exists_unique_native_weighted_source_map q Z hm hu).choose w ∧
      ∀ x (v : TangentSpace I x),
        A * (k x * q.inner x (Z x) v) = Real.sqrt (k x) * q.inner x v (X.val x) := by
  let ψ := fun x => (Real.sqrt (k x))⁻¹
  have hs : ContMDiff I 𝓘(ℝ) ∞ ψ :=
    (smooth_positive_sqrt k hp).inv₀ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  let U := compactTangentMul ψ hs X
  obtain ⟨A, ha, hb⟩ := compact_section_scale q U
  have hz := unit_normalization q U.val A ha hb
  refine ⟨A, fun x => A⁻¹ • U.val x, hz.1, hz.2, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro v
    refine (denseRange_compactTangentTensorL2 q).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    change ⟪compactVectorToL2 q X, compactVectorToL2 q V⟫_ℝ = _
    refine Eq.trans ?_ (normalized_core_pair q k w hw U.val A ha hb V).symm
    rw [inner_compactVectorToL2]
    apply integral_congr_ae
    filter_upwards with x
    change _ = Real.sqrt (k x) * q.inner x (ψ x • X.val x) (V.val x)
    simp only [ψ, map_smul, smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hp x)).ne']
  intro x v
  change A * (k x * q.inner x (A⁻¹ • ψ x • X.val x) v) = _
  rw [q.symm x v (X.val x)]
  simp only [ψ, map_smul, smul_apply, smul_eq_mul]
  have hn := (Real.sqrt_pos.mpr (hp x)).ne'
  field_simp
  rw [Real.sq_sqrt (hp x).le]

private lemma compact_of_core (q : SmoothRiemannianMetric I M)
    (k u : C^∞⟮I, M; ℝ⟯) (hp : ∀ x, 0 < k x) (Y : TensorL2 1 0 q)
    (hc : ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
      ⟪Y, compactVectorToL2 q V⟫_ℝ =
        ∫ x, Real.sqrt (k x) * q.inner x (gradFun q u x) (V.val x)
          ∂riemannianVolumeMeasure I M q) :
    compactVectorRealization q Y (fun x => Real.sqrt (k x) • gradFun q u x) := by
  intro χ hχ h K hK hk
  let X : compactlySupportedSmoothTangentSections (I := I) (M := M) :=
    ⟨⟨fun x => χ x • Real.sqrt (k x) • gradFun q u x,
      hχ.smul_section ((smooth_positive_sqrt k hp).smul_section (gradG q u).contMDiff)⟩,
        h.smul_right⟩
  refine ⟨X, fun _ => rfl, ?_⟩
  change vectorL2Mul q χ hχ K hK hk Y = compactVectorToL2 q X
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_compactTangentTensorL2 q).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro V
  let U := compactTangentMul χ hχ V
  have hU : vectorL2Mul q χ hχ K hK hk (compactVectorToL2 q V) = compactVectorToL2 q U :=
    vectorL2Mul_core q χ hχ K hK hk V
  change ⟪vectorL2Mul q χ hχ K hK hk Y, compactVectorToL2 q V⟫_ℝ =
    ⟪compactVectorToL2 q X, compactVectorToL2 q V⟫_ℝ
  rw [vectorL2Mul_pairing_symm, hU, hc U, inner_compactVectorToL2]
  apply integral_congr_ae
  filter_upwards with x
  change Real.sqrt (k x) * q.inner x (gradFun q u x) (χ x • V.val x) =
    q.inner x (χ x • Real.sqrt (k x) • gradFun q u x) (V.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- Compact tests recover the field. One more unit test recovers its entire energy. -/
theorem native_gradient_realization (q : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) : nativeGradientRealizationContract q k := by
  intro hp Test w hw P u Y C hC hb μ B hpair
  have hc (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      ⟪Y, compactVectorToL2 q V⟫_ℝ =
        ∫ x, Real.sqrt (k x) * q.inner x (B x) (V.val x) ∂μ := by
    obtain ⟨A, Z, hm, hu, he, hz⟩ := test_core q k hp w hw V
    let z : Test := ⟨Z, hm, hu⟩
    rw [real_inner_comm, he, real_inner_smul_left, (hpair z).2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => hz x (B x))
  refine ⟨compact_of_core q k u hp Y hc, ?_⟩
  let A := C + 1
  have ha : 0 < A := by unfold A; positivity
  have hd (x : M) : q.inner x (gradG q u x) (gradG q u x) ≤ A ^ 2 :=
    (hb x).trans (pow_le_pow_left₀ hC (le_add_of_nonneg_right zero_le_one) 2)
  let z : Test := ⟨fun x => A⁻¹ • B x, unit_normalization q (gradG q u) A ha hd⟩
  have he : Y = A • P z := by
    apply ext_inner_right ℝ
    intro v
    refine (denseRange_compactTangentTensorL2 q).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    exact (hc V).trans (normalized_core_pair q k w hw (gradG q u) A ha hd V).symm
  have hj : (fun x => A * (k x * q.inner x (z.val x) (B x))) =ᵐ[μ]
      (fun x => k x * normGradSqFun q u x) := by
    filter_upwards with x
    change A * (k x * q.inner x (A⁻¹ • B x) (B x)) = k x * q.inner x (B x) (B x)
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  refine ⟨((hpair z).1.const_mul A).congr hj, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  calc
    ⟪Y, Y⟫_ℝ = ⟪A • P z, Y⟫_ℝ := congrArg (fun v => ⟪v, Y⟫_ℝ) he
    _ = _ := by
      rw [real_inner_smul_left, (hpair z).2, ← integral_const_mul]
      exact integral_congr_ae hj

end DifferentialGeometry.PDE.RicciFlow
end
