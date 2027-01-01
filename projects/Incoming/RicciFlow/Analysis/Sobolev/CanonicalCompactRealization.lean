/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalPhysicalLength
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ScalarRelativeOrderIdeal
import RicciFlow.Analysis.Sobolev.OpenDomainTests
import RicciFlow.Analysis.Integration.L2.VectorOpenExtension

/-! # Compact vector realization and agreement on overlapping open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.VectorField
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Every compact smooth multiplier gives the actual compact vector in the completion. -/
def compactVectorRealization (q : SmoothRiemannianMetric I M) (u : TensorL2 1 0 q)
    (Y : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ →
    ∀ (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A),
      ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x, X.val x = χ x • Y x) ∧
        vectorL2Mul q χ hχ A hA ha u = (compactTangentTensorEquiv q X : TensorL2 1 0 q)

/-- Exact scalar identification implies compact vector realization. -/
def compactVectorRealizationContract (q : SmoothRiemannianMetric I M) : Prop :=
  ∀ (u : TensorL2 1 0 q) (Y : ∀ x : M, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) →
    (∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport ψ →
      ∀ (B : ℝ) (hB : 0 ≤ B)
        (hd : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ B),
      (fun x => q.inner x (gradFun q ψ x) (Y x)) =ᵐ[riemannianVolumeMeasure I M q]
        vectorL2GradientContraction q ψ ψ.contMDiff B hB hd u) →
    compactVectorRealization q u Y

/-- Equality of the actual doubly localized completed quotients gives pointwise agreement. -/
def compactVectorOverlapContract (q : SmoothRiemannianMetric I M) : Prop :=
  ∀ (U V : TopologicalSpace.Opens M) [SigmaCompactSpace U] [SigmaCompactSpace V]
    (ρ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ ρ → (∀ x, 0 < ρ x) →
    let q₁ := q.restrictOpen U
    let q₂ := q.restrictOpen V
    let E₁ := (exists_unique_native_vector_open_extension q U).choose
    let E₂ := (exists_unique_native_vector_open_extension q V).choose
    ∀ (u : TensorL2 1 0 q₁) (v : TensorL2 1 0 q₂)
      (Y : ∀ x : U, TangentSpace I x) (Z : ∀ x : V, TangentSpace I x),
      compactVectorRealization q₁ u Y → compactVectorRealization q₂ v Z →
      (∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), tsupport χ ⊆ (U : Set M) →
        tsupport χ ⊆ (V : Set M) → ∀ (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
          (ha : ∀ x, |χ x| ≤ A)
          (hf : ContMDiff I 𝓘(ℝ) ∞ (fun x : U => χ x / ρ x))
          (hg : ContMDiff I 𝓘(ℝ) ∞ (fun x : V => χ x / ρ x))
          (hb : ∀ x : U, |χ x / ρ x| ≤ B) (hd : ∀ x : V, |χ x / ρ x| ≤ B),
        let W := vectorL2Mul q χ hχ A hA ha
        W (E₁ (vectorL2Mul q₁ _ hf B hB hb u)) =
          W (E₂ (vectorL2Mul q₂ _ hg B hB hd v))) →
      ∀ (x : M) (hu : x ∈ U) (hv : x ∈ V),
        Y ⟨x, hu⟩ = Z ⟨x, hv⟩ ∧ (ρ x)⁻¹ • Y ⟨x, hu⟩ = (ρ x)⁻¹ • Z ⟨x, hv⟩

private lemma zero_of_contractions (q : SmoothRiemannianMetric I M)
    (w : TensorL2 1 0 q)
    (h : ∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport ψ →
      ∀ (B : ℝ) (hB : 0 ≤ B)
        (hd : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ B),
      vectorL2GradientContraction q ψ ψ.contMDiff B hB hd w = 0) : w = 0 := by
  have hb : MetricUniformEquivalentOn (univ : Set M) q q 1 := by
    refine ⟨le_rfl, ?_⟩
    intro x _ v
    simp
  let F := vectorL2MetricEquiv q q hb
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose
  have he := physical_length_of_scalar_identification q q hb w (fun _ => 0)
    (by
      intro ψ hc B hB hd
      rw [h ψ hc B hB hd]
      simpa only [map_zero] using! (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)).symm)
  have hn : N (F w) = 0 := by
    apply Lp.ext
    filter_upwards [he, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)] with x hx hz
    exact hx.symm.trans ((by simp : Real.sqrt (q.inner x 0 0) = (0 : ℝ)).trans hz.symm)
  have hnorm : ‖N (F w)‖ = ‖F w‖ :=
    ((VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose_spec.1.2.2.1 _).1
  apply F.injective
  rw [map_zero]
  exact norm_eq_zero.mp (hnorm.symm.trans (by rw [hn, norm_zero]))

open private contraction_multiplier from RicciFlow.Analysis.Sobolev.CoordinateH1Localization
open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

/-- The canonical density times any compact smooth multiplier is exactly the completed product. -/
theorem realize_compact_vector_products (q : SmoothRiemannianMetric I M) :
    compactVectorRealizationContract q := by
  intro u Y hY hid χ hχ hc A hA ha
  let X : compactlySupportedSmoothTangentSections (I := I) (M := M) :=
    ⟨⟨fun x => χ x • Y x, hχ.smul_section hY⟩, hc.smul_right⟩
  refine ⟨X, fun _ => rfl, sub_eq_zero.mp ?_⟩
  apply zero_of_contractions q
  intro ψ hψ B hB hd
  let D := vectorL2GradientContraction q ψ ψ.contMDiff B hB hd
  have hm : D (vectorL2Mul q χ hχ A hA ha u) = scalarLpMul q χ hχ A ha (D u) :=
    congrArg (fun f => f u) (contraction_multiplier q ψ B hB hd χ hχ A hA ha)
  have hχu : scalarLpMul q χ hχ A ha (D u) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => χ x * D u x := (mul_memLp q χ hχ A ha (Lp.memLp _)).coeFn_toLp
  rw [map_sub, sub_eq_zero]
  change D _ = _
  rw [hm, vectorL2GradientContraction_core]
  apply Lp.ext
  filter_upwards [hχu, hid ψ hψ B hB hd, (memLp_compactTangent_contraction q ψ ψ.contMDiff
    X).coeFn_toLp] with x hx he hz
  rw [hx, hz]
  change χ x * D u x = q.inner x (gradFun q ψ x) (χ x • Y x)
  rw [map_smul, smul_eq_mul, he]

private lemma extended_product (q : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] (u : TensorL2 1 0 (q.restrictOpen U))
    (Y : ∀ x : U, TangentSpace I x) (hY : compactVectorRealization (q.restrictOpen U) u Y)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A)
    (f : U → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    let E₀ := (exists_unique_native_vector_open_extension q U).choose
    ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x : U, X.val (x : M) = χ x • f x • Y x) ∧
      vectorL2Mul q χ hχ A hA ha (E₀ (vectorL2Mul (q.restrictOpen U) f hf B hB hb u)) =
        (compactTangentTensorEquiv q X : TensorL2 1 0 q) := by
  intro E₀
  obtain ⟨P, hp, he⟩ := hY f hf hc B hB hb
  obtain ⟨Q, hq, hh⟩ :=
    (exists_unique_native_vector_open_extension q U).choose_spec.1.1 P
  refine ⟨compactTangentMul χ hχ Q, ?_, ?_⟩
  · intro x
    change χ x • Q.val (x : M) = _
    rw [hq, extendOpenTangentField_apply, mfderiv_subtype_val_apply, hp]
    rfl
  · rw [he, hh, vectorL2Mul_core]

omit [I.Boundaryless] in
private lemma compact_pointwise (q : SmoothRiemannianMetric I M)
    (P Q : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (h : (compactTangentTensorEquiv q P : TensorL2 1 0 q) = compactTangentTensorEquiv q Q)
    (x : M) : P.val x = Q.val x := by
  let R := P - Q
  have he : (compactTangentTensorEquiv q R : TensorL2 1 0 q) = 0 := by
    rw [show R = P - Q from rfl, map_sub, UniformSpace.Completion.coe_sub, h, sub_self]
  let μ := riemannianVolumeMeasure I M q
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure q
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose
  have hn := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose_spec.1
  have hz : N 0 = 0 := norm_eq_zero.mp (by rw [(hn.2.2.1 0).1, norm_zero])
  have ha : N (compactTangentTensorEquiv q R) =ᵐ[μ]
      fun y => Real.sqrt (q.inner y (R.val y) (R.val y)) := by
    have hh := hn.2.1 (compactTangentTensorEquiv q R)
    simp only [compactTangentTensorEquiv_apply] at hh
    erw [reconstructVectorField_vectorCoreToTensor] at hh
    exact hh
  rw [he, hz] at ha
  have hc := (contMDiff_g_inner_of_smooth_sections q R.val R.val).continuous.sqrt
  have hx := congrFun (Measure.eq_of_ae_eq (ha.symm.trans (Lp.coeFn_zero ℝ 2 μ))
    hc continuous_zero) x
  apply sub_eq_zero.mp
  change R.val x = 0
  by_contra hne
  exact (Real.sqrt_pos.2 (q.pos x _ hne)).ne' hx

open private compact_cutoff from RicciFlow.Analysis.Sobolev.ScalarRelativeOrderIdeal

/-- A cutoff equal to one at the chosen point recovers the density and its quotient. -/
theorem compact_vector_overlap (q : SmoothRiemannianMetric I M) :
    compactVectorOverlapContract q := by
  classical
  unfold compactVectorOverlapContract
  intro U V sU sV ρ hρ hp q₁ q₂ E₁ E₂ u v Y Z hY hZ hcross x hu hv
  obtain ⟨χ, hχ, hc, hs, hone⟩ := compact_cutoff (I := I) (U ⊓ V)
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr ⟨hu, hv⟩)
  have hsU : tsupport χ ⊆ (U : Set M) := fun _ hy => (hs hy).1
  have hsV : tsupport χ ⊆ (V : Set M) := fun _ hy => (hs hy).2
  let f := fun y => χ y / ρ y
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hχ.div₀ hρ (fun y => (hp y).ne')
  have hfs : tsupport f ⊆ tsupport χ := by
    simp only [f, div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hfc : HasCompactSupport f := hc.of_isClosed_subset (isClosed_tsupport f) hfs
  have hU := restrict_compactTest U f hf hfc (hfs.trans hsU)
  have hV := restrict_compactTest V f hf hfc (hfs.trans hsV)
  obtain ⟨A, _, hA, _, ha, _⟩ := exists_scalarH1Mul_bounds_of_compactSupport q χ hχ hc
  obtain ⟨B, _, hB, _, hb, _⟩ := exists_scalarH1Mul_bounds_of_compactSupport q f hf hfc
  have e := hcross χ hχ hsU hsV A B hA hB ha hU.1 hV.1 (fun y => hb y) (fun y => hb y)
  obtain ⟨P, hp₁, he₁⟩ := extended_product q U u Y hY χ hχ A hA ha
    (fun y => f y) hU.1 hU.2.1 B hB (fun y => hb y)
  obtain ⟨Q, hp₂, he₂⟩ := extended_product q V v Z hZ χ hχ A hA ha
    (fun y => f y) hV.1 hV.2.1 B hB (fun y => hb y)
  have he := compact_pointwise q P Q (he₁.symm.trans (e.trans he₂)) x
  have hz := (hp₁ ⟨x, hu⟩).symm.trans (he.trans (hp₂ ⟨x, hv⟩))
  have hone' := hone x (mem_singleton x)
  change χ x • f x • Y ⟨x, hu⟩ = χ x • f x • Z ⟨x, hv⟩ at hz
  simp only [f, hone', one_div, one_smul] at hz
  exact ⟨(smul_right_injective (TangentSpace I x) (inv_ne_zero (hp x).ne')) hz, hz⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
