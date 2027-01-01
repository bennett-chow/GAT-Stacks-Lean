/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorSupportedH1Localization
import RicciFlow.Analysis.Sobolev.NestedLocalMetricTransport
import RicciFlow.Analysis.Sobolev.OpenMetricTransport
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Fixed-observation native H1 metric comparison -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Localization inside a fixed observation open commutes with actual metric
transport and zero extension; only the observation bounds enter its norm comparison. -/
def nativeFixedLocalH1ComparisonContract
    (q g : SmoothRiemannianMetric I M) (U V : TopologicalSpace.Opens M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (hsupp : tsupport φ ⊆ (V : Set M)) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let qU := q.restrictOpen U
  let gU := g.restrictOpen U
  let qV := q.restrictOpen V
  let gV := g.restrictOpen V
  let φU := fun x : U => φ (x : M)
  let hs := hφ.comp contMDiff_subtype_val
  let L := (exists_unique_vectorH1_cutoff_localization q V φ hφ
    A B hA hB ha hb hsupp).choose
  ∀ {CU CV KU KV : ℝ}
    (hmU : MetricUniformEquivalentOn (univ : Set U) qU gU CU)
    (hcU : VectorConnectionBound qU gU KU)
    (hmV : MetricUniformEquivalentOn (univ : Set V) qV gV CV)
    (hcV : VectorConnectionBound qV gV KV)
    (Bg : ℝ) (hBg : 0 ≤ Bg)
    (hbg : ∀ x, Real.sqrt (gU.inner x (gradFun gU φU x) (gradFun gU φU x)) ≤ Bg),
    let HU := vectorH1MetricEquiv qU gU hmU hcU
    let HV := vectorH1MetricEquiv qV gV hmV hcV
    let P := vectorH1Mul gU φU hs A Bg hA hBg (fun x => ha x) hbg
    let Q := Real.sqrt (CV ^ Module.finrank ℝ E) *
      (CV + 2 * (Module.finrank ℝ E : ℝ) * CV ^ 2 * (1 + KV ^ 2))
    ∀ a : TensorH1Compl qU 1 0,
      let v := L (vectorOpenH1Isometry q U a)
      vectorOpenH1Isometry g V (HV v) = vectorOpenH1Isometry g U (P (HU a)) ∧
      ‖HV v‖ = ‖P (HU a)‖ ∧ ‖v‖ ^ 2 ≤ Q * ‖P (HU a)‖ ^ 2

private lemma l2_mul_extension (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    let E₂ := (exists_unique_native_vector_open_extension q U).choose
    ∀ a : TensorL2 1 0 (q.restrictOpen U),
      vectorL2Mul q φ hφ A hA ha (E₂ a) = E₂
        (vectorL2Mul (q.restrictOpen U) (fun x : U => φ x)
          (hφ.comp contMDiff_subtype_val) A hA (fun x => ha x) a) := by
  classical
  intro E₂ a
  refine (denseRange_compactTangentTensorL2 (q.restrictOpen U)).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  obtain ⟨Y, hY, heY⟩ := (exists_unique_native_vector_open_extension q U).choose_spec.1.1 X
  obtain ⟨Z, hZ, heZ⟩ := (exists_unique_native_vector_open_extension q U).choose_spec.1.1
    (compactTangentMul (fun x : U => φ x) (hφ.comp contMDiff_subtype_val) X)
  have hz : Z = compactTangentMul φ hφ Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    rw [hZ]
    change extendOpenTangentField U (compactTangentMul (fun x : U => φ x)
      (hφ.comp contMDiff_subtype_val) X).val x = φ x • Y.val x
    rw [hY]
    by_cases hx : x ∈ U
    · rw [show x = (↑(⟨x, hx⟩ : U) : M) from rfl,
        extendOpenTangentField_apply, extendOpenTangentField_apply,
        mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
      rfl
    · simp only [extendOpenTangentField, dite_eq_right hx, smul_zero]
  rw [heY, vectorL2Mul_core, vectorL2Mul_core, heZ, hz]

private lemma h1_mul_extension (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (hbU : ∀ x : U, Real.sqrt ((q.restrictOpen U).inner x
      (gradFun (q.restrictOpen U) (fun y : U => φ y) x)
      (gradFun (q.restrictOpen U) (fun y : U => φ y) x)) ≤ B)
    (a : TensorH1Compl (q.restrictOpen U) 1 0) :
    vectorH1Mul q φ hφ A B hA hB ha hb (vectorOpenH1Isometry q U a) =
      vectorOpenH1Isometry q U
        (vectorH1Mul (q.restrictOpen U) (fun x : U => φ x)
          (hφ.comp contMDiff_subtype_val) A B hA hB (fun x => ha x) hbU a) := by
  let E₂ := (exists_unique_native_vector_open_extension q U).choose
  have he := ((exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2 E₂
    (exists_unique_native_vector_open_extension q U).choose_spec.1.1).1
  change ∀ u, TensorH1ComplToTensorL2 q 1 0 (vectorOpenH1Isometry q U u) =
    E₂ (TensorH1ComplToTensorL2 (q.restrictOpen U) 1 0 u) at he
  apply vectorH1ToTensorL2_injective q
  have hg := DFunLike.congr_fun (vectorH1Mul_toL2 q φ hφ A B hA hB ha hb)
    (vectorOpenH1Isometry q U a)
  have hu := DFunLike.congr_fun (vectorH1Mul_toL2 (q.restrictOpen U) (fun x : U => φ x)
    (hφ.comp contMDiff_subtype_val) A B hA hB (fun x => ha x) hbU) a
  simp only [ContinuousLinearMap.comp_apply] at hg hu
  rw [hg, he, l2_mul_extension q U φ hφ A hA ha, he, hu]

private lemma h1_mul_metric (q g : SmoothRiemannianMetric I M) {C K : ℝ}
    (hm : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hc : VectorConnectionBound q g K)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (hd : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ D)
    (a : TensorH1Compl q 1 0) :
    vectorH1MetricEquiv q g hm hc (vectorH1Mul q φ hφ A B hA hB ha hb a) =
      vectorH1Mul g φ hφ A D hA hD ha hd (vectorH1MetricEquiv q g hm hc a) := by
  have hl (u : TensorL2 1 0 q) :
      vectorL2MetricEquiv q g hm (vectorL2Mul q φ hφ A hA ha u) =
        vectorL2Mul g φ hφ A hA ha (vectorL2MetricEquiv q g hm u) := by
    refine (denseRange_compactTangentTensorL2 q).induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    rw [vectorL2Mul_core, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent,
      vectorL2Mul_core]
  have ht (u : TensorH1Compl q 1 0) :
      TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hm hc u) =
        vectorL2MetricEquiv q g hm (TensorH1ComplToTensorL2 q 1 0 u) :=
    DFunLike.congr_fun (vectorH1MetricEquiv_toL2 q g hm hc) u
  have hq (u : TensorH1Compl q 1 0) :
      TensorH1ComplToTensorL2 q 1 0 (vectorH1Mul q φ hφ A B hA hB ha hb u) =
        vectorL2Mul q φ hφ A hA ha (TensorH1ComplToTensorL2 q 1 0 u) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q φ hφ A B hA hB ha hb) u
  have hg (u : TensorH1Compl g 1 0) :
      TensorH1ComplToTensorL2 g 1 0 (vectorH1Mul g φ hφ A D hA hD ha hd u) =
        vectorL2Mul g φ hφ A hA ha (TensorH1ComplToTensorL2 g 1 0 u) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 g φ hφ A D hA hD ha hd) u
  apply vectorH1ToTensorL2_injective g
  rw [ht, hq, hg, ht, hl]

/-- Actual supported localization uses only the fixed observation metric constants. -/
theorem native_fixed_local_H1_comparison
    (q g : SmoothRiemannianMetric I M) (U V : TopologicalSpace.Opens M)
    (hVU : V ≤ U) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (hsupp : tsupport φ ⊆ (V : Set M)) :
    nativeFixedLocalH1ComparisonContract q g U V φ hφ A B hA hB ha hb hsupp := by
  unfold nativeFixedLocalH1ComparisonContract
  intro _σU _σV qU gU qV gV φU hs L CU CV KU KV hmU hcU hmV hcV Bg hBg hbg HU HV P Q a v
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  have hbU : ∀ x : U,
      Real.sqrt (qU.inner x (gradFun qU φU x) (gradFun qU φU x)) ≤ B := by
    intro x
    dsimp only [qU, φU]
    have hg := gradFun_restrictOpen q U φ x
      (hφ.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hg
    rw [SmoothRiemannianMetric.restrictOpen_inner, hg]
    exact hb x
  have hsu : tsupport φU ⊆ (W : Set U) := by
    have hh := (continuous_subtype_val : Continuous (Subtype.val : U → M)).closure_preimage_subset
      (Function.support φ)
    intro x hx
    exact hsupp (hh hx)
  let Lw := (exists_unique_vectorH1_cutoff_localization qU W φU hs
    A B hA hB (fun x => ha x) hbU hsu).choose
  let z := Lw a
  let Kq := (exists_unique_native_nested_vector_H1_transport q hVU).choose
  let Kg := (exists_unique_native_nested_vector_H1_transport g hVU).choose
  have hz : vectorOpenH1Isometry qU W z =
      vectorH1Mul qU φU hs A B hA hB (fun x => ha x) hbU a :=
    (exists_unique_vectorH1_cutoff_localization qU W φU hs
      A B hA hB (fun x => ha x) hbU hsu).choose_spec.1.1 a
  have hv : v = Kq z := by
    apply (vectorOpenH1Isometry q V).injective
    change vectorOpenH1Isometry q V (L (vectorOpenH1Isometry q U a)) = _
    rw [(exists_unique_vectorH1_cutoff_localization q V φ hφ
      A B hA hB ha hb hsupp).choose_spec.1.1]
    rw [h1_mul_extension q U φ hφ A B hA hB ha hb hbU]
    have he := (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.2.2.2.2.2 z
    exact (congrArg (vectorOpenH1Isometry q U) hz).symm.trans he.symm
  obtain ⟨hmW, hcW, _⟩ := exists_native_open_metric_transport qU gU hmU hcU W
  let HW := vectorH1MetricEquiv (qU.restrictOpen W) (gU.restrictOpen W) hmW hcW
  have ht : HV (Kq z) = Kg (HW z) :=
    (native_nested_local_metric_transport q g hVU hmV hmW hcV hcW).2.1 z
  have he : vectorOpenH1Isometry g V (HV v) = vectorOpenH1Isometry g U (P (HU a)) := by
    rw [hv, ht]
    have hn : vectorOpenH1Isometry g V (Kg (HW z)) =
        vectorOpenH1Isometry g U (vectorOpenH1Isometry gU W (HW z)) :=
      (exists_unique_native_nested_vector_H1_transport g hVU).choose_spec.1.2.2.2.2.2 (HW z)
    rw [hn]
    have hx := vectorH1MetricEquiv_openExtension qU gU hmU hcU W hmW hcW z
    change HU (vectorOpenH1Isometry qU W z) = vectorOpenH1Isometry gU W (HW z) at hx
    rw [← hx, hz]
    exact congrArg (vectorOpenH1Isometry g U)
      (h1_mul_metric qU gU hmU hcU φU hs A B Bg hA hB hBg (fun x => ha x) hbU hbg a)
  have hn : ‖HV v‖ = ‖P (HU a)‖ := by
    have hh := congrArg norm he
    simpa only [(vectorOpenH1Isometry g V).norm_map,
      (vectorOpenH1Isometry g U).norm_map] using hh
  refine ⟨he, hn, ?_⟩
  have hbound := (vectorH1MetricEquiv_norm_sq_le qV gV hmV hcV).2 (HV v)
  rw [ContinuousLinearEquiv.symm_apply_apply, hn] at hbound
  exact hbound

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
