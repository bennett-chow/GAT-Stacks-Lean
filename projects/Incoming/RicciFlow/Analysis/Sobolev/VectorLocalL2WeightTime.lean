/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorTimeH1WeakCompactness
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic

/-! # Native local L2 weight families and their Bochner action -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Actual bounded smooth weights commute with native restriction; their native
local Bochner action is unique, bounded and preserves strong L2 convergence. -/
def nativeVectorLocalL2WeightTimeContract
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : ℝ × M → ℝ) {T : ℝ} (hT : 0 < T) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let pt := projIcc 0 T hT.le
  let R := (exists_unique_native_vector_open_L2_restriction g U).choose
  ∃ A : ℝ, ∃ hA : 0 ≤ A,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ A,
    let P := fun t : Icc (0 : ℝ) T => vectorL2Mul g (fun x => φ (t, x)) (hs t) A hA (ha t)
    let PU := fun t : Icc (0 : ℝ) T => vectorL2Mul q (fun x : U => φ (t, (x : M)))
      ((hs t).comp contMDiff_subtype_val) A hA (fun x => ha t x)
    Continuous P ∧ Continuous PU ∧
    (∀ t (a : TensorL2 1 0 g), R (P t a) = PU t (R a)) ∧
    ∃! B : timeL2 (TensorL2 1 0 q) T →L[ℝ] timeL2 (TensorL2 1 0 q) T,
      (∀ a, B a =ᵐ[timeMeasure T] fun r => PU (pt r) (a r)) ∧ ‖B‖ ≤ A ∧
      ∀ (s : ℕ → timeL2 (TensorL2 1 0 q) T) (u : timeL2 (TensorL2 1 0 q) T),
        Tendsto s atTop (𝓝 u) → Tendsto (fun n => B (s n)) atTop (𝓝 (B u))

open private inner_core from RicciFlow.Analysis.Integration.L2.VectorOpenExtension in
omit [I.Boundaryless] in
private lemma l2_weight_pair (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (u v : TensorL2 1 0 g) :
    ⟪vectorL2Mul g f hf A hA ha u, v⟫_ℝ =
      ⟪u, vectorL2Mul g f hf A hA ha v⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  rw [vectorL2Mul_core, vectorL2Mul_core, inner_core, inner_core]
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (f x • X.val x) (Y.val x) = g.inner x (X.val x) (f x • Y.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]

open private l2_mul_extension from RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison in
private lemma l2_weight_restrict (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (v : TensorL2 1 0 g) :
    let R := (exists_unique_native_vector_open_L2_restriction g U).choose
    R (vectorL2Mul g f hf A hA ha v) =
      vectorL2Mul (g.restrictOpen U) (fun x : U => f x)
        (hf.comp contMDiff_subtype_val) A hA (fun x => ha x) (R v) := by
  intro R
  let E₂ := (exists_unique_native_vector_open_extension g U).choose
  let P := vectorL2Mul g f hf A hA ha
  let PU := vectorL2Mul (g.restrictOpen U) (fun x : U => f x)
    (hf.comp contMDiff_subtype_val) A hA (fun x => ha x)
  have hp := (exists_unique_native_vector_open_L2_restriction g U).choose_spec.1.2.2.1
  apply ext_inner_right ℝ
  intro u
  calc
    ⟪R (P v), u⟫_ℝ = ⟪P v, E₂ u⟫_ℝ := hp _ _
    _ = ⟪v, P (E₂ u)⟫_ℝ := l2_weight_pair g f hf A hA ha _ _
    _ = ⟪v, E₂ (PU u)⟫_ℝ :=
      congrArg (fun a => ⟪v, a⟫_ℝ) (l2_mul_extension g U f hf A hA ha u)
    _ = ⟪R v, PU u⟫_ℝ := (hp _ _).symm
    _ = ⟪PU (R v), u⟫_ℝ :=
      (l2_weight_pair (g.restrictOpen U) (fun x : U => f x)
        (hf.comp contMDiff_subtype_val) A hA (fun x => ha x) _ _).symm

omit [I.Boundaryless] in
private lemma l2_difference_bound (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (fa : ∀ x, |f x| ≤ A) (ha : ∀ x, |h x| ≤ A)
    (hd : ∀ x, |f x - h x| ≤ δ) :
    ‖vectorL2Mul g f hf A hA fa - vectorL2Mul g h hh A hA ha‖ ≤ δ := by
  have he : vectorL2Mul g f hf A hA fa - vectorL2Mul g h hh A hA ha =
      vectorL2Mul g (fun x => f x - h x) (hf.sub hh) δ hδ hd := by
    apply vectorL2Mul_unique
    intro U
    simp only [sub_apply, vectorL2Mul_core]
    have hu : compactTangentMul (fun x => f x - h x) (hf.sub hh) U =
        compactTangentMul f hf U - compactTangentMul h hh U := by
      ext x
      exact sub_smul _ _ _
    simp only [hu, map_sub, UniformSpace.Completion.coe_sub]
  rw [he]
  exact vectorL2Mul_opNorm g _ _ δ hδ hd

open private uniform_small_difference from RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity in
/-- Common compact support gives actual native local L2 multiplier continuity and
its unique bounded Bochner action, compatible with native restriction. -/
theorem exists_native_vector_local_L2_weight_time
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {J : Set ℝ} (hJ : IsOpen J) (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J) :
    nativeVectorLocalL2WeightTimeContract g U φ hT := by
  unfold nativeVectorLocalL2WeightTimeContract
  intro _σU q pt R
  obtain ⟨A, _D, hA, _hD, hs, ha, _hb, _hW, _hWb, _hcore, _hforget⟩ :=
    exists_vectorH1Weight_continuous g hJ hφ hK hsupp hTJ
  refine ⟨A, hA, hs, ha, ?_⟩
  intro P PU
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 2 := by positivity
    have he := uniform_small_difference g hJ hφ hK (hTJ t.property) hδ
    have het := continuous_subtype_val.continuousAt.tendsto.eventually he
    filter_upwards [het] with r hr
    have hd : ∀ x, |φ (r, x) - φ (t, x)| ≤ ε / 2 := by
      intro x
      by_cases hx : x ∈ K
      · exact (hr x hx).1.le
      · have hr0 : φ (r, x) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => φ (r, y))
            (fun hz => hx (hsupp r (hTJ r.property) hz))
        have ht0 : φ (t, x) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => φ (t, y))
            (fun hz => hx (hsupp t (hTJ t.property) hz))
        rw [hr0, ht0, sub_self, abs_zero]
        exact hδ.le
    rw [dist_eq_norm]
    exact (l2_difference_bound g _ _ (hs r) (hs t) hA hδ.le (ha r) (ha t) hd).trans_lt
      (by linarith)
  have hres (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 g) : R (P t a) = PU t (R a) :=
    l2_weight_restrict g U _ (hs t) A hA (ha t) a
  let E₂ := (exists_unique_native_vector_open_extension g U).choose
  have hleft (a : TensorL2 1 0 q) : R (E₂ a) = a :=
    (exists_unique_native_vector_open_L2_restriction g U).choose_spec.1.2.2.2.1 a
  have heq (t : Icc (0 : ℝ) T) : PU t = R.comp ((P t).comp E₂.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro a
    exact (congrArg (PU t) (hleft a)).symm.trans (hres t (E₂ a)).symm
  have hPU : Continuous PU := by
    have hh : Continuous (fun t : Icc (0 : ℝ) T =>
        R.comp ((P t).comp E₂.toContinuousLinearMap)) :=
      (hP.clm_comp (continuous_const : Continuous
        (fun _t : Icc (0 : ℝ) T => E₂.toContinuousLinearMap))).const_clm_comp R
    exact hh.congr (fun t => (heq t).symm)
  let Aop := fun r => PU (pt r)
  have hAm : AEStronglyMeasurable Aop (timeMeasure T) :=
    (hPU.comp continuous_projIcc).aestronglyMeasurable
  let C : NNReal := ⟨A, hA⟩
  have hC : ∀ᵐ r ∂timeMeasure T, ‖Aop r‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun r => vectorL2Mul_opNorm q _ _ A hA (fun x => ha (pt r) x)
  let B := timeOp Aop hAm C hC
  refine ⟨hP, hPU, hres, B, ⟨?_, timeOp_norm_le Aop hAm C hC, ?_⟩, ?_⟩
  · intro a
    exact timeOp_apply_ae Aop hAm C hC a
  · intro s u hu
    exact (B.continuous.tendsto u).comp hu
  · intro B' hB'
    apply ContinuousLinearMap.ext
    intro a
    exact Lp.ext ((hB'.1 a).trans (timeOp_apply_ae Aop hAm C hC a).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
