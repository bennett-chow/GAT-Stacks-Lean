/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! # Actual weighted pairings on the native vector L² completion -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual completed cross pairing is the literal weighted original-volume integral. -/
theorem vectorL2Mul_pairing_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => φ x * g.inner x (U.val x) (V.val x))
      (riemannianVolumeMeasure I M g) ∧
    ⟪vectorL2Mul g φ hφ A hA ha (compactTangentTensorEquiv g U : TensorL2 1 0 g),
      (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, φ x * g.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M g := by
  have hi := (integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V).bdd_mul
      hφ.continuous.aestronglyMeasurable (ae_of_all _ ha)
  refine ⟨hi, ?_⟩
  rw [vectorL2Mul_core]
  change ⟪(vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support (compactTangentMul φ hφ U) : TensorL2 1 0 g),
    (vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support V : TensorL2 1 0 g)⟫_ℝ = _
  refine (inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support (compactTangentMul φ hφ U) V).trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (φ x • U.val x) (V.val x) = _
  rw [map_smul]
  rfl

/-- The value bound has coefficient one on the original completed vector norm. -/
theorem vectorL2Mul_pairing_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (a b : TensorL2 1 0 g) :
    |⟪vectorL2Mul g φ hφ A hA ha a, b⟫_ℝ| ≤ A * ‖a‖ * ‖b‖ := by
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (vectorL2Mul_bound g φ hφ A hA ha a) (norm_nonneg b))

/-- Real scalar multiplication is symmetric on the original vector L² space. -/
theorem vectorL2Mul_pairing_symm (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (a b : TensorL2 1 0 g) :
    ⟪vectorL2Mul g φ hφ A hA ha a, b⟫_ℝ = ⟪a, vectorL2Mul g φ hφ A hA ha b⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ a b
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro S T
  obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
  obtain ⟨V, rfl⟩ := (compactTangentTensorEquiv g).surjective T
  rw [(vectorL2Mul_pairing_core g φ hφ A hA ha U V).2, real_inner_comm,
    (vectorL2Mul_pairing_core g φ hφ A hA ha V U).2]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [g.symm]

/-- Nonnegative coefficients give nonnegative mass on every completed vector. -/
theorem vectorL2Mul_pairing_nonneg (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (hpos : ∀ x, 0 ≤ φ x) (a : TensorL2 1 0 g) :
    0 ≤ ⟪vectorL2Mul g φ hφ A hA ha a, a⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on a
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro U
  rw [(vectorL2Mul_pairing_core g φ hφ A hA ha U U).2]
  exact integral_nonneg fun x => mul_nonneg (hpos x) (metric_inner_self_nonneg g x _)

/-- Joint continuous bounded weights give joint scalar-pair continuity on the completion. -/
theorem vectorL2Mul_pairing_continuous
    {P : Type*} [TopologicalSpace P] (g : SmoothRiemannianMetric I M)
    (φ : P → M → ℝ) (hφ : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (φ t))
    (hc : Continuous (fun p : P × M => φ p.1 p.2))
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ t x, |φ t x| ≤ A) :
    Continuous (fun p : P × (TensorL2 1 0 g × TensorL2 1 0 g) =>
      ⟪vectorL2Mul g (φ p.1) (hφ p.1) A hA (ha p.1) p.2.1, p.2.2⟫_ℝ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let B (t : P) : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ :=
    (innerSL ℝ).comp (vectorL2Mul g (φ t) (hφ t) A hA (ha t))
  have hcore (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      Continuous (fun t => B t (compactTangentTensorEquiv g U : TensorL2 1 0 g)
        (compactTangentTensorEquiv g V : TensorL2 1 0 g)) := by
    have hm := TangentBundle.continuous_g_inner_of_smooth_sections g U.val V.val
    have hf : Continuous (fun p : P × M => φ p.1 p.2 * g.inner p.2 (U.val p.2) (V.val p.2)) :=
      hc.mul (hm.comp continuous_snd)
    have hh := continuousOn_integral_of_compact_support
      (μ := riemannianVolumeMeasure I M g) (s := (univ : Set P))
      (f := fun t x => φ t x * g.inner x (U.val x) (V.val x))
      (compactlySupportedSmoothTangentSections_support U) hf.continuousOn
      (fun t x _ hx => by
        have hz : U.val x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz, (g.inner x).map_zero₂, mul_zero])
    apply (continuousOn_univ.mp hh).congr
    intro t
    exact (vectorL2Mul_pairing_core g (φ t) (hφ t) A hA (ha t) U V).2.symm
  apply continuous_bilin_of_dense B
    (fun t a b => vectorL2Mul_pairing_bound g (φ t) (hφ t) A hA (ha t) a b)
    (denseRange_compactTangentTensorL2 g)
  rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
  exact hcore U V

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
