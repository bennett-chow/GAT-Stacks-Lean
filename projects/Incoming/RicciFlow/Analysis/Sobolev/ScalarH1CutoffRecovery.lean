/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.ScalarH1Truncation
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff

/-!
# Actual compact cutoff recovery of native scalar H¹ data

Vanishing physical cutoff energy recovers bounded native inputs as a whole sequence.
Actual native truncations and a strict diagonal recover arbitrary native inputs.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def compactData (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (∀ x, |φ x| ≤ p.1) ∧
      ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ p.2} :=
  let h := exists_scalarH1Mul_bounds_of_compactSupport g φ hs hc
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

/-- The canonical compact smooth multiplier, with its bounds derived internally. -/
def scalarH1CompactMul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 :=
  let d := compactData g φ hs hc
  scalarH1Mul g φ hs d.val.1 d.val.2 d.property.1 d.property.2.1
    d.property.2.2.1 d.property.2.2.2

/-- Any valid numerical bounds give the same compact multiplier. -/
theorem scalarH1CompactMul_eq (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    scalarH1CompactMul g φ hs hc = scalarH1Mul g φ hs A B hA hB ha hb := by
  exact scalarH1Mul_bounds_independent g φ hs _ _ A B _ _ _ _ hA hB ha hb

/-- Exact scalar realization of compact multiplication, for arbitrary native input. -/
theorem scalarH1CompactMul_scalar (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1CompactMul g φ hs hc a) x)
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => φ x * scalarH1ToL2 g a x) := by
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g φ hs _ _
    (compactData g φ hs hc).property.1 (compactData g φ hs hc).property.2.1
    (compactData g φ hs hc).property.2.2.1 (compactData g φ hs hc).property.2.2.2 a
  change (fun x => scalarH1ToL2 g (scalarH1Mul g φ hs _ _ _ _ _ _ a) x) =ᵐ[_] _
  rw [he]
  exact hp.coeFn_toLp

/-- The actual physical product rule for compact multiplication. -/
theorem scalarH1CompactMul_gradient (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1CompactMul g φ hs hc a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (φ x • scalarGlobalGradient g a x +
        scalarH1ToL2 g a x • gradFun g φ x : E)) :=
  scalarH1Mul_gradient g φ hs _ _ _ _ _ _ a

/-- Compact multiplication lands in each existing relative domain containing its support. -/
theorem scalarH1CompactMul_mem_relative (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (D : Set M) (hD : tsupport φ ⊆ D) (a : TensorH1Compl g 0 0) :
    scalarH1CompactMul g φ hs hc a ∈ scalarRelativeFormDomain g D :=
  scalarH1Mul_mem_relative g φ hs _ _ _ _ _ _ D hD a

/-- The scalar product law uniquely determines the compact multiplier. -/
theorem scalarH1CompactMul_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (U : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0)
    (hU : ∀ a, (fun x => scalarH1ToL2 g (U a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * scalarH1ToL2 g a x)) : U = scalarH1CompactMul g φ hs hc := by
  ext a
  exact scalarH1ToL2_injective g
    (Lp.ext ((hU a).trans (scalarH1CompactMul_scalar g φ hs hc a).symm))

private lemma compact_energy_terms (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) (a : TensorH1Compl g 0 0) :
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (gradFun g φ x) (gradFun g φ x)) (riemannianVolumeMeasure I M g) :=
  (scalarH1Mul_energy_terms g φ hs _ _ (compactData g φ hs hc).property.1
    (compactData g φ hs hc).property.2.1 (compactData g φ hs hc).property.2.2.1
    (compactData g φ hs hc).property.2.2.2 a).2

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma cutoff_weight_tendsto (μ : Measure M) (χ : ℕ → M → ℝ)
    (hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n)) (hr : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (q : M → ℝ) (hq : Integrable q μ) (hq0 : ∀ x, 0 ≤ q x) :
    (∀ n, Integrable (fun x => (χ n x - 1) ^ 2 * q x) μ) ∧
    Tendsto (fun n => ∫ x, (χ n x - 1) ^ 2 * q x ∂μ) atTop (𝓝 0) := by
  have hbound n : ∀ᵐ x ∂μ, ‖(χ n x - 1) ^ 2 * q x‖ ≤ q x := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hq0 x))]
    have ht := hr n x
    have hsqr : (χ n x - 1) ^ 2 ≤ 1 := by
      nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqr (hq0 x)
  have hm n : AEStronglyMeasurable (fun x => (χ n x - 1) ^ 2) μ :=
    (((hs n).continuous.sub continuous_const).pow 2).aestronglyMeasurable
  have hi n : Integrable (fun x => (χ n x - 1) ^ 2 * q x) μ :=
    hq.mono' ((hm n).mul hq.aestronglyMeasurable) (hbound n)
  refine ⟨hi, ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => (χ n x - 1) ^ 2 * q x) (f := fun _ => (0 : ℝ)) q
    (fun n => (hi n).aestronglyMeasurable) hq hbound ?_
  · simpa only [integral_zero] using h
  · filter_upwards with x
    have h := (((hl x).sub_const 1).pow 2).mul_const (q x)
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] using h

private lemma scalar_error_integral (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) (a : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g (scalarH1CompactMul g φ hs hc a - a)‖ ^ 2 =
      ∫ x, (φ x - 1) ^ 2 * (scalarH1ToL2 g a x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, map_sub]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (scalarH1CompactMul g φ hs hc a))
    (scalarH1ToL2 g a), scalarH1CompactMul_scalar g φ hs hc a] with x hs' hp
  simp only [hs', Pi.sub_apply, hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  ring

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_add_sq (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) ≤ 2 * g.inner x v v + 2 * g.inner x w w := by
  have h := metric_inner_self_nonneg g x (v - w)
  simp only [map_sub, sub_apply, map_add, add_apply] at h ⊢
  linarith

/-- Whole native H¹ recovery by the actual cutoff multipliers for an essentially bounded input. -/
theorem scalarH1CompactMul_tendsto_of_bounded (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hc : ∀ n, HasCompactSupport (χ n)) (hr : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))
      (riemannianVolumeMeasure I M g))
    (he : Tendsto (fun n => ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (a : TensorH1Compl g 0 0) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ C) :
    Tendsto (fun n => scalarH1CompactMul g (χ n) (hs n) (hc n) a) atTop (𝓝 a) := by
  let μ := riemannianVolumeMeasure I M g
  let b := fun n => scalarH1CompactMul g (χ n) (hs n) (hc n) a
  let u := scalarH1ToL2 g a
  let q := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  let e := fun n x => g.inner x
    (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x)
    (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x)
  have hscalar := cutoff_weight_tendsto μ χ hs hr hl (fun x => u x ^ 2)
    (Lp.memLp u).integrable_sq (fun x => sq_nonneg (u x))
  have hweight := cutoff_weight_tendsto μ χ hs hr hl q
    (scalarGlobalGradient_energy g a).1 (fun x => metric_inner_self_nonneg g x _)
  have herror n : (∫ x, e n x ∂μ) ≤
      2 * (∫ x, (χ n x - 1) ^ 2 * q x ∂μ) +
      2 * C ^ 2 * ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) ∂μ := by
    have hterm := compact_energy_terms g (χ n) (hs n) (hc n) a
    have hmul : (∫ x, u x ^ 2 *
        g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) ∂μ) ≤
        C ^ 2 * ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono_ae hterm ((hi n).const_mul _)
      filter_upwards [ha] with x hx
      have hb : u x ^ 2 ≤ C ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr hx
      exact mul_le_mul_of_nonneg_right hb (metric_inner_self_nonneg g x _)
    have hbound : (∫ x, e n x ∂μ) ≤
        2 * (∫ x, (χ n x - 1) ^ 2 * q x ∂μ) +
        2 * ∫ x, u x ^ 2 * g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hweight.1 n).const_mul 2) (hterm.const_mul 2)]
      apply integral_mono_ae (scalarGlobalGradient_sub_energy g (b n) a).1
        (((hweight.1 n).const_mul 2).add (hterm.const_mul 2))
      filter_upwards [scalarH1CompactMul_gradient g (χ n) (hs n) (hc n) a] with x hx
      change scalarGlobalGradient g (b n) x =
        χ n x • scalarGlobalGradient g a x + u x • gradFun g (χ n) x at hx
      change g.inner x (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x)
        (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x) ≤ _
      rw [hx]
      have halg : χ n x • scalarGlobalGradient g a x + u x • gradFun g (χ n) x -
          scalarGlobalGradient g a x =
          (χ n x - 1) • scalarGlobalGradient g a x + u x • gradFun g (χ n) x := by module
      rw [halg]
      convert metric_add_sq g x ((χ n x - 1) • scalarGlobalGradient g a x)
        (u x • gradFun g (χ n) x) using 1
      simp only [map_smul, smul_apply, smul_eq_mul, q, u, Pi.add_apply]
      ring
    linarith
  have he0 : Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0) := by
    have h := (hweight.2.const_mul 2).add (he.const_mul (2 * C ^ 2))
    apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _))
      herror
    simpa only [mul_zero, add_zero] using h
  have hn2 : Tendsto (fun n => ‖b n - a‖ ^ 2) atTop (𝓝 0) := by
    have h := hscalar.2.add he0
    have hn n : ‖b n - a‖ ^ 2 =
        (∫ x, (χ n x - 1) ^ 2 * u x ^ 2 ∂μ) + ∫ x, e n x ∂μ := by
      rw [(scalarGlobalGradient_sub_energy g (b n) a).2.2]
      rw [scalar_error_integral]
    simpa only [← hn, add_zero] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hn2
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, dist_eq_norm]
    using h

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_tendsto_of_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Lp.norm_toLp,
    ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h

private lemma native_metric_tendsto (g : SmoothRiemannianMetric I M)
    (B : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun n x => g.inner x
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
  have hm n := (scalarGlobalGradient_sub_energy g (B n) b).2.1
  apply eLpNorm_tendsto_of_integral_sq hm
  have hn : Tendsto (fun n => ‖B n - b‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hB.sub_const b).norm.pow 2
  have hi : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _)) _ hn
    intro n
    have h := (scalarGlobalGradient_sub_energy g (B n) b).2.2
    change ‖B n - b‖ ^ 2 = _ + ∫ x, q n x ∂μ at h
    linarith [sq_nonneg ‖scalarH1ToL2 g (B n - b)‖]
  simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hi

private lemma native_scalar_tendsto (g : SmoothRiemannianMetric I M)
    (B : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm
      (fun x => scalarH1ToL2 g (B n) x - scalarH1ToL2 g b x)
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hB)

/-- Native convergence controls the actual scalar and physical-gradient errors. -/
theorem scalarH1_tendsto_physical_errors (g : SmoothRiemannianMetric I M)
    (B : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm
      (fun x => scalarH1ToL2 g (B n) x - scalarH1ToL2 g b x)
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) :=
  ⟨native_scalar_tendsto g B b hB, native_metric_tendsto g B b hB⟩

/-- Cutoffs preserve an essential scalar bound without any finite-volume premise. -/
theorem scalarH1CompactMul_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hr : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (a : TensorH1Compl g 0 0)
    (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ C) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (scalarH1CompactMul g φ hs hc a) x| ≤ C := by
  filter_upwards [scalarH1CompactMul_scalar g φ hs hc a, ha] with x hx hb
  rw [hx, abs_mul, abs_of_nonneg (hr x).1]
  exact (mul_le_mul_of_nonneg_left hb (hr x).1).trans
    (by simpa using mul_le_mul_of_nonneg_right (hr x).2 hC)

/-- Actual truncations and a strictly increasing cutoff diagonal recover every native input. -/
theorem exists_scalarH1CompactMul_strict_diagonal (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hc : ∀ n, HasCompactSupport (χ n)) (hr : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))
      (riemannianVolumeMeasure I M g))
    (he : Tendsto (fun n => ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (a : TensorH1Compl g 0 0) :
    let rad : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    let trunc := fun n => scalarH1Truncation g (rad n) a
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n, ‖scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n)) (trunc n) -
        trunc n‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n))
        (trunc n)) atTop (𝓝 a) := by
  dsimp only
  let rad : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  let trunc := fun n => scalarH1Truncation g (rad n) a
  have hb n : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (trunc n) x| ≤ (n : ℝ) + 1 := by
    obtain ⟨_, _, _, _, _, hb, _⟩ := scalarH1Truncation_spec g (rad n) a
    exact hb
  have ht n := scalarH1CompactMul_tendsto_of_bounded g χ hs hc hr hl hi he
    (trunc n) ((n : ℝ) + 1) (by positivity) (hb n)
  have hev n : ∀ᶠ k in atTop,
      ‖scalarH1CompactMul g (χ k) (hs k) (hc k) (trunc n) - trunc n‖ ≤
        1 / ((n : ℝ) + 1) := by
    have hn := (ht n).sub_const (trunc n) |>.norm
    have hz : Tendsto (fun k =>
        ‖scalarH1CompactMul g (χ k) (hs k) (hc k) (trunc n) - trunc n‖)
        atTop (𝓝 (0 : ℝ)) := by simpa using hn
    exact (hz.eventually (gt_mem_nhds (by positivity : 0 < 1 / ((n : ℝ) + 1)))).mono
      (fun _ h => h.le)
  obtain ⟨k, hk, hkn⟩ := extraction_forall_of_eventually hev
  refine ⟨k, hk, hkn, ?_⟩
  have htr := (scalarH1Truncation_tendsto g a).2.1
  have hn : Tendsto (fun n => ‖trunc n - a‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (htr.sub_const a).norm
  have hrec : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun n =>
      ‖scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n)) (trunc n) - a‖)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [add_zero] using hrec.add hn)
    calc
      _ ≤ ‖scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n)) (trunc n) -
          trunc n‖ + ‖trunc n - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / ((n : ℝ) + 1) + ‖trunc n - a‖ := add_le_add (hkn n) le_rfl
  simpa only [dist_eq_norm] using hz

/-- The raw scalar product is compactly supported inside the actual multiplier support. -/
theorem scalarH1CompactMul_support (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hc : HasCompactSupport φ) (a : TensorH1Compl g 0 0) :
    HasCompactSupport (fun x => φ x * scalarH1ToL2 g a x) ∧
      tsupport (fun x => φ x * scalarH1ToL2 g a x) ⊆ tsupport φ :=
  ⟨hc.mul_right, tsupport_mul_subset_left⟩

/-- Whole bounded-input recovery includes both actual physical errors. -/
theorem scalarH1CompactMul_tendsto_physical_of_bounded (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hc : ∀ n, HasCompactSupport (χ n)) (hr : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))
      (riemannianVolumeMeasure I M g))
    (he : Tendsto (fun n => ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (a : TensorH1Compl g 0 0) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ C) :
    let b := fun n => scalarH1CompactMul g (χ n) (hs n) (hc n) a
    Tendsto b atTop (𝓝 a) ∧
    Tendsto (fun n => eLpNorm (fun x => χ n x * scalarH1ToL2 g a x - scalarH1ToL2 g a x)
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (b n) x - scalarGlobalGradient g a x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let b := fun n => scalarH1CompactMul g (χ n) (hs n) (hc n) a
  have hb := scalarH1CompactMul_tendsto_of_bounded g χ hs hc hr hl hi he a C hC ha
  have h := scalarH1_tendsto_physical_errors g b a hb
  refine ⟨hb, ?_, h.2⟩
  have heq n : eLpNorm (fun x => scalarH1ToL2 g (b n) x - scalarH1ToL2 g a x)
      2 (riemannianVolumeMeasure I M g) =
      eLpNorm (fun x => χ n x * scalarH1ToL2 g a x - scalarH1ToL2 g a x)
        2 (riemannianVolumeMeasure I M g) := by
    apply eLpNorm_congr_ae
    filter_upwards [scalarH1CompactMul_scalar g (χ n) (hs n) (hc n) a] with x hx
    rw [hx]
  simpa only [heq] using h.1

/-- The actual finite-energy proper-exhaustion cutoffs recover bounded inputs and,
after actual truncation and a strict diagonal, arbitrary native inputs. -/
theorem exists_scalarH1_cutoff_recovery_of_proper (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (hproper : IsProperMap ell)
    (henergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g)) :
    ∃ (C : ℝ) (χ : ℕ → M → ℝ) (hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
      (hc : ∀ n, HasCompactSupport (χ n)),
      0 < C ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ (n : ℕ) x, ell x ≤ (n : ℝ) + 1 → χ n x = 1) ∧
      (∀ n, tsupport (χ n) ⊆ {x | ell x ≤ 2 * ((n : ℝ) + 1)}) ∧
      (∀ n, Integrable (fun x => g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))
        (riemannianVolumeMeasure I M g)) ∧
      (∀ n, (∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)
        ∂riemannianVolumeMeasure I M g) ≤ C / ((n : ℝ) + 1) ^ 2 *
          ∫ x, g.inner x (gradFun g ell x) (gradFun g ell x) ∂riemannianVolumeMeasure I M g) ∧
      (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ x, g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) ∧
      (∀ (a : TensorH1Compl g 0 0) (D : ℝ), 0 ≤ D →
        (∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ D) →
        Tendsto (fun n => scalarH1CompactMul g (χ n) (hs n) (hc n) a) atTop (𝓝 a)) ∧
      (∀ a : TensorH1Compl g 0 0,
        let trunc := fun (n : ℕ) => scalarH1Truncation g ⟨(n : ℝ) + 1, by positivity⟩ a
        ∃ k : ℕ → ℕ, StrictMono k ∧
          (∀ n, ‖scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n)) (trunc n) -
            trunc n‖ ≤ 1 / ((n : ℝ) + 1)) ∧
          Tendsto (fun n => scalarH1CompactMul g (χ (k n)) (hs (k n)) (hc (k n))
            (trunc n)) atTop (𝓝 a)) := by
  obtain ⟨C, χ, hC, hk, hl, he, _⟩ :=
    Sobolev.IntrinsicLp.exists_scalar_cutoffs_of_finite_energy_proper g ell hell hpos
      hproper henergy
  let hs := fun n => (hk n).1
  let hc := fun n => (hk n).2.1
  have hr := fun n => (hk n).2.2.1
  have hi := fun n => (hk n).2.2.2.2.2.1
  refine ⟨C, χ, hs, hc, hC, hr, (fun n => (hk n).2.2.2.1),
    (fun n => (hk n).2.2.2.2.1), hi, (fun n => (hk n).2.2.2.2.2.2.2), hl, he, ?_, ?_⟩
  · intro a D hD ha
    exact scalarH1CompactMul_tendsto_of_bounded g χ hs hc hr hl hi he a D hD ha
  · exact exists_scalarH1CompactMul_strict_diagonal g χ hs hc hr hl hi he

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
