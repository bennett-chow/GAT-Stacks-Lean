/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacianMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutoff approximation in the native scalar weak-Laplacian graph

Explicit physical cutoff bounds and pointwise limits give native H¹ and L²
limits. Geometric construction of the cutoffs is a separate input.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.L2

private lemma weighted_square_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : ℕ → X → ℝ) (q : X → ℝ) (hq : Integrable q μ) (hq0 : ∀ x, 0 ≤ q x)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n x, |w n x| ≤ K)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => (w n x) ^ 2 * q x) μ) ∧
    Tendsto (fun n => ∫ x, (w n x) ^ 2 * q x ∂μ) atTop (𝓝 0) := by
  have hm n : AEStronglyMeasurable (fun x => (w n x) ^ 2 * q x) μ :=
    ((hw n).pow 2).mul hq.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖(w n x) ^ 2 * q x‖ ≤ K ^ 2 * q x := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hq0 x))]
    apply mul_le_mul_of_nonneg_right _ (hq0 x)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (w n x)) hK).mpr (hb n x)
  refine ⟨fun n => (hq.const_mul (K ^ 2)).mono' (hm n) (hbound n), ?_⟩
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => (w n x) ^ 2 * q x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      ((hl x).pow 2).mul_const (q x)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x => K ^ 2 * q x)
      hm (hq.const_mul (K ^ 2)) hbound hp

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lp_zero_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : ℕ → X → ℝ) (hv : ∀ n, MemLp (v n) 2 μ)
    (hl : Tendsto (fun n => ∫ x, (v n x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hl
  simpa only [Function.comp_def, ← raw_norm_sq (hv _), Real.sqrt_sq_eq_abs,
    abs_norm, Real.sqrt_zero, sub_zero] using hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_add_sq (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) ≤ 2 * g.inner x v v + 2 * g.inner x w w := by
  have h := metric_inner_self_nonneg g x (v - w)
  simp only [map_sub, sub_apply, map_add, add_apply] at h ⊢
  linarith

private lemma gradient_length_measurable (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    AEStronglyMeasurable (fun x => Real.sqrt (g.inner x
      (gradFun g φ x) (gradFun g φ x))) (riemannianVolumeMeasure I M g) :=
  (Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g
      (gradG g ⟨φ, hφ⟩) (gradG g ⟨φ, hφ⟩))).aestronglyMeasurable

variable (g : SmoothRiemannianMetric I M) (χ : ℕ → M → ℝ)
  (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n)) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
  (ha : ∀ n x, |χ n x| ≤ A)
  (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
  (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
  (hglim : ∀ x, Tendsto (fun n => Real.sqrt
    (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))) atTop (𝓝 0))

omit [I.Boundaryless] in
include hχ A hA ha hχlim in
private lemma value_error_limit (q : M → ℝ) (hq : Integrable q (riemannianVolumeMeasure I M g))
    (hq0 : ∀ x, 0 ≤ q x) :
    (∀ n, Integrable (fun x => (χ n x - 1) ^ 2 * q x) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, (χ n x - 1) ^ 2 * q x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0) := by
  apply weighted_square_limit (fun n x => χ n x - 1) q hq hq0
    (fun n => (hχ n).continuous.aestronglyMeasurable.sub aestronglyMeasurable_const)
    (A + 1) (by positivity)
  · intro n x
    calc
      |χ n x - 1| ≤ |χ n x| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ A + 1 := by simpa only [abs_one] using add_le_add (ha n x) (le_refl (1 : ℝ))
  · intro x
    simpa only [sub_self] using (hχlim x).sub_const 1

include hχlim hglim in
/-- The actual canonical gradient error of cutoff multiplication has vanishing
integral, using only value/gradient bounds and pointwise limits. -/
theorem scalarH1Mul_cutoff_gradient_integral_tendsto (a : TensorH1Compl g 0 0) :
    Tendsto (fun n => ∫ x, g.inner x
      (scalarGlobalGradient g (scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a) x -
        scalarGlobalGradient g a x)
      (scalarGlobalGradient g (scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a) x -
        scalarGlobalGradient g a x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let an := fun n => scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a
  let G := scalarGlobalGradient g a
  let u : M → ℝ := fun x => scalarH1ToL2 g a x
  let q := fun n x => g.inner x (scalarGlobalGradient g (an n) x - G x)
    (scalarGlobalGradient g (an n) x - G x)
  let p := fun n x => (χ n x - 1) ^ 2 * g.inner x (G x) (G x)
  let r := fun n x => (Real.sqrt (g.inner x (gradFun g (χ n) x)
    (gradFun g (χ n) x))) ^ 2 * (u x) ^ 2
  have hp := value_error_limit g χ hχ A hA ha hχlim
    (fun x => g.inner x (G x) (G x)) (scalarGlobalGradient_energy g a).1
    (fun x => metric_inner_self_nonneg g x _)
  have hu : Integrable (fun x => (u x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.memLp (scalarH1ToL2 g a)).aestronglyMeasurable).mp
      (Lp.memLp (scalarH1ToL2 g a))
  have hr := weighted_square_limit
    (fun n x => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
    (fun x => (u x) ^ 2) hu (fun x => sq_nonneg (u x))
    (fun n => gradient_length_measurable g (χ n) (hχ n)) B hB
    (fun n x => by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hb n x) hglim
  have hq n : Integrable (q n) μ := (scalarGlobalGradient_sub_energy g (an n) a).1
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, q n x ≤ 2 * p n x + 2 * r n x := by
    filter_upwards [scalarH1Mul_gradient g (χ n) (hχ n) A B hA hB (ha n) (hb n) a]
      with x hx
    change scalarGlobalGradient g (an n) x = χ n x • G x + u x • gradFun g (χ n) x at hx
    dsimp only [q]
    rw [hx]
    have hv : χ n x • G x + u x • gradFun g (χ n) x - G x =
        (χ n x - 1) • G x + u x • gradFun g (χ n) x := by
      rw [sub_smul, one_smul]
      abel
    rw [hv]
    have hh := metric_add_sq g x ((χ n x - 1) • G x) (u x • gradFun g (χ n) x)
    dsimp only [p, r]
    rw [Real.sq_sqrt (metric_inner_self_nonneg g x _)]
    convert hh using 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  change Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0)
  apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _))
    (fun n => ?_)
    (by simpa only [mul_zero, add_zero] using (hp.2.const_mul 2).add (hr.2.const_mul 2))
  calc
    (∫ x, q n x ∂μ) ≤ ∫ x, 2 * p n x + 2 * r n x ∂μ :=
      integral_mono_ae (hq n) (((hp.1 n).const_mul 2).add ((hr.1 n).const_mul 2)) (hbound n)
    _ = 2 * (∫ x, p n x ∂μ) + 2 * (∫ x, r n x ∂μ) := by
      rw [integral_add ((hp.1 n).const_mul 2) ((hr.1 n).const_mul 2),
        integral_const_mul, integral_const_mul]

include hχlim hglim in
/-- Physical mass and gradient errors have finite integrals, the exact native H¹
norm decomposition, and separate whole-sequence integral limits. -/
theorem scalarH1Mul_cutoff_energy (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let an := fun n => scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a
    let m := fun n x => ((χ n x - 1) * scalarH1ToL2 g a x) ^ 2
    let q := fun n x => g.inner x
      (scalarGlobalGradient g (an n) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (an n) x - scalarGlobalGradient g a x)
    (∀ n, Integrable (m n) μ ∧ Integrable (q n) μ ∧
      MemLp (fun x => Real.sqrt (q n x)) 2 μ ∧
      ‖scalarH1ToL2 g (an n - a)‖ ^ 2 = ∫ x, m n x ∂μ ∧
      ‖an n - a‖ ^ 2 = (∫ x, m n x ∂μ) + ∫ x, q n x ∂μ) ∧
    Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let an := fun n => scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a
  let m := fun n x => ((χ n x - 1) * scalarH1ToL2 g a x) ^ 2
  have hu : Integrable (fun x => (scalarH1ToL2 g a x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.memLp (scalarH1ToL2 g a)).aestronglyMeasurable).mp
      (Lp.memLp (scalarH1ToL2 g a))
  have hm := value_error_limit g χ hχ A hA ha hχlim
    (fun x => (scalarH1ToL2 g a x) ^ 2) hu (fun x => sq_nonneg _)
  refine ⟨?_, ?_, scalarH1Mul_cutoff_gradient_integral_tendsto g χ hχ A B hA hB
    ha hb hχlim hglim a⟩
  · intro n
    have hg := scalarGlobalGradient_sub_energy g (an n) a
    have hs : (fun x => scalarH1ToL2 g (an n - a) x) =ᵐ[μ]
        (fun x => (χ n x - 1) * scalarH1ToL2 g a x) := by
      obtain ⟨hp, he⟩ := scalarH1Mul_scalar g (χ n) (hχ n) A B hA hB (ha n) (hb n) a
      have hrep : (fun x => scalarH1ToL2 g (an n) x) =ᵐ[μ]
          (fun x => χ n x * scalarH1ToL2 g a x) := by
        change (fun x => scalarH1ToL2 g
          (scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a) x) =ᵐ[μ] _
        rw [he]
        exact hp.coeFn_toLp
      simp only [map_sub]
      filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (an n)) (scalarH1ToL2 g a), hrep]
        with x hx hy
      rw [hx, Pi.sub_apply, hy]
      ring
    have hn : ‖scalarH1ToL2 g (an n - a)‖ ^ 2 = ∫ x, m n x ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    refine ⟨?_, hg.1, hg.2.1, hn, ?_⟩
    · simpa only [mul_pow] using hm.1 n
    · simpa only [hn] using hg.2.2
  · simpa only [mul_pow] using hm.2

include hχlim hglim in
/-- Every native scalar H¹ element is recovered by the whole cutoff sequence. -/
theorem scalarH1Mul_cutoff_tendsto (a : TensorH1Compl g 0 0) :
    Tendsto (fun n => scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a)
      atTop (𝓝 a) := by
  let an := fun n => scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a
  have he := scalarH1Mul_cutoff_energy g χ hχ A B hA hB ha hb hχlim hglim a
  have hs : Tendsto (fun n => ‖an n - a‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hl := he.2.1.add he.2.2
    simp only [add_zero] at hl
    exact hl.congr' (Eventually.of_forall (fun n => (he.1 n).2.2.2.2.symm))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

include hχlim hglim in
/-- Scalar L² convergence through the existing canonical realization. -/
theorem scalarH1Mul_cutoff_scalar_tendsto (a : TensorH1Compl g 0 0) :
    Tendsto (fun n => scalarH1ToL2 g
      (scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a)) atTop
      (𝓝 (scalarH1ToL2 g a)) :=
  (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp
    (scalarH1Mul_cutoff_tendsto g χ hχ A B hA hB ha hb hχlim hglim a)

variable (C : ℝ) (hC : 0 ≤ C)
  (hc : ∀ n x, |ΔG g ⟨χ n, hχ n⟩ x| ≤ C)
  (hΔlim : ∀ x, Tendsto (fun n => ΔG g ⟨χ n, hχ n⟩ x) atTop (𝓝 0))

include A B C hA hB hC ha hb hc hχlim hglim hΔlim in
/-- Every literal product-Laplacian error is integrable in square and converges
in scalar L². The input pair need not satisfy a weak equation. -/
theorem scalarWeakLaplacian_cutoff_errors (a : TensorH1Compl g 0 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    let F := fun n => scalarWeakLaplacianProductRHS g (χ n) (hχ n) a f
    let e₀ := fun n x => (χ n x - 1) * f x
    let e₁ := fun n x => 2 * g.inner x (gradFun g (χ n) x) (scalarGlobalGradient g a x)
    let e₂ := fun n x => scalarH1ToL2 g a x * ΔG g ⟨χ n, hχ n⟩ x
    ∃ (hF : ∀ n, MemLp (F n) 2 μ)
      (h₀ : ∀ n, MemLp (e₀ n) 2 μ) (h₁ : ∀ n, MemLp (e₁ n) 2 μ)
      (h₂ : ∀ n, MemLp (e₂ n) 2 μ),
      let fn := fun n => (hF n).toLp (F n)
      (∀ n, fn n - f = (h₀ n).toLp (e₀ n) + (h₁ n).toLp (e₁ n) +
        (h₂ n).toLp (e₂ n)) ∧
      (∀ n, Integrable (fun x => e₀ n x ^ 2) μ ∧
        Integrable (fun x => e₁ n x ^ 2) μ ∧
        Integrable (fun x => e₂ n x ^ 2) μ) ∧
      Tendsto (fun n => ∫ x, e₀ n x ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, e₁ n x ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, e₂ n x ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => (h₀ n).toLp (e₀ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (h₁ n).toLp (e₁ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (h₂ n).toLp (e₂ n)) atTop (𝓝 0) ∧
      Tendsto fn atTop (𝓝 f) := by
  let μ := riemannianVolumeMeasure I M g
  let F := fun n => scalarWeakLaplacianProductRHS g (χ n) (hχ n) a f
  let e₀ := fun n x => (χ n x - 1) * f x
  let e₁ := fun n x => 2 * g.inner x (gradFun g (χ n) x) (scalarGlobalGradient g a x)
  let e₂ := fun n x => scalarH1ToL2 g a x * ΔG g ⟨χ n, hχ n⟩ x
  have ht n := scalarWeakLaplacianProduct_memLp g (χ n) (hχ n) A B C
    (ha n) (hb n) (hc n) a f
  have hF n : MemLp (F n) 2 μ := (ht n).2.2.2
  have h₀ n : MemLp (e₀ n) 2 μ := by
    apply MemLp.ae_eq _ ((ht n).1.sub (Lp.memLp f))
    filter_upwards with x
    change χ n x * f x - f x = (χ n x - 1) * f x
    ring
  have h₁ n : MemLp (e₁ n) 2 μ := (ht n).2.1.const_mul 2
  have h₂ n : MemLp (e₂ n) 2 μ := (ht n).2.2.1
  have hi₀ n := (memLp_two_iff_integrable_sq (h₀ n).aestronglyMeasurable).mp (h₀ n)
  have hi₁ n := (memLp_two_iff_integrable_sq (h₁ n).aestronglyMeasurable).mp (h₁ n)
  have hi₂ n := (memLp_two_iff_integrable_sq (h₂ n).aestronglyMeasurable).mp (h₂ n)
  have hf2 := (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).mp
    (Lp.memLp f)
  have hl₀ : Tendsto (fun n => ∫ x, (e₀ n x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [e₀, mul_pow] using
      (value_error_limit g χ hχ A hA ha hχlim (fun x => (f x) ^ 2) hf2
        (fun x => sq_nonneg _)).2
  have hu2 :=
    (memLp_two_iff_integrable_sq (Lp.memLp (scalarH1ToL2 g a)).aestronglyMeasurable).mp
      (Lp.memLp (scalarH1ToL2 g a))
  have hl₂ : Tendsto (fun n => ∫ x, (e₂ n x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := weighted_square_limit (fun n => ΔG g ⟨χ n, hχ n⟩)
      (fun x => (scalarH1ToL2 g a x) ^ 2) hu2 (fun x => sq_nonneg _)
      (fun n => (Δ_g_contMDiff g ⟨χ n, hχ n⟩).continuous.aestronglyMeasurable)
      C hC hc hΔlim
    simpa only [e₂, mul_pow, mul_comm] using h.2
  let r := fun n x => (Real.sqrt (g.inner x (gradFun g (χ n) x)
    (gradFun g (χ n) x))) ^ 2 * g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)
  have hr := weighted_square_limit
    (fun n x => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
    (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
    (scalarGlobalGradient_energy g a).1 (fun x => metric_inner_self_nonneg g x _)
    (fun n => gradient_length_measurable g (χ n) (hχ n)) B hB
    (fun n x => by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hb n x) hglim
  have hl₁ : Tendsto (fun n => ∫ x, (e₁ n x) ^ 2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => sq_nonneg _))
      (fun n => ?_) (by simpa only [mul_zero] using hr.2.const_mul 4)
    calc
      (∫ x, (e₁ n x) ^ 2 ∂μ) ≤ ∫ x, 4 * r n x ∂μ := by
        apply integral_mono_ae (hi₁ n) ((hr.1 n).const_mul 4)
        filter_upwards with x
        have habs := g.abs_metric_inner_le_sqrt_metric_quadratic x
          (gradFun g (χ n) x) (scalarGlobalGradient g a x)
        have hs := (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr habs
        rw [sq_abs, mul_pow,
          Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g (χ n) x)),
          Real.sq_sqrt (metric_inner_self_nonneg g x (scalarGlobalGradient g a x))] at hs
        dsimp only [e₁, r]
        rw [Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g (χ n) x))]
        nlinarith
      _ = 4 * ∫ x, r n x ∂μ := integral_const_mul _ _
  let fn := fun n => (hF n).toLp (F n)
  have he n : fn n - f = (h₀ n).toLp (e₀ n) + (h₁ n).toLp (e₁ n) +
      (h₂ n).toLp (e₂ n) := by
    apply Lp.ext
    filter_upwards [(hF n).coeFn_toLp, (h₀ n).coeFn_toLp,
      (h₁ n).coeFn_toLp, (h₂ n).coeFn_toLp, Lp.coeFn_sub (fn n) f,
      Lp.coeFn_add ((h₀ n).toLp (e₀ n) + (h₁ n).toLp (e₁ n)) ((h₂ n).toLp (e₂ n)),
      Lp.coeFn_add ((h₀ n).toLp (e₀ n)) ((h₁ n).toLp (e₁ n))]
      with x hF' h0 h1 h2 hs ha1 ha2
    simp only [Pi.sub_apply, Pi.add_apply] at hs ha1 ha2
    change (fn n - f) x = _
    rw [hs, ha1, ha2, h0, h1, h2]
    change (hF n).toLp (F n) x - f x = _
    rw [hF']
    dsimp only [F, scalarWeakLaplacianProductRHS, e₀, e₁, e₂]
    ring
  have hL₀ := lp_zero_limit e₀ h₀ hl₀
  have hL₁ := lp_zero_limit e₁ h₁ hl₁
  have hL₂ := lp_zero_limit e₂ h₂ hl₂
  refine ⟨hF, h₀, h₁, h₂, he, fun n => ⟨hi₀ n, hi₁ n, hi₂ n⟩,
    hl₀, hl₁, hl₂, hL₀, hL₁, hL₂, ?_⟩
  have hz : Tendsto (fun n => fn n - f) atTop (𝓝 0) := by
    have h := (hL₀.add hL₁).add hL₂
    simp only [add_zero] at h
    exact h.congr' (Eventually.of_forall (fun n => (he n).symm))
  have h := hz.add_const f
  simpa only [sub_add_cancel, zero_add] using h

include C hC hc hχlim hglim hΔlim in
/-- The literal product pairs converge in native H¹ × scalar L² for every input
pair, independent of its weak-equation status. -/
theorem scalarWeakLaplacian_cutoff_pair_tendsto (a : TensorH1Compl g 0 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : ∀ n, MemLp (scalarWeakLaplacianProductRHS g (χ n) (hχ n) a f) 2
      (riemannianVolumeMeasure I M g)) :
    Tendsto (fun n =>
      (scalarH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a,
        (hF n).toLp (scalarWeakLaplacianProductRHS g (χ n) (hχ n) a f))) atTop (𝓝 (a, f)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf⟩ :=
    scalarWeakLaplacian_cutoff_errors g χ hχ A B hA hB ha hb hχlim hglim C hC hc hΔlim a f
  exact (scalarH1Mul_cutoff_tendsto g χ hχ A B hA hB ha hb hχlim hglim a).prodMk_nhds hf

include hA hB C hC ha hb hc hχlim hglim hΔlim in
/-- Compact smooth cutoffs put every native weak-graph pair in the closure of
compactly localized native graph pairs. No smooth operator-core density is asserted. -/
theorem hasScalarWeakLaplacian_cutoff_mem_closure (hχc : ∀ n, HasCompactSupport (χ n))
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacian g a f) :
    (a, f) ∈ closure {p : TensorH1Compl g 0 0 × Lp ℝ 2 (riemannianVolumeMeasure I M g) |
      HasScalarWeakLaplacian g p.1 p.2 ∧
        ∃ K : Set M, IsCompact K ∧ p.1 ∈ scalarRelativeFormDomain g K} := by
  have hF n := (scalarWeakLaplacianProduct_memLp g (χ n) (hχ n) A B C
    (ha n) (hb n) (hc n) a f).2.2.2
  apply mem_closure_of_tendsto
    (scalarWeakLaplacian_cutoff_pair_tendsto g χ hχ A B hA hB ha hb hχlim hglim
      C hC hc hΔlim a f hF)
  filter_upwards with n
  refine ⟨(hasScalarWeakLaplacian_mul g (χ n) (hχ n) A B C hA hB
    (ha n) (hb n) (hc n) a f hf).choose_spec, tsupport (χ n), hχc n, ?_⟩
  exact scalarH1Mul_mem_relative g (χ n) (hχ n) A B hA hB (ha n) (hb n)
    (tsupport (χ n)) (Subset.refl _) a

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
