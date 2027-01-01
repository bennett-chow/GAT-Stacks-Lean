/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactSupportDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth scalar approximation from vanishing-energy cutoffs

A bounded native weak scalar pair admits smooth compact approximants inside
any prescribed open set containing its topological support when smooth compact
cutoffs converge to one and their actual metric gradient energies vanish.
Both error norms use the given metric and volume measure.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

private lemma tendsto_eLpNorm_zero_of_dominated
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {H : α → ℝ}
    (hH : MemLp H 2 μ) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ |H x|)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  have hfin : (∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hH).ne
  have hi : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence'
      (μ := μ) (f := fun _ => 0) (fun x => ‖H x‖ₑ ^ (2 : ℝ))
      (fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (hF n).enorm)
      (fun n => (hdom n).mono fun x hx => ENNReal.rpow_le_rpow
        (enorm_le_iff_norm_le.mpr (by simpa only [Real.norm_eq_abs] using hx))
        (by norm_num)) hfin
      (hlim.mono fun x hx => by simpa using hx.enorm.ennrpow_const (2 : ℝ))
  have heq : (fun n => eLpNorm (F n) 2 μ) =
      (fun n => (∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
    funext n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hF n)]
    norm_num
  rw [heq]
  simpa using hi.ennrpow_const (1 / (2 : ℝ))

private lemma cutoff_tail_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {χ : ℕ → α → ℝ}
    (hχm : ∀ k, AEStronglyMeasurable (χ k) μ)
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun k => χ k x) atTop (𝓝 1)) :
    Tendsto (fun k => eLpNorm (fun x => (1 - χ k x) * f x) 2 μ)
      atTop (𝓝 0) := by
  apply tendsto_eLpNorm_zero_of_dominated hf
    (fun k => (aestronglyMeasurable_const.sub (hχm k)).mul hf.aestronglyMeasurable)
  · intro k
    filter_upwards with x
    change |(1 - χ k x) * f x| ≤ |f x|
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχb k x).2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hχb k x).1])
  · filter_upwards [hχlim] with x hx
    simpa using ((show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
      tendsto_const_nhds).sub hx).mul_const (f x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma metric_error_aestronglyMeasurable [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    AEStronglyMeasurable (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
      (gradFun g v x - G x))) (riemannianVolumeMeasure I M g) := by
  let Z := gradG g ⟨v, hv⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    apply Real.sq_sqrt
    by_cases hx : G x = 0
    · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact (g.pos x (G x) hx).le
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hself

/-- Vanishing-energy smooth compact cutoffs give smooth compact approximants
inside a prescribed open set containing the scalar topological support. Both
actual-volume `L²` errors tend to zero against the supplied weak pair. -/
theorem HasWeakRiemannianGradLp.exists_smooth_compactSupport_metricL2_approx_of_cutoffs_in_open
    [I.Boundaryless] {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hub : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    ∃ v : ℕ → M → ℝ,
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D) ∧
      Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let F (k : ℕ) (x : M) : TangentSpace I x :=
    χ k x • G x + u x • gradFun g (χ k) x
  let q (x : M) := Real.sqrt (g.inner x (G x) (G x))
  let d (k : ℕ) (x : M) :=
    Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))
  obtain ⟨C₀, hC₀⟩ := hub
  let C := max C₀ 0
  have hC (x : M) : |u x| ≤ C := (hC₀ x).trans (le_max_left _ _)
  have hprod := fun k => hG.smooth_mul_witness_of_hasCompactSupport
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu hGn (hχ k) (hχc k)
  have happrox := fun k : ℕ =>
    (hprod k).2.1.exists_smooth_compactSupport_metricL2_approx
      (hprod k).1 (hprod k).2.2.1 (hprod k).2.2.2.2
      D hD (tsupport_mul_subset_right.trans huD) (1 / ((k : ℝ) + 1)) (by positivity)
  choose v hv hvc hvS hvu hvG using happrox
  have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htailu := cutoff_tail_tendsto hu
    (fun k => (hχ k).continuous.aestronglyMeasurable) hχb hχlim
  have htailG := cutoff_tail_tendsto hGn
    (fun k => (hχ k).continuous.aestronglyMeasurable) hχb hχlim
  have henergy : Tendsto (fun k => ‖C‖ₑ * eLpNorm (d k) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hχenergy
      (Or.inr (by simp : ‖C‖ₑ ≠ (∞ : ℝ≥0∞)))
  have hscalar (k : ℕ) : eLpNorm (fun x => v k x - u x) 2 μ ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) +
        eLpNorm (fun x => (1 - χ k x) * u x) 2 μ := by
    have heq : (fun x => v k x - u x) =
        (fun x => v k x - χ k x * u x) - (fun x => (1 - χ k x) * u x) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hvu k) le_rfl)
  have hmetric (k : ℕ) : eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2 μ ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) +
        (eLpNorm (fun x => (1 - χ k x) * q x) 2 μ + ‖C‖ₑ * eLpNorm (d k) 2 μ) := by
    let A (x : M) := Real.sqrt
      (g.inner x (gradFun g (v k) x - F k x) (gradFun g (v k) x - F k x))
    let B (x : M) := (1 - χ k x) * q x
    have hpoint (x : M) : Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x)) ≤
        A x + (B x + C * d k x) := by
      have heq : gradFun g (v k) x - G x =
          (gradFun g (v k) x - F k x) +
            ((χ k x - 1) • G x + u x • gradFun g (χ k) x) := by
        dsimp [F]
        module
      have hsmall := sqrt_inner_add_le g x ((χ k x - 1) • G x)
        (u x • gradFun g (χ k) x)
      rw [sqrt_inner_smul, sqrt_inner_smul] at hsmall
      have habs : |χ k x - 1| = 1 - χ k x := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hχb k x).2)]
        ring
      rw [habs] at hsmall
      have hsmall' : Real.sqrt
          (g.inner x ((χ k x - 1) • G x + u x • gradFun g (χ k) x)
            ((χ k x - 1) • G x + u x • gradFun g (χ k) x)) ≤ B x + C * d k x :=
        hsmall.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hC x) (Real.sqrt_nonneg _)))
      rw [heq]
      exact (sqrt_inner_add_le g x _ _).trans (add_le_add le_rfl hsmall')
    calc
      _ ≤ eLpNorm (A + (B + C • d k)) 2 μ := by
        apply eLpNorm_mono_ae_real (metric_error_aestronglyMeasurable hG hGn (hv k))
        filter_upwards with x
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpoint x
      _ ≤ eLpNorm A 2 μ + (eLpNorm B 2 μ + eLpNorm (C • d k) 2 μ) :=
        (eLpNorm_add_le (by norm_num)).trans
          (add_le_add le_rfl (eLpNorm_add_le (by norm_num)))
      _ = eLpNorm A 2 μ + (eLpNorm B 2 μ + ‖C‖ₑ * eLpNorm (d k) 2 μ) := by
        rw [eLpNorm_const_smul]
      _ ≤ _ := add_le_add (hvG k) le_rfl
  refine ⟨v, fun k => ⟨hv k, hvc k, hvS k⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε.add htailu) (fun _ => zero_le) hscalar
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε.add (htailG.add henergy)) (fun _ => zero_le) hmetric

/-- Vanishing-energy smooth compact cutoffs turn a bounded native weak scalar
pair into a sequence of smooth compact approximants. Both actual-volume `L²`
errors tend to zero, retaining the originally supplied metric gradient witness. -/
theorem HasWeakRiemannianGradLp.exists_smooth_compactSupport_metricL2_approx_of_cutoffs
    [I.Boundaryless] {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hub : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    ∃ v : ℕ → M → ℝ,
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k)) ∧
      Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hu, hG⟩ :=
    hG.exists_smooth_compactSupport_metricL2_approx_of_cutoffs_in_open
      hu hGn hub χ hχ hχc hχb hχlim hχenergy univ isOpen_univ (subset_univ _)
  exact ⟨v, fun k => ⟨(hv k).1, (hv k).2.1⟩, hu, hG⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
