/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientAlongCurve
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Actual constant-speed gradient-pairing means from endpoint changes.
Source: CN15 published (3.108)--(3.110); metric Cauchy-Schwarz and Jensen. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison Tensor0SBundle
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem continuousOn_deriv_comp_curve
    {f : M → ℝ} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (γ t)) :
    ContinuousOn (deriv (f ∘ γ)) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hc : ContDiffAt ℝ 1 (f ∘ γ) t := contMDiffAt_iff_contDiffAt.mp
    ((hf t ht).comp t hγ.contMDiffAt)
  have H := (hc.continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := (1 : ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using H.continuousWithinAt

/-- Average actual gradient pairing along a constant-speed curve, controlled
by endpoint changes and the longitudinal gradient defect. -/
theorem abs_integral_inner_gradFun_le_endpoint_quotients
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (γ t))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 h (γ t))
    {d A B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = d ^ 2)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t)) ≤ A ^ 2)
    (hhg : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (g.inner (γ t) (gradFun g h (γ t)) (gradFun g h (γ t))) ≤ B) :
    |∫ t in Icc (0 : ℝ) 1, g.inner (γ t) (gradFun g f (γ t)) (gradFun g h (γ t))| ≤
      |h (γ 1) - h (γ 0)| / d +
        B * Real.sqrt (A ^ 2 + 1 - 2 * |f (γ 1) - f (γ 0)| / d) := by
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let σ : ℝ := if 0 ≤ f (γ 1) - f (γ 0) then 1 else -1
  have hσsq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσabs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσf : σ * (f (γ 1) - f (γ 0)) = |f (γ 1) - f (γ 0)| := by
    dsimp only [σ]
    split_ifs with H
    · rw [one_mul, abs_of_nonneg H]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge H)]
  let G := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  let P := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g h (γ t))
  let D := fun t => G t + 1 - (2 * σ / d) * deriv (f ∘ γ) t
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((continuousAt_inner_gradFun g (hf t ht) (hf t ht)).comp
      hγ.continuous.continuousAt).continuousWithinAt
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((continuousAt_inner_gradFun g (hf t ht) (hh t ht)).comp
      hγ.continuous.continuousAt).continuousWithinAt
  have hdf := continuousOn_deriv_comp_curve hγ hf
  have hdh := continuousOn_deriv_comp_curve hγ hh
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) :=
    (hG.add continuousOn_const).sub (continuousOn_const.mul hdf)
  have hDsquare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      D t = g.inner (γ t)
        (gradFun g f (γ t) - (σ / d) • mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (gradFun g f (γ t) - (σ / d) • mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
    dsimp only [D, G]
    rw [deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g (hf t ht) hγ.contMDiffAt]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [g.symm (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (gradFun g f (γ t)), hspeed t ht]
    field_simp
    nlinarith [hσsq]
  have hD0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ D t := by
    rw [hDsquare t ht]
    exact metric_inner_self_nonneg g _ _
  have herror (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |P t - (σ / d) * deriv (h ∘ γ) t| ≤ B * Real.sqrt (D t) := by
    have hcs := abs_inner_le_sqrt_mul_sqrt g (γ t)
      (gradFun g f (γ t) - (σ / d) • mfderiv 𝓘(ℝ, ℝ) I γ t 1) (gradFun g h (γ t))
    rw [← hDsquare t ht] at hcs
    have heq : g.inner (γ t)
        (gradFun g f (γ t) - (σ / d) • mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (gradFun g h (γ t)) = P t - (σ / d) * deriv (h ∘ γ) t := by
      rw [deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g (hh t ht) hγ.contMDiffAt]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      rw [g.symm (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (gradFun g h (γ t))]
    rw [heq] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left (hhg t ht) (Real.sqrt_nonneg _)).trans_eq
      (mul_comm _ _))
  have hGi : Integrable G μ := hG.integrableOn_Icc
  have hPi : Integrable P μ := hP.integrableOn_Icc
  have hdfi : Integrable (deriv (f ∘ γ)) μ := hdf.integrableOn_Icc
  have hdhi : Integrable (deriv (h ∘ γ)) μ := hdh.integrableOn_Icc
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hDi : Integrable D μ := hD.integrableOn_Icc
  have hroot : Integrable (fun t => Real.sqrt (D t)) μ :=
    (Real.continuous_sqrt.comp_continuousOn hD).integrableOn_Icc
  have hjensen : (∫ t, Real.sqrt (D t) ∂μ) ≤ Real.sqrt (∫ t, D t ∂μ) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
      isClosed_Ici ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hD0 t ht) hDi hroot
  have hFTC (w : M → ℝ)
      (hw : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 w (γ t)) :
      (∫ t, deriv (w ∘ γ) t ∂μ) = w (γ 1) - w (γ 0) := by
    have hc : ContDiffOn ℝ 1 (w ∘ γ) (Icc (0 : ℝ) 1) := by
      apply contMDiffOn_iff_contDiffOn.mp
      intro t ht
      exact ((hw t ht).comp t hγ.contMDiffAt).contMDiffWithinAt
    rw [show (∫ t, deriv (w ∘ γ) t ∂μ) = ∫ t in (0 : ℝ)..1, deriv (w ∘ γ) t by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hc zero_le_one
  have hmeanD : (∫ t, D t ∂μ) ≤ A ^ 2 + 1 - 2 * |f (γ 1) - f (γ 0)| / d := by
    have hmeanG : (∫ t, G t ∂μ) ≤ A ^ 2 := by
      simpa using integral_mono_ae hGi (integrable_const (A ^ 2))
        (hmem.mono fun t ht => hfg t ht)
    dsimp only [D]
    rw [integral_sub (f := fun t => G t + 1) (g := fun t => (2 * σ / d) * deriv (f ∘ γ) t)
      (hGi.add (integrable_const 1))
      (hdfi.const_mul (2 * σ / d)), integral_add hGi (integrable_const 1),
      integral_const_mul, hFTC f hf]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
    have heq : (2 * σ / d) * (f (γ 1) - f (γ 0)) =
        2 * |f (γ 1) - f (γ 0)| / d := by rw [← hσf]; ring
    rw [heq]
    linarith
  have herrori : Integrable (fun t => P t - (σ / d) * deriv (h ∘ γ) t) μ :=
    hPi.sub (hdhi.const_mul (σ / d))
  have hmeanerror : |(∫ t, P t ∂μ) - (σ / d) * (h (γ 1) - h (γ 0))| ≤
      B * Real.sqrt (A ^ 2 + 1 - 2 * |f (γ 1) - f (γ 0)| / d) := by
    calc
      _ = |∫ t, P t - (σ / d) * deriv (h ∘ γ) t ∂μ| := by
        rw [integral_sub hPi (hdhi.const_mul (σ / d)),
          integral_const_mul, hFTC h hh]
      _ ≤ ∫ t, |P t - (σ / d) * deriv (h ∘ γ) t| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t, B * Real.sqrt (D t) ∂μ := integral_mono_ae herrori.abs
        (hroot.const_mul B) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => herror t ht)
      _ = B * ∫ t, Real.sqrt (D t) ∂μ := integral_const_mul _ _
      _ ≤ B * Real.sqrt (∫ t, D t ∂μ) := mul_le_mul_of_nonneg_left hjensen hB
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmeanD) hB
  have habs : |(σ / d) * (h (γ 1) - h (γ 0))| = |h (γ 1) - h (γ 0)| / d := by
    rw [abs_mul, abs_div, hσabs, abs_of_pos hd]
    ring
  have htri := abs_add_le ((∫ t, P t ∂μ) - (σ / d) * (h (γ 1) - h (γ 0)))
    ((σ / d) * (h (γ 1) - h (γ 0)))
  rw [sub_add_cancel, habs] at htri
  exact htri.trans (by linarith)
end DifferentialGeometry
