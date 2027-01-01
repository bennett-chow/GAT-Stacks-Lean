/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.QuarticCutoffAffine
import RicciFlow.Analysis.Parabolic.HeatOperatorCalculus

/-!
# Quartic viscosity subsolutions from unit-gradient distance upper supports

The polynomial lower supports are global. Their composition therefore does not
require joint continuity of the distance support, only the stated time and
spatial germs. At the inner join the transition polynomial supplies the second
jet; the outer region uses the zero lower support.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem heatOperator_quartic_lower_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) {ρ : ℝ → M → ℝ}
    {a₀ A w B t : ℝ} {x : M} (hw : 0 < w) (hB : 0 ≤ B)
    (ht : DifferentiableAt ℝ (fun s => ρ s x) t)
    (hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x)
    (hz : (ρ t x - A) / w ∈ Ico 0 1)
    (hunit : (g t).inner x (gradientFun (g t) (ρ t) x)
      (gradientFun (g t) (ρ t) x) = 1)
    (hbound : -B ≤ heatOperator g ρ t x) :
    let z := (ρ t x-A) / w
    let C := (B*w+3)^2/(2*w^2)
    heatOperator g (fun s y => Real.exp (-C*(s-a₀)) *
      Real.quarticCutoffLower z ((ρ s y-A) / w)) t x ≤ 0 := by
  let z := (ρ t x-A) / w
  let C := (B*w+3)^2/(2*w^2)
  let P := fun r : ℝ => Real.quarticCutoffLower z ((r-A) / w)
  let W := fun s : ℝ => Real.exp (-C*(s-a₀))
  have hP : ContDiff ℝ ∞ P :=
    (Real.contDiff_quarticCutoffLower z).comp
      ((contDiff_id.sub contDiff_const).div_const w)
  have hP₁ : deriv P (ρ t x) = deriv (Real.quarticCutoffLower z) z / w :=
    Real.deriv_quarticCutoffLower_affine z A w (ρ t x)
  have hP₂ := Real.hasDerivAt_deriv_quarticCutoffLower_affine
    (z := z) (A := A) (w := w) (r := ρ t x) rfl
  have hPs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => P (ρ t y)) x :=
    (hP.of_le (by simp)).contMDiff.contMDiffAt.comp x (hs.of_le (by simp))
  have hPt := (hP.differentiable (by simp) (ρ t x)).comp t ht
  have hW : HasDerivAt W (W t * (-C)) t := by
    simpa only [mul_one,id_eq,W] using ((((hasDerivAt_id t).sub_const a₀).const_mul (-C)).exp)
  have hcalc := heatOperator_time_mul g (A := W) (u := fun s y => P (ρ s y))
    (t := t) (x := x) hW.differentiableAt hPt hPs
  have hcomp := heatOperator_comp g (φ := P) (u := ρ) (hP.differentiable (by simp))
    hP₂.differentiableAt
    ht (hs.of_le (by simp))
  rw [hP₁,hP₂.deriv,hunit,mul_one] at hcomp
  have hneg : deriv (Real.quarticCutoffLower z) z / w ≤ 0 := by
    rw [Real.deriv_quarticCutoffLower]
    have hq : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
    simp only [sub_self,zero_pow (by norm_num : (3:ℕ)≠0),mul_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hz.1]) hw.le
  have hcmp := mul_le_mul_of_nonpos_left hbound hneg
  have hscalar := Real.quarticCutoffLower_operator_bound hz hB hw
  rw [(Real.hasDerivAt_deriv_quarticCutoffLower z).deriv] at hscalar
  have hcontact : P (ρ t x) = Real.quarticCutoff z := Real.quarticCutoffLower_self hz
  change heatOperator g (fun s y => W s * P (ρ s y)) t x ≤ 0
  rw [hcalc,hW.deriv,hcontact,hcomp]
  have hi : -C*Real.quarticCutoff z +
      (deriv (Real.quarticCutoffLower z) z / w * heatOperator g ρ t x -
        (-4+12*z^2)/w^2) ≤ 0 := by
    dsimp only [C]
    have heq : B/w*deriv (Real.quarticCutoffLower z) z =
        -(deriv (Real.quarticCutoffLower z) z/w*(-B)) := by ring
    rw [heq] at hscalar
    have heq2 : (1/w^2)*(-4+12*z^2) = (-4+12*z^2)/w^2 := by ring
    rw [heq2] at hscalar
    linarith
  have hm := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-C*(t-a₀))).le hi
  dsimp only [W] at *
  nlinarith
end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
theorem isViscosityHeatSubsolutionOn_quarticCutoff
    (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ → M → ℝ)
    {a b A w B : ℝ} (hw : 0 < w) (hB : 0 ≤ B)
    (hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a b ×ˢ univ))
    (hsupport : ∀ t ∈ Ioc a b, ∀ x, A ≤ d t x → d t x < A+w →
      ∃ ρ : ℝ → M → ℝ,
        ρ t x = d t x ∧
        DifferentiableAt ℝ (fun s => ρ s x) t ∧
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
        (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
        -B ≤ heatOperator g ρ t x ∧
        (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x),
          d p.1 p.2 ≤ ρ p.1 p.2)) :
    IsViscosityHeatSubsolutionOn g
      (fun s y => Real.exp (-((B*w+3)^2/(2*w^2))*(s-a)) *
        Real.quarticCutoff ((d s y-A) / w)) a b := by
  let C := (B*w+3)^2/(2*w^2)
  let W := fun s : ℝ => Real.exp (-C*(s-a))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW (t : ℝ) : HasDerivAt W (W t*(-C)) t := by
    simpa only [id_eq,mul_one,W] using
      ((((hasDerivAt_id t).sub_const a).const_mul (-C)).exp)
  apply isViscosityHeatSubsolutionOn_of_lower_supports
  intro t ht x
  by_cases hsmall : d t x < A
  · refine ⟨fun s _ => W s,?_,(hW t).differentiableAt,contMDiffAt_const,?_,?_⟩
    · have hz : (d t x-A) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      simp only [Real.quarticCutoff_eq_one hz,mul_one]
      rfl
    · have hc : ContinuousWithinAt (fun p : ℝ × M => d p.1 p.2)
          {p | p.1 ∈ Icc a t} (t, x) :=
        (hd (t, x) ⟨⟨ht.1.le,ht.2⟩,mem_univ x⟩).mono
          (fun p hp => ⟨⟨hp.1,hp.2.trans ht.2⟩,mem_univ _⟩)
      have he : ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a t}] (t, x), d p.1 p.2 < A :=
        hc.eventually (isOpen_Iio.mem_nhds hsmall)
      filter_upwards [he] with p hp
      have hz : (d p.1 p.2-A) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith) hw.le
      simp only [Real.quarticCutoff_eq_one hz,mul_one]
      exact le_rfl
    · exact heatOperator_time_exp_nonpos g hC a t x
  by_cases hlarge : A+w ≤ d t x
  · refine ⟨fun _ _ => 0,?_,differentiableAt_const 0,contMDiffAt_const,?_,?_⟩
    · have hz : 1 ≤ (d t x-A) / w := (le_div_iff₀ hw).mpr (by linarith)
      simp only [Real.quarticCutoff_eq_zero hz,mul_zero]
    · filter_upwards [] with p
      exact mul_nonneg (Real.exp_pos _).le (Real.quarticCutoff_mem_Icc _).1
    · simp only [heatOperator,deriv_const,laplacian_const,sub_self,le_refl]
  · obtain ⟨ρ,hρx,hρt,hρs,hunit,hbound,hupper⟩ :=
      hsupport t ht x (le_of_not_gt hsmall) (lt_of_not_ge hlarge)
    let z := (d t x-A) / w
    have hz : z ∈ Ico 0 1 := ⟨div_nonneg (by linarith) hw.le,
      (div_lt_one hw).mpr (by linarith)⟩
    let P := fun r : ℝ => Real.quarticCutoffLower z ((r-A) / w)
    have hP : ContDiff ℝ ∞ P := (Real.contDiff_quarticCutoffLower z).comp
      ((contDiff_id.sub contDiff_const).div_const w)
    have hPt := (hP.differentiable (by simp) (ρ t x)).comp t hρt
    have hPs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => P (ρ t y)) x :=
      (hP.of_le (by simp)).contMDiff.contMDiffAt.comp x (hρs.of_le (by simp))
    refine ⟨fun s y => W s * P (ρ s y),?_,(hW t).differentiableAt.mul hPt,
      contMDiffAt_const.mul hPs,?_,?_⟩
    · dsimp only [P]
      rw [hρx,Real.quarticCutoffLower_self hz]
    · filter_upwards [hupper] with p hp
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (Real.quarticCutoffLower_le hz _).trans
        (Real.antitone_quarticCutoff
          (div_le_div_of_nonneg_right (sub_le_sub_right hp A) hw.le))
    · have hz' : (ρ t x-A) / w ∈ Ico 0 1 := by simpa only [hρx] using hz
      simpa only [hρx] using
        (heatOperator_quartic_lower_nonpos (a₀ := a) g hw hB hρt hρs hz' hunit hbound)
end DifferentialGeometry.Analysis.Parabolic
