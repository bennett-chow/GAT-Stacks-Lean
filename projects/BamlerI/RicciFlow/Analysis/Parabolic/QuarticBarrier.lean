/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.JointHeatBarrier
import RicciFlow.Analysis.Parabolic.QuarticSubsolution

/-!
# Genuine joint lower barriers for the distance quartic cutoff

The core uses its smooth time factor, the exterior (including the outer join)
uses zero, and the transition (including the inner join) uses the global
polynomial lower profile evaluated on the actual joint distance upper support.
Every barrier is relative to the same original closed slab. Joint smoothness
at contact is downgraded to finite order before obtaining an open C2 domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint distance upper supports produce actual open-C2 heat lower barriers
for the same explicit quartic cutoff, at every time in the closed slab. -/
theorem isBarrierHeatSubsolutionOn_quarticCutoff
    (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ → M → ℝ)
    {a b A w B : ℝ} (hw : 0 < w) (hB : 0 ≤ B)
    (hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a b ×ˢ univ))
    (hsupport : ∀ t ∈ Icc a b, ∀ x, A ≤ d t x → d t x < A+w →
      ∃ ρ : ℝ → M → ℝ,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => ρ p.1 p.2) (t, x) ∧
        ρ t x = d t x ∧
        (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
        -B ≤ heatOperator g ρ t x ∧
        (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a b}] (t, x),
          d p.1 p.2 ≤ ρ p.1 p.2)) :
    IsBarrierHeatSubsolutionOn g
      (fun s y => Real.exp (-((B*w+3)^2/(2*w^2))*(s-a)) *
        Real.quarticCutoff ((d s y-A) / w)) a b := by
  let C := (B*w+3)^2/(2*w^2)
  let W := fun s : ℝ => Real.exp (-C*(s-a))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW : ContDiff ℝ ∞ W := by dsimp only [W]; fun_prop
  apply isBarrierHeatSubsolutionOn_of_joint_lower_supports
  intro t ht x
  have hWjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => W p.1) (t, x) :=
    (hW.of_le (by simp)).contMDiff.contMDiffAt.comp (t, x) contMDiffAt_fst
  by_cases hsmall : d t x < A
  · refine ⟨fun s _ => W s, hWjoint, ?_, ?_, ?_⟩
    · have hz : (d t x-A) / w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      simp only [Real.quarticCutoff_eq_one hz, mul_one]
      rfl
    · have hc : ContinuousWithinAt (fun p : ℝ × M => d p.1 p.2)
          {p | p.1 ∈ Icc a b} (t, x) :=
        (hd (t, x) ⟨ht, mem_univ x⟩).mono (fun p hp => ⟨hp, mem_univ _⟩)
      have he : ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a b}] (t, x), d p.1 p.2 < A :=
        hc.eventually (isOpen_Iio.mem_nhds hsmall)
      filter_upwards [he] with p hp
      have hz : (d p.1 p.2-A) / w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      simp only [Real.quarticCutoff_eq_one hz, mul_one]
      exact le_rfl
    · exact heatOperator_time_exp_nonpos g hC a t x
  by_cases hlarge : A+w ≤ d t x
  · refine ⟨fun _ _ => 0, contMDiffAt_const, ?_, ?_, ?_⟩
    · have hz : 1 ≤ (d t x-A) / w := (le_div_iff₀ hw).mpr (by linarith)
      simp only [Real.quarticCutoff_eq_zero hz, mul_zero]
    · filter_upwards [] with p
      exact mul_nonneg (Real.exp_pos _).le (Real.quarticCutoff_mem_Icc _).1
    · simp only [heatOperator, deriv_const, laplacian_const, sub_self, le_refl]
  · obtain ⟨ρ, hjoint, hρx, hunit, hbound, hupper⟩ :=
      hsupport t ht x (le_of_not_gt hsmall) (lt_of_not_ge hlarge)
    have hρt : DifferentiableAt ℝ (fun s => ρ s x) t :=
      (hjoint.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
        (by simp)
    have hρs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x :=
      hjoint.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    let z := (d t x-A) / w
    have hz : z ∈ Ico 0 1 := ⟨div_nonneg (by linarith) hw.le,
      (div_lt_one hw).mpr (by linarith)⟩
    let P := fun r : ℝ => Real.quarticCutoffLower z ((r-A) / w)
    have hP : ContDiff ℝ ∞ P := (Real.contDiff_quarticCutoffLower z).comp
      ((contDiff_id.sub contDiff_const).div_const w)
    have hPjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => P (ρ p.1 p.2)) (t, x) :=
      (hP.of_le (by simp)).contMDiff.contMDiffAt.comp (t, x) (hjoint.of_le (by simp))
    refine ⟨fun s y => W s * P (ρ s y), hWjoint.mul hPjoint, ?_, ?_, ?_⟩
    · dsimp only [P]
      rw [hρx, Real.quarticCutoffLower_self hz]
    · filter_upwards [hupper] with p hp
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (Real.quarticCutoffLower_le hz _).trans
        (Real.antitone_quarticCutoff
          (div_le_div_of_nonneg_right (sub_le_sub_right hp A) hw.le))
    · have hz' : (ρ t x-A) / w ∈ Ico 0 1 := by simpa only [hρx] using hz
      simpa only [hρx] using
        (heatOperator_quartic_lower_nonpos (a₀ := a) g hw hB hρt hρs hz' hunit hbound)

end DifferentialGeometry.Analysis.Parabolic
