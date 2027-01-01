/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.FixedPoint

/-! # An actual smooth solution of the shifted local Bryant system

The constructed continuous fixed point is bootstrapped on one unchanged open
interval. Genuine derivatives at and away from the singular origin are outputs.
This is not yet a reconstruction of the original metric and potential profiles.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantProfile

/-- Actual smooth local existence for every real parameter, with a protected
positive interval, prescribed initial value, integral identity and genuine
singular differential equation. The origin derivative is separately computed. -/
theorem exists_smooth_solution (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ (d : ℝ) (_ : 0 < d) (Y : ℝ → ℝ × ℝ × ℝ), Continuous Y ∧
      ContDiffOn ℝ ∞ Y (Ioo (-d) d) ∧ Y 0 = 0 ∧
      (∀ s ∈ Icc (-d) d, ‖Y s‖ ≤ e ∧ 1 / 2 ≤ denominator k s (Y s)) ∧
      EqOn Y (TriangularEuler.green (fun s => forcing k s (Y s))) (Icc (-d) d) ∧
      (∀ s ∈ Ioo (-d) d, s • deriv Y s =
        TriangularEuler.linearPart (Y s) + s • forcing k s (Y s)) ∧
      (∀ s ∈ Ioo (-d) d, s ≠ 0 → HasDerivAt Y
        (s⁻¹ • TriangularEuler.linearPart (Y s) + forcing k s (Y s)) s) ∧
      HasDerivAt Y (45 * k ^ 2 / 2, 6 * k ^ 2 / 5, -19 * k ^ 2 / 25) 0 := by
  obtain ⟨d, hd, hden, V, hnorm, heq, _⟩ := exists_fixedPoint k he
  let Y : ℝ → ℝ × ℝ × ℝ := IccExtend (neg_le_self hd.le) V
  let F : ℝ → ℝ × ℝ × ℝ := fun s => forcing k s (Y s)
  have hY : Continuous Y := V.continuous.Icc_extend'
  have hYnorm (s : ℝ) (hs : s ∈ Icc (-d) d) : ‖Y s‖ ≤ e := by
    dsimp only [Y]
    rw [IccExtend_of_mem (neg_le_self hd.le) _ hs]
    exact (V.norm_coe_le_norm _).trans hnorm
  have hYden (s : ℝ) (hs : s ∈ Icc (-d) d) :
      1 / 2 ≤ denominator k s (Y s) := hden s (abs_le.mpr hs) _ (hYnorm s hs)
  have hEq : EqOn Y (TriangularEuler.green F) (Icc (-d) d) := by
    intro s hs
    dsimp only [Y]
    rw [IccExtend_of_mem (neg_le_self hd.le) _ hs]
    exact heq ⟨s, hs⟩
  have hzero : Y 0 = 0 := (hEq ⟨by linarith, hd.le⟩).trans (TriangularEuler.green_zero F)
  have hF : ContinuousOn F (Icc (-d) d) := by
    apply (contDiffOn_forcing k).continuousOn.comp (continuousOn_id.prodMk hY.continuousOn)
    intro s hs
    change denominator k s (Y s) ≠ 0
    have hh := hYden s hs
    linarith
  have hgerm {s : ℝ} (hs : s ∈ Ioo (-d) d) : Y =ᶠ[𝓝 s] TriangularEuler.green F := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hEq ⟨ht.1.le, ht.2.le⟩
  have hsmooth : ContDiffOn ℝ ∞ Y (Ioo (-d) d) := by
    apply TriangularEuler.contDiffOn_of_eq_green (neg_lt_zero.mpr hd) hd hY.continuousOn
    · intro s hs
      apply contDiffAt_forcing
      have hh := hYden s ⟨hs.1.le, hs.2.le⟩
      linarith
    · exact hEq.mono Ioo_subset_Icc_self
  have hEuler (s : ℝ) (hs : s ∈ Ioo (-d) d) :
      s • deriv Y s = TriangularEuler.linearPart (Y s) + s • forcing k s (Y s) := by
    have hh := TriangularEuler.green_euler_equation_Icc (neg_nonpos.mpr hd.le) hd.le hF hs
    rw [← (hgerm hs).deriv_eq, ← (hgerm hs).eq_of_nhds] at hh
    exact hh
  refine ⟨d, hd, Y, hY, hsmooth, hzero,
    fun s hs => ⟨hYnorm s hs, hYden s hs⟩, hEq, hEuler, ?_, ?_⟩
  · intro s hs hne
    have hder := (TriangularEuler.hasDerivAt_green_Icc
      (neg_nonpos.mpr hd.le) hd.le hF hs).congr_of_eventuallyEq (hgerm hs)
    have heuler := congrArg (fun v : ℝ × ℝ × ℝ => s⁻¹ • v) (hEuler s hs)
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at heuler
    simpa only [heuler] using hder.differentiableAt.hasDerivAt
  · have hd0 := (TriangularEuler.hasDerivAt_green_zero
      (neg_lt_zero.mpr hd) hd hF).congr_of_eventuallyEq (hgerm ⟨by linarith, hd⟩)
    change HasDerivAt Y ((forcing k 0 (Y 0)).1, (2 / 5 : ℝ) • (forcing k 0 (Y 0)).2.1,
      (2 / 5 : ℝ) • (forcing k 0 (Y 0)).2.2 +
        (2 / 25 : ℝ) • (forcing k 0 (Y 0)).2.1) 0 at hd0
    rw [hzero, forcing_zero] at hd0
    convert hd0 using 1
    ext <;> simp only [smul_eq_mul] <;> ring

end BryantProfile
