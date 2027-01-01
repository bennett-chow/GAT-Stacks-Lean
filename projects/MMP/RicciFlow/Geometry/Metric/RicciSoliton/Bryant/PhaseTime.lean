/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.PositiveTimeChange
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseEntry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.FirstIntegral

/-! # Actual original-profile phase time and its smooth inverse

The clock is anchored at a positive squared radius. Its open image, inverse and
reparameterized polynomial-field trajectory are constructed from original data.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- The actual derivative of regular phase time with respect to squared radius.
It is used only on a protected positive interval, never integrated from the tip. -/
def phaseClockRate (A B : ℝ → ℝ) (s : ℝ) : ℝ := phaseY A B s / (2 * s * A s)

/-- Actual original steady profiles produce a protected positive radius, their
anchored clock and smooth inverse, and the genuine reparameterized phase curve.
The conserved constant comes from the same radius and actual origin data. -/
theorem exists_phase_time_chart {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph ℝ ℝ), 0 < r ∧ r < d ∧
      (∀ s ∈ Icc (0 : ℝ) r, 1 / 2 < A s ∧ 1 < phaseY A B s ∧
        firstIntegralNumerator A B s = (-36 * k) * s * A s ^ 2) ∧
      (∀ s, e s = ∫ u in r / 2..s, phaseClockRate A B u) ∧
      r / 2 ∈ e.source ∧ e.source ⊆ Ioo (0 : ℝ) r ∧ e (r / 2) = 0 ∧
      (0 : ℝ) ∈ e.target ∧
      (∀ s ∈ e.source, 0 < phaseClockRate A B s ∧
        HasDerivAt e (phaseClockRate A B s) s ∧ ContDiffAt ℝ ∞ e s) ∧
      ∀ t ∈ e.target,
        HasDerivAt e.symm (phaseClockRate A B (e.symm t))⁻¹ t ∧
        ContDiffAt ℝ ∞ e.symm t ∧
        HasDerivAt (fun t => compactPhase A B (e.symm t))
          (BryantPhase.field (compactPhase A B (e.symm t))) t ∧
        ContDiffAt ℝ ∞ (fun t => compactPhase A B (e.symm t)) t ∧
        0 < (compactPhase A B (e.symm t)).1 ∧
        (compactPhase A B (e.symm t)).1 < 1 / 2 ∧
        0 < (compactPhase A B (e.symm t)).2 ∧
        BryantPhase.energy (compactPhase A B (e.symm t)) < 1 ∧
        (BryantPhase.field (compactPhase A B (e.symm t))).1 < 0 := by
  obtain ⟨r, hr, hrd, hp, hentry⟩ := exists_phase_entry_interval hd hA hB h0 hk hkneg
    (fun s hs => (heq s hs).1)
  have hsub : Ioo (0 : ℝ) r ⊆ Ioo (-d) d := by
    intro s hs
    exact ⟨by linarith [hs.1], lt_trans hs.2 hrd⟩
  have hpos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) :
      0 < A s ∧ 0 < phaseY A B s := by
    obtain ⟨ha, hy⟩ := hp s ⟨hs.1.le, hs.2.le⟩
    constructor <;> linarith
  have hαpos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) : 0 < phaseClockRate A B s :=
    div_pos (hpos s hs).2 (mul_pos (mul_pos (by norm_num) hs.1) (hpos s hs).1)
  have hα : ContDiffOn ℝ ∞ (phaseClockRate A B) (Ioo (0 : ℝ) r) :=
    ((contDiffOn_phaseY hA hB).mono hsub).div
      ((contDiffOn_const.mul contDiffOn_id).mul (hA.mono hsub))
      (fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hs.1))
        (ne_of_gt (hpos s hs).1))
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) :
      HasDerivAt (compactPhase A B)
        (phaseClockRate A B s • BryantPhase.field (compactPhase A B s)) s :=
    hasDerivAt_compactPhase
      ((hA.contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))).of_le (by simp))
      ((hB.contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))).of_le (by simp))
      (ne_of_gt hs.1) (ne_of_gt (hpos s hs).1) (ne_of_gt (hpos s hs).2)
      (heq s ⟨hs.1, lt_trans hs.2 hrd⟩)
  have hc : ContDiffOn ℝ ∞ (compactPhase A B) (Ioo (0 : ℝ) r) :=
    DifferentialGeometry.Analysis.ODE.contDiffOn_infty_of_hasDerivAt
      (v := fun s p => phaseClockRate A B s • BryantPhase.field p) isOpen_Ioo
      (fun s hs => ((hα.contDiffAt (isOpen_Ioo.mem_nhds hs)).comp
        (s, compactPhase A B s) contDiffAt_fst).smul
        ((BryantPhase.contDiff_field ∞).contDiffAt.comp
          (s, compactPhase A B s) contDiffAt_snd)) hderiv
  obtain ⟨e, he, hm, hsrc, he0, ht0, hde, hdi⟩ :=
    ODETimeChange.exists_positive_primitive_chart isOpen_Ioo ordConnected_Ioo
      (show r / 2 ∈ Ioo (0 : ℝ) r by constructor <;> linarith) hα hαpos
  have hfirst := first_integral_eq_on_Icc hd hA hB h0 hk hr.le hrd
    (fun s hs => ne_of_gt (by linarith [(hp s hs).1])) heq
  refine ⟨r, e, hr, hrd, ?_, he, hm, hsrc, he0, ht0, ?_, ?_⟩
  · intro s hs
    exact ⟨(hp s hs).1, (hp s hs).2, hfirst s hs⟩
  · intro s hs
    exact ⟨hαpos s (hsrc hs), hde s hs⟩
  · intro t ht
    have hs := hsrc (e.map_target ht)
    have hh := hentry (e.symm t) ⟨hs.1, hs.2.le⟩
    refine ⟨(hdi t ht).1, (hdi t ht).2, ?_, ?_,
      hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩
    · exact ODETimeChange.hasDerivAt_reparameterized e ht (ne_of_gt (hαpos _ hs))
        (hde _ (e.map_target ht)).1 (hderiv _ hs)
    · exact (hc.contDiffAt (isOpen_Ioo.mem_nhds hs)).comp t (hdi t ht).2

end BryantProfile
