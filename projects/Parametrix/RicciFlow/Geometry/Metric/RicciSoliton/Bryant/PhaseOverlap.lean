/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseTime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseInvariance
import DifferentialGeometry.Analysis.ODE.Uniqueness

/-! # Actual overlap of original local profiles and forward phase dynamics

The two independent producers are matched on a constructed closed positive-time
interval. No original-field equation at negative times is used.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- Original local steady profiles construct both their true phase clock and
an independent global forward trajectory, identified on an actual positive
interval. The same protected radius retains the genuine first integral. -/
theorem exists_forward_phase_overlap {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ (r δ : ℝ) (e : OpenPartialHomeomorph ℝ ℝ) (γ : ℝ → ℝ × ℝ),
      0 < r ∧ r < d ∧ 0 < δ ∧
      (∀ s ∈ Icc (0 : ℝ) r, 1 / 2 < A s ∧ 1 < phaseY A B s ∧
        firstIntegralNumerator A B s = (-36 * k) * s * A s ^ 2) ∧
      (∀ s, e s = ∫ u in r / 2..s, phaseClockRate A B u) ∧
      r / 2 ∈ e.source ∧ e.source ⊆ Ioo (0 : ℝ) r ∧ e (r / 2) = 0 ∧
      (∀ s ∈ e.source, 0 < phaseClockRate A B s ∧
        HasDerivAt e (phaseClockRate A B s) s ∧ ContDiffAt ℝ ∞ e s) ∧
      (∀ t ∈ e.target, HasDerivAt e.symm (phaseClockRate A B (e.symm t))⁻¹ t ∧
        ContDiffAt ℝ ∞ e.symm t) ∧
      γ 0 = compactPhase A B (r / 2) ∧ ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (BryantPhase.field (γ t)) t ∧
        0 < (γ t).1 ∧ (γ t).1 < 1 / 2 ∧ 0 < (γ t).2 ∧
        (BryantPhase.field (γ t)).1 < 0 ∧
        BryantPhase.energy (γ t) ≤ BryantPhase.energy (compactPhase A B (r / 2)) ∧
        BryantPhase.energy (γ t) < 1) ∧
      Icc (0 : ℝ) δ ⊆ e.target ∧
      EqOn γ (fun t => compactPhase A B (e.symm t)) (Icc (0 : ℝ) δ) := by
  obtain ⟨r, e, hr, hrd, hp, he, hm, hsrc, he0, ht0, hde, hη⟩ :=
    exists_phase_time_chart hd hA hB h0 hk hkneg heq
  have hi : e.symm 0 = r / 2 := by simpa only [he0] using e.left_inv hm
  have hseed := hη 0 ht0
  rw [hi] at hseed
  obtain ⟨γ, hγ0, hγsm, hγ⟩ := BryantPhase.exists_forward_curve
    hseed.2.2.2.2.1 hseed.2.2.2.2.2.1 hseed.2.2.2.2.2.2.1
    hseed.2.2.2.2.2.2.2.1 hseed.2.2.2.2.2.2.2.2
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds ht0)
  have htarget : Icc (0 : ℝ) (ε / 2) ⊆ e.target := by
    intro t ht
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hg : IsIntegralCurveOn γ (fun _ => BryantPhase.field) (Icc (0 : ℝ) (ε / 2)) :=
    fun t ht => (hγ t ht.1).1.hasDerivWithinAt
  have hl : IsIntegralCurveOn (fun t => compactPhase A B (e.symm t))
      (fun _ => BryantPhase.field) (Icc (0 : ℝ) (ε / 2)) :=
    fun t ht => (hη t (htarget ht)).2.2.1.hasDerivWithinAt
  have hequal := DifferentialGeometry.Analysis.ODE.IsIntegralCurveOn.eqOn_of_contDiffOn
    hg hl ordConnected_Icc ((BryantPhase.contDiff_field 1).comp contDiff_snd).contDiffOn
    (show (0 : ℝ) ∈ Icc (0 : ℝ) (ε / 2) by constructor <;> linarith)
    (show γ 0 = compactPhase A B (e.symm 0) by rw [hi, hγ0])
  exact ⟨r, ε / 2, e, γ, hr, hrd, by linarith, hp, he, hm, hsrc, he0, hde,
    fun t ht => ⟨(hη t ht).1, (hη t ht).2.1⟩, hγ0, hγsm, hγ, htarget, hequal⟩

end BryantProfile
