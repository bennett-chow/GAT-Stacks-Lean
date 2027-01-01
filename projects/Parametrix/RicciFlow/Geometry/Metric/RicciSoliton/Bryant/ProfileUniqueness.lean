/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.OriginalVariables
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PositiveComparison
import RicciFlow.Analysis.Integration.Primitive

/-! # Uniqueness of the original positive radial steady germ

The inputs are the actual local profiles and their positive residual equations.
The common protected radius, divided variables and integral comparison are derived.
-/
noncomputable section
open Set
open scoped ContDiff Topology
open DifferentialGeometry.Geometry
namespace BryantProfile

/-- Original locally smooth steady profiles with the same initial radial derivative
and potential anchor agree on a constructed nonnegative interval. No equation on
the negative side, global regularity or preselected comparison radius is assumed. -/
theorem exists_eqOn_profiles (k b : ℝ) {A B C D : ℝ → ℝ} {d e : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (hC : ContDiffOn ℝ ∞ C (Ioo (-e) e)) (hD : ContDiffOn ℝ ∞ D (Ioo (-e) e))
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hAk : deriv A 0 = k) (hCk : deriv C 0 = k)
    (hB0 : B 0 = b) (hD0 : D 0 = b)
    (hAB : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0)
    (hCD : ∀ s ∈ Ioo (0 : ℝ) e,
      radialSteadyRadialResidual C D s = 0 ∧ radialSteadyTangentialResidual C D s = 0) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧ r < e ∧ EqOn A C (Icc 0 r) ∧ EqOn B D (Icc 0 r) := by
  have hVe : ∀ s ∈ Ioo (0 : ℝ) d, denominator k s (shiftedProfile k A B s) ≠ 0 →
      HasDerivAt (shiftedProfile k A B)
        (s⁻¹ • TriangularEuler.linearPart (shiftedProfile k A B s) +
          forcing k s (shiftedProfile k A B s)) s := by
    intro s hs hp
    have hm : s ∈ Ioo (-d) d := ⟨by linarith [hs.1], hs.2⟩
    apply hasDerivAt_shiftedProfile k
      ((hA.contDiffAt (isOpen_Ioo.mem_nhds hm)).of_le (by simp))
      ((hB.contDiffAt (isOpen_Ioo.mem_nhds hm)).of_le (by simp))
      hA0 (ne_of_gt hs.1) _ (hAB s hs)
    simpa only [denominator_shiftedProfile k hA0] using hp
  have hWe : ∀ s ∈ Ioo (0 : ℝ) e, denominator k s (shiftedProfile k C D s) ≠ 0 →
      HasDerivAt (shiftedProfile k C D)
        (s⁻¹ • TriangularEuler.linearPart (shiftedProfile k C D s) +
          forcing k s (shiftedProfile k C D s)) s := by
    intro s hs hp
    have hm : s ∈ Ioo (-e) e := ⟨by linarith [hs.1], hs.2⟩
    apply hasDerivAt_shiftedProfile k
      ((hC.contDiffAt (isOpen_Ioo.mem_nhds hm)).of_le (by simp))
      ((hD.contDiffAt (isOpen_Ioo.mem_nhds hm)).of_le (by simp))
      hC0 (ne_of_gt hs.1) _ (hCD s hs)
    simpa only [denominator_shiftedProfile k hC0] using hp
  obtain ⟨r, hr, hrd, hre, hv, hden⟩ := exists_eqOn_shifted_solutions k hd he
    (continuousOn_shiftedProfile k hd hA hB) (continuousOn_shiftedProfile k he hC hD)
    (shiftedProfile_zero hd hA hB hA0 hAk (fun s hs => (hAB s hs).1))
    (shiftedProfile_zero he hC hD hC0 hCk (fun s hs => (hCD s hs).1)) hVe hWe
  have hu : EqOn (dividedProfile A B) (dividedProfile C D) (Icc (0 : ℝ) r) := by
    intro s hs
    have h := coordinates.injective (hv hs)
    exact sub_left_inj.mp h
  have hAC : EqOn A C (Icc (0 : ℝ) r) := by
    intro s hs
    rw [radialProfile_eq_dividedProfile (B := B) hA0 s,
      radialProfile_eq_dividedProfile (B := D) hC0 s, hu hs]
  have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) : A s ≠ 0 := by
    have h := (hden s hs).1
    rw [denominator_shiftedProfile k hA0] at h
    linarith only [h]
  have hdB : EqOn (deriv B) (deriv D) (Icc (0 : ℝ) r) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      rw [origin_compatibility_of_local_profiles hd hA hB hA0
        (fun s hs => (hAB s hs).1),
        origin_compatibility_of_local_profiles he hC hD hC0
        (fun s hs => (hCD s hs).1), hAk, hCk]
    · have hz : radialSolitonMomentum A B s = radialSolitonMomentum C D s := by
        rw [momentum_eq_dividedProfile A B s, momentum_eq_dividedProfile C D s, hu hs]
      simp only [radialSolitonMomentum, ← hAC hs] at hz
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (hpos hs)) hz
  have hsubd : Icc (0 : ℝ) r ⊆ Ioo (-d) d := by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans_lt hrd⟩
  have hsube : Icc (0 : ℝ) r ⊆ Ioo (-e) e := by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans_lt hre⟩
  have hcont : ContinuousOn (deriv B) (Icc (0 : ℝ) r) :=
    (hB.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).continuousOn.mono hsubd
  have hBd : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt B (deriv B s) s := fun s hs =>
    ((hB.contDiffAt (isOpen_Ioo.mem_nhds (hsubd hs))).differentiableAt (by simp)).hasDerivAt
  have hDd : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt D (deriv B s) s := by
    intro s hs
    rw [hdB hs]
    exact ((hD.contDiffAt (isOpen_Ioo.mem_nhds (hsube hs))).differentiableAt (by simp)).hasDerivAt
  have hBi := intervalIntegral.eqOn_primitive_of_hasDerivAt (convex_Icc 0 r).ordConnected
    (show (0 : ℝ) ∈ Icc 0 r from ⟨le_rfl, hr.le⟩) hcont hBd
  have hDi := intervalIntegral.eqOn_primitive_of_hasDerivAt (convex_Icc 0 r).ordConnected
    (show (0 : ℝ) ∈ Icc 0 r from ⟨le_rfl, hr.le⟩) hcont hDd
  refine ⟨r, hr, hrd, hre, hAC, ?_⟩
  intro s hs
  rw [hBi hs, hDi hs, hB0, hD0]

end BryantProfile
