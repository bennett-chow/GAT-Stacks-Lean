/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.GlobalProfiles
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseCurvature

/-! # Original global profiles with actual strict warping signs -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantProfile
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

private theorem warping_mul_second_deriv {G H : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (r : ℝ)
    (ht : radialSteadyTangentialResidual G H (r ^ 2) = 0) :
    radialProfileWarping G r * deriv (deriv (radialProfileWarping G)) r =
      radialProfileSlope G (r ^ 2) ^ 2 -
        radialProfileSlope G (r ^ 2) * phaseY G H (r ^ 2) + 1 := by
  rw [deriv_deriv_radialProfileWarping hG]
  dsimp [radialSteadyTangentialResidual] at ht
  dsimp [radialProfileWarping, radialProfileSlope, phaseY, radialSolitonMomentum]
  linear_combination -ht

/-- Original negative-slope steady profiles produce global positive profiles
with the same tip germs and actual strict curvature signs at every positive
physical radius. The phase-entry interval is selected before continuation. -/
theorem exists_global_profiles_with_warping_signs {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ G H : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ H ∧ (∀ s, 0 < G s) ∧
      G =ᶠ[𝓝 0] A ∧ H =ᶠ[𝓝 0] B ∧
      (∀ s : ℝ, 0 < s → radialSteadyRadialResidual G H s = 0 ∧
        radialSteadyTangentialResidual G H s = 0) ∧
      (∀ r : ℝ, 0 < r → 0 < radialProfileWarping G r ∧
        0 < deriv (radialProfileWarping G) r ∧ deriv (radialProfileWarping G) r < 1 ∧
        deriv (deriv (radialProfileWarping G)) r < 0) ∧
      ∀ s : ℝ, 0 < s → 0 < radialProfileSlope G s ∧ radialProfileSlope G s < 1 ∧
        radialProfileSlope G s ^ 2 - radialProfileSlope G s * phaseY G H s + 1 < 0 := by
  obtain ⟨d₁, hd₁, hd₁d, hprotect, hentry⟩ :=
    exists_phase_entry_interval hd hA hB h0 hk hkneg (fun s hs => (heq s hs).1)
  have hsub : Ioo (-d₁) d₁ ⊆ Ioo (-d) d := fun s hs =>
    ⟨by linarith [hs.1], hs.2.trans hd₁d⟩
  have heq₁ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) d₁) := heq s ⟨hs.1, hs.2.trans hd₁d⟩
  obtain ⟨ρ, δ, γ, G, H, hρ, hρd, hδ, hC, hr₀, ha, haδ, hcρ, hγsm, hγ0,
      hγ, hwm, _, hG, hH, hGp, hG0, hH0, hGc, hHc, hin, hout, hres⟩ :=
    exists_global_profiles hd₁ (hA.mono hsub) (hB.mono hsub) h0 hk hkneg heq₁
  let C := -36 * k
  let r₀ := Real.sqrt (ρ / 2)
  let R := BryantPhase.radialCoordinate C γ r₀
  let W := BryantPhase.radialWarping C γ r₀
  let a := R (δ / 2)
  let c := a ^ 2
  have hap : 0 < a := hr₀.trans ha
  have hcp : 0 < c := sq_pos_of_pos hap
  have hseed : ρ / 2 ∈ Ioc (0 : ℝ) d₁ := ⟨by linarith, by linarith⟩
  have hyseed : phaseY A B (ρ / 2) ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num) (hprotect _ ⟨hseed.1.le, hseed.2⟩).2)
  have hq0 : BryantPhase.phaseQ (γ 0) < 0 := by
    rw [hγ0, BryantPhase.phaseQ_eq_original_numerator hyseed]
    exact div_neg_of_neg_of_pos (hentry _ hseed).2.2.2.2.2.2.2.2 (sq_pos_of_ne_zero hyseed)
  have htail := BryantPhase.actual_tail_signs hγsm hC (hγ 0 (by simp)).2.2.2.2.2.2
    (fun t ht => (hγ t ht).2.2.2.2.2.1) (fun t ht => (hγ t ht).1)
    (fun t ht => ⟨(hγ t ht).2.1, (hγ t ht).2.2.1⟩)
    (fun t ht => (hγ t ht).2.2.2.1) hq0 r₀
  have hdom (r : ℝ) (hr : r ∈ Ioo r₀ a) : r ^ 2 ∈ Ioc (0 : ℝ) d₁ := by
    have hrp := hr₀.trans hr.1
    have hsq : r ^ 2 < a ^ 2 := sq_lt_sq₀ hrp.le hap.le |>.2 hr.2
    exact ⟨sq_pos_of_pos hrp, (hsq.trans (hcρ.trans hρd)).le⟩
  have hslope : ∀ r ∈ Ioi r₀, deriv W r < 1 :=
    BryantPhase.actual_original_overlap_slope_bound ha hA
      (fun r hr => ⟨by linarith [(hdom r hr).1], (hdom r hr).2.trans_lt hd₁d⟩)
      (fun r hr => hwm ⟨hr.1, hr.2.trans haδ⟩)
      (fun r hr => (hentry _ (hdom r hr)).2.2.2.2.2.2.1)
      (fun r hr => (htail r hr).2.2)
  have hsign : ∀ r : ℝ, 0 < r → 0 < radialProfileWarping G r ∧
      0 < deriv (radialProfileWarping G) r ∧ deriv (radialProfileWarping G) r < 1 ∧
      deriv (deriv (radialProfileWarping G)) r < 0 := by
    intro r hr
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hwp : 0 < radialProfileWarping G r := mul_pos hr (hGp _)
    by_cases hs : r ^ 2 ≤ c
    · have hgerms : G =ᶠ[𝓝 (r ^ 2)] A ∧ H =ᶠ[𝓝 (r ^ 2)] B := by
        rcases eq_or_lt_of_le hs with he | hl
        · simpa only [he] using And.intro hGc hHc
        · constructor
          · filter_upwards [Ioo_mem_nhds hr2 hl] with s ht
            exact (hin s ⟨ht.1, ht.2.le⟩).1
          · filter_upwards [Ioo_mem_nhds hr2 hl] with s ht
            exact (hin s ⟨ht.1, ht.2.le⟩).2
      have hx : radialProfileSlope G (r ^ 2) = radialProfileSlope A (r ^ 2) := by
        simp only [radialProfileSlope, hgerms.1.eq_of_nhds, hgerms.1.deriv_eq]
      have hy : phaseY G H (r ^ 2) = phaseY A B (r ^ 2) := by
        simp only [phaseY, radialSolitonMomentum, hx, hgerms.1.eq_of_nhds, hgerms.2.deriv_eq]
      have he := hentry (r ^ 2) ⟨hr2, hs.trans (hcρ.trans hρd).le⟩
      have hid := warping_mul_second_deriv hG r (hres (r ^ 2) hr2).2
      have hneg : radialProfileWarping G r * deriv (deriv (radialProfileWarping G)) r < 0 := by
        rw [hid, hx, hy]
        exact he.2.2.2.2.2.2.2.2
      refine ⟨hwp, ?_, ?_, by nlinarith⟩
      · rw [deriv_radialProfileWarping hG, hx]
        exact he.2.2.2.2.2.1
      · rw [deriv_radialProfileWarping hG, hx]
        exact he.2.2.2.2.2.2.1
    · have hcs : c < r ^ 2 := lt_of_not_ge hs
      have har : a < r := (sq_lt_sq₀ hap.le hr.le).mp hcs
      have hr₀r : r₀ < r := ha.trans har
      have hforms := hout
      have hgg : G =ᶠ[𝓝 (r ^ 2)] (fun s => W (Real.sqrt s) / Real.sqrt s) := by
        filter_upwards [Ioi_mem_nhds hcs] with s ht
        exact (hforms s ht).1
      have hhg : H =ᶠ[𝓝 (r ^ 2)] (fun s =>
          BryantPhase.radialPotential C γ r₀ a (B (a ^ 2)) (Real.sqrt s)) := by
        filter_upwards [Ioi_mem_nhds hcs] with s ht
        exact (hforms s ht).2
      have hwg := (tail_formulas_give_radial_germs hr hgg hhg).1
      refine ⟨hwp, ?_, ?_, ?_⟩
      · rw [hwg.deriv_eq]
        exact (htail r hr₀r).2.1
      · rw [hwg.deriv_eq]
        exact hslope r hr₀r
      · rw [hwg.deriv.deriv_eq]
        exact (htail r hr₀r).2.2
  refine ⟨G, H, hG, hH, hGp, hG0, hH0, hres, hsign, ?_⟩
  intro s hs
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsqrt : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  obtain ⟨hwp, hdp, hdl, hdd⟩ := hsign (Real.sqrt s) hr
  have hx : deriv (radialProfileWarping G) (Real.sqrt s) = radialProfileSlope G s := by
    rw [deriv_radialProfileWarping hG, hsqrt]
  refine ⟨hx ▸ hdp, hx ▸ hdl, ?_⟩
  have he := warping_mul_second_deriv hG (Real.sqrt s) (by
    rw [hsqrt]
    exact (hres s hs).2)
  rw [hsqrt] at he
  rw [← he]
  exact mul_neg_of_pos_of_neg hwp hdd

end BryantProfile
