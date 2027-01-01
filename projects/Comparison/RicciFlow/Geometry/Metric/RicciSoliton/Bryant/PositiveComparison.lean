/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Forcing
import RicciFlow.Analysis.ODE.TriangularEuler.PositiveComparison

/-! # Positive-germ comparison for actual shifted Bryant solutions

Both the protected buffer and the smaller closed comparison interval are
constructed. No negative equation, fixed-point identity or bound is an input.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace BryantProfile

/-- Two original continuous shifted solutions with zero initial value agree on
a constructed positive interval. Equations are required only where the actual
rational forcing is defined; denominator protection is part of the output. -/
theorem exists_eqOn_shifted_solutions (k : ℝ) {V W : ℝ → ℝ × ℝ × ℝ} {d e : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hV : ContinuousOn V (Ioo (-d) d)) (hW : ContinuousOn W (Ioo (-e) e))
    (hV0 : V 0 = 0) (hW0 : W 0 = 0)
    (hVe : ∀ s ∈ Ioo (0 : ℝ) d, denominator k s (V s) ≠ 0 →
      HasDerivAt V (s⁻¹ • TriangularEuler.linearPart (V s) + forcing k s (V s)) s)
    (hWe : ∀ s ∈ Ioo (0 : ℝ) e, denominator k s (W s) ≠ 0 →
      HasDerivAt W (s⁻¹ • TriangularEuler.linearPart (W s) + forcing k s (W s)) s) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧ r < e ∧ EqOn V W (Icc 0 r) ∧
      ∀ s ∈ Icc (0 : ℝ) r,
        1 / 2 ≤ denominator k s (V s) ∧ 1 / 2 ≤ denominator k s (W s) := by
  obtain ⟨d₀, M, L, hd₀, _, hL, hbox, hlip⟩ :=
    exists_uniform_forcing_bounds k (by norm_num : (0 : ℝ) < 1)
  have hVc : ContinuousAt V 0 := hV.continuousAt (Ioo_mem_nhds (by linarith) hd)
  have hWc : ContinuousAt W 0 := hW.continuousAt (Ioo_mem_nhds (by linarith) he)
  have hVn : ∀ᶠ s in 𝓝 (0 : ℝ), ‖V s‖ < 1 :=
    hVc.norm.eventually (Iio_mem_nhds (by simp [hV0]))
  have hWn : ∀ᶠ s in 𝓝 (0 : ℝ), ‖W s‖ < 1 :=
    hWc.norm.eventually (Iio_mem_nhds (by simp [hW0]))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hVn hWn)
  let ρ := min δ (min d (min e d₀)) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by
    have h := min_le_left δ (min d (min e d₀)); dsimp [ρ]; linarith
  have hρd : ρ < d := by
    have h := (min_le_right δ (min d (min e d₀))).trans (min_le_left d (min e d₀))
    dsimp [ρ]; linarith
  have hρe : ρ < e := by
    have h := ((min_le_right δ (min d (min e d₀))).trans
      (min_le_right d (min e d₀))).trans (min_le_left e d₀)
    dsimp [ρ]; linarith
  have hρd₀ : ρ ≤ d₀ := by
    have h := ((min_le_right δ (min d (min e d₀))).trans
      (min_le_right d (min e d₀))).trans (min_le_right e d₀)
    dsimp [ρ]; linarith
  have hb {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ρ) : ‖V s‖ ≤ 1 ∧ ‖W s‖ ≤ 1 := by
    have hh := hδsub (show s ∈ Metric.ball 0 δ by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans_lt hρδ)
    exact ⟨hh.1.le, hh.2.le⟩
  have ht {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ρ) : |s| ≤ d₀ := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans hρd₀
  have hden {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ρ) :
      1 / 2 ≤ denominator k s (V s) ∧ 1 / 2 ≤ denominator k s (W s) :=
    ⟨(hbox s (ht hs) (V s) (hb hs).1).1, (hbox s (ht hs) (W s) (hb hs).2).1⟩
  have hVI : ContinuousOn V (Icc (0 : ℝ) ρ) := hV.mono (by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans_lt hρd⟩)
  have hWI : ContinuousOn W (Icc (0 : ℝ) ρ) := hW.mono (by
    intro s hs; exact ⟨by linarith [hs.1], hs.2.trans_lt hρe⟩)
  have hF : ContinuousOn (fun s => forcing k s (V s)) (Icc (0 : ℝ) ρ) := by
    intro s hs
    exact (contDiffAt_forcing k (p := (s, V s))
      (by linarith only [(hden hs).1])).continuousAt.comp_continuousWithinAt
      (f := fun t : ℝ => (t, V t)) (continuousWithinAt_id.prodMk (hVI s hs))
  have hG : ContinuousOn (fun s => forcing k s (W s)) (Icc (0 : ℝ) ρ) := by
    intro s hs
    exact (contDiffAt_forcing k (p := (s, W s))
      (by linarith only [(hden hs).2])).continuousAt.comp_continuousWithinAt
      (f := fun t : ℝ => (t, W t)) (continuousWithinAt_id.prodMk (hWI s hs))
  have hVid := TriangularEuler.eq_green_of_hasDerivAt hρ hF hVc.continuousWithinAt hV0
    (fun s hs => hVe s ⟨hs.1, hs.2.trans hρd⟩
      (by linarith only [(hden ⟨hs.1.le, hs.2.le⟩).1]))
  have hWid := TriangularEuler.eq_green_of_hasDerivAt hρ hG hWc.continuousWithinAt hW0
    (fun s hs => hWe s ⟨hs.1, hs.2.trans hρe⟩
      (by linarith only [(hden ⟨hs.1.le, hs.2.le⟩).2]))
  let r := min (ρ / 2) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrL : r * L < 1 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (L + 1) by positivity)).mp
      (show r ≤ 1 / (2 * (L + 1)) from min_le_right _ _)
    nlinarith
  have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) ρ := Icc_subset_Icc le_rfl hrρ.le
  refine ⟨r, hr, hrρ.trans hρd, hrρ.trans hρe, ?_, fun s hs => hden (hsub hs)⟩
  apply TriangularEuler.eqOn_of_green_contraction hr.le hL hrL
    (hVI.mono hsub) (hWI.mono hsub) (hF.mono hsub) (hG.mono hsub)
  · intro s hs
    exact hVid ⟨hs.1, hs.2.trans_lt hrρ⟩
  · intro s hs
    exact hWid ⟨hs.1, hs.2.trans_lt hrρ⟩
  · intro s hs
    exact hlip s (ht (hsub hs)) (V s) (W s) (hb (hsub hs)).1 (hb (hsub hs)).2

end BryantProfile
