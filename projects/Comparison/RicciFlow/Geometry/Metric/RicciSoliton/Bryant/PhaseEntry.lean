/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.OriginalPhase
import RicciFlow.Analysis.Calculus.Deriv.OneSidedSign

/-! # Genuine entry into the Bryant phase region

All strict inequalities follow from actual derivatives of the original local
profiles. The interval and protected denominators are outputs.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- Every negative-slope original smooth steady germ enters the compact phase
region on a whole positive interval. The additional original-branch curvature
signs are derived separately, not inferred from the phase energy inequality. -/
theorem exists_phase_entry_interval {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧
      (∀ s ∈ Icc (0 : ℝ) r, 1 / 2 < A s ∧ 1 < phaseY A B s) ∧
      ∀ s ∈ Ioc (0 : ℝ) r,
        0 < (compactPhase A B s).1 ∧ (compactPhase A B s).1 < 1 / 2 ∧
        0 < (compactPhase A B s).2 ∧ BryantPhase.energy (compactPhase A B s) < 1 ∧
        (BryantPhase.field (compactPhase A B s)).1 < 0 ∧
        0 < radialProfileSlope A s ∧ radialProfileSlope A s < 1 ∧
        2 * radialProfileSlope A s < phaseY A B s ∧
        radialProfileSlope A s ^ 2 - radialProfileSlope A s * phaseY A B s + 1 < 0 := by
  let x := radialProfileSlope A
  let y := phaseY A B
  let X := fun s => (compactPhase A B s).1
  let Y := fun s => (compactPhase A B s).2
  obtain ⟨hx, hy⟩ := phase_origin_derivatives hd hA hB h0 hk heq
  obtain ⟨hX, hY⟩ := compactPhase_origin_derivatives hd hA hB h0 hk heq
  change HasDerivAt x (3 * k) 0 at hx
  change HasDerivAt y (-6 * k) 0 at hy
  change HasDerivAt X (3 * k) 0 at hX
  change HasDerivAt Y (3 * k / 2) 0 at hY
  have hx0 : x 0 = 1 := by simp [x, radialProfileSlope, h0]
  have hy0 : y 0 = 2 := phaseY_zero h0
  have hX0 : X 0 = 1 / 2 := congrArg Prod.fst (compactPhase_zero (B := B) h0)
  have hY0 : Y 0 = 1 / 2 := congrArg Prod.snd (compactPhase_zero (B := B) h0)
  have hL : HasDerivAt (fun s => BryantPhase.energy (compactPhase A B s)) (9 * k) 0 := by
    have h := ((hX.pow 2).add (hY.pow 2)).const_mul 2
    change HasDerivAt (fun s => 2 * (X s ^ 2 + Y s ^ 2)) _ 0 at h ⊢
    convert h using 1
    rw [hX0, hY0]
    ring
  have hP : HasDerivAt (fun s => (BryantPhase.field (compactPhase A B s)).1) (3 * k) 0 := by
    have h := (((hX.pow 3).const_mul 2).sub hX).add (hY.pow 2)
    change HasDerivAt (fun s => 2 * X s ^ 3 - X s + Y s ^ 2) _ 0 at h ⊢
    convert h using 1
    rw [hX0, hY0]
    ring
  have hD : HasDerivAt (fun s => x s ^ 2 - x s * y s + 1) (6 * k) 0 := by
    have h := ((hx.pow 2).sub (hx.mul hy)).add_const 1
    change HasDerivAt (fun s => x s ^ 2 - x s * y s + 1) _ 0 at h
    convert h using 1
    rw [hx0, hy0]
    ring
  have hAc : ContinuousAt A 0 := hA.continuousOn.continuousAt
    (Ioo_mem_nhds (by linarith) hd)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s < d ∧ 1 / 2 < A s ∧ 1 < y s ∧
      0 < X s ∧ X s < 1 / 2 ∧ 0 < Y s ∧
      BryantPhase.energy (compactPhase A B s) < 1 ∧
      (BryantPhase.field (compactPhase A B s)).1 < 0 ∧
      0 < x s ∧ x s < 1 ∧ x s ^ 2 - x s * y s + 1 < 0 := by
    have ha := hAc.eventually_const_lt (show (1 / 2 : ℝ) < A 0 by rw [h0]; norm_num)
    have hypos := hy.continuousAt.eventually_const_lt (show (1 : ℝ) < y 0 by rw [hy0]; norm_num)
    have hXpos := hX.continuousAt.eventually_const_lt (show (0 : ℝ) < X 0 by rw [hX0]; norm_num)
    have hYpos := hY.continuousAt.eventually_const_lt (show (0 : ℝ) < Y 0 by rw [hY0]; norm_num)
    have hxpos := hx.continuousAt.eventually_const_lt (show (0 : ℝ) < x 0 by rw [hx0]; norm_num)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hd),
      ha.filter_mono nhdsWithin_le_nhds, hypos.filter_mono nhdsWithin_le_nhds,
      hXpos.filter_mono nhdsWithin_le_nhds, hYpos.filter_mono nhdsWithin_le_nhds,
      hxpos.filter_mono nhdsWithin_le_nhds,
      hX.eventually_lt_nhdsGT (by linarith), hL.eventually_lt_nhdsGT (by linarith),
      hP.eventually_lt_nhdsGT (by linarith), hx.eventually_lt_nhdsGT (by linarith),
      hD.eventually_lt_nhdsGT (by linarith)] with
      s hsd ha hypos hXpos hYpos hxpos hXlt hLl hPl hxlt hDl
    have hL0 : BryantPhase.energy (compactPhase A B 0) = 1 := by
      rw [compactPhase_zero h0]; norm_num [BryantPhase.energy]
    have hP0 : (BryantPhase.field (compactPhase A B 0)).1 = 0 := by
      rw [compactPhase_zero h0]; norm_num [BryantPhase.field]
    refine ⟨hsd, ha, hypos, hXpos, ?_, hYpos, ?_, ?_, hxpos, ?_, ?_⟩
    · simpa only [hX0] using hXlt
    · simpa only [hL0] using hLl
    · simpa only [hP0] using hPl
    · simpa only [hx0] using hxlt
    · norm_num [hx0, hy0] at hDl
      exact hDl
  obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  have hrd := (hb ⟨hr, le_rfl⟩).1
  refine ⟨r, hr, hrd, ?_, ?_⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      rw [h0, phaseY_zero h0]
      norm_num
    · exact ⟨(hb ⟨h, hs.2⟩).2.1, (hb ⟨h, hs.2⟩).2.2.1⟩
  · intro s hs
    obtain ⟨_, _, hyp, hXp, hXl, hYp, hLl, hPl, hxp, hxl, hDl⟩ := hb hs
    refine ⟨hXp, hXl, hYp, hLl, hPl, hxp, hxl, ?_, hDl⟩
    have hyp' : 0 < y s := by linarith
    change x s / y s < 1 / 2 at hXl
    have hh := (div_lt_iff₀ hyp').mp hXl
    change 2 * x s < y s
    linarith

end BryantProfile
