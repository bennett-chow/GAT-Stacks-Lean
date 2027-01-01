/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Convex.SupConvolution

/-! # Compact sup-convolution estimates for continuous data

At an attaining point of Ishii's sup-convolution, both the displacement and
the quadratic penalty tend uniformly to zero. The penalty estimate is needed
for the variable-coefficient terms in §1 of Ishii, Funkcialaj Ekvacioj 38
(1995), pp. 103–106.
-/

noncomputable section

open Set Filter DifferentialGeometry.Analysis.Convex
open scoped Topology

namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {u : X → ℝ}

/-- The center is an admissible competitor in the quadratic sup-convolution. -/
theorem le_supConvolutionOn_of_mem (hs : IsCompact s) (hu : ContinuousOn u s)
    {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ s) : u x ≤ supConvolutionOn s u ε x := by
  obtain ⟨M, hM⟩ := hs.bddAbove_image hu
  have hb : BddAbove ((fun y => u y - dist x y ^ 2 / (2 * ε)) '' s) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))).trans
      (hM (mem_image_of_mem _ hy))
  simpa only [supConvolutionOn, dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using
    le_csSup hb (mem_image_of_mem (fun y => u y - dist x y ^ 2 / (2 * ε)) hx)

/-- Uniform localization of every maximizer, including the vanishing penalty
needed when the drift and diffusion depend on the base point. -/
theorem eventually_supConvolutionOn_maximizer_estimates (hs : IsCompact s)
    (hu : ContinuousOn u s) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ s, ∀ y ∈ s,
      supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε) →
        dist x y < ρ ∧ dist x y ^ 2 / (2 * ε) < η ∧
          dist (supConvolutionOn s u ε x) (u x) < η := by
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hu) η hη
  let d := min r ρ
  have hd : 0 < d := lt_min hr hρ
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hu
  let B := |M| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hsmall : 0 < d ^ 2 / (4 * B) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hsmall] with ε hε x hx y hy hmax
  have hlo := le_supConvolutionOn_of_mem hs hu hε.1 hx
  have hpen : dist x y ^ 2 / (2 * ε) ≤ u y - u x := by linarith [hmax]
  have bound (z : X) (hz : z ∈ s) : |u z| ≤ B := by
    simpa only [Real.norm_eq_abs] using (hM z hz).trans
      ((le_abs_self M).trans (show |M| ≤ B by dsimp [B]; linarith))
  have hosc : u y - u x ≤ 2 * B := by
    linarith [(abs_le.mp (bound y hy)).2, (abs_le.mp (bound x hx)).1]
  have hdxy : dist x y < d := by
    have h₁ := (div_le_iff₀ (show 0 < 2 * ε by linarith [hε.1])).mp (hpen.trans hosc)
    have h₂ := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hε.2
    exact (sq_lt_sq₀ dist_nonneg hd.le).mp (by linarith only [h₁, h₂])
  have hyx : u y - u x < η := by
    have hh := hmod y hy x hx (dist_comm x y ▸ hdxy.trans_le (min_le_left _ _))
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hh)
  refine ⟨hdxy.trans_le (min_le_right _ _), hpen.trans_lt hyx, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo), hmax]
  linarith [div_nonneg (sq_nonneg (dist x y)) (show 0 ≤ 2 * ε by linarith [hε.1])]

/-- Uniform convergence on the compact regularization set requires only
continuity of the function there. -/
theorem tendstoUniformlyOn_supConvolutionOn_of_continuousOn (hs : IsCompact s)
    (hu : ContinuousOn u s) :
    TendstoUniformlyOn (fun ε => supConvolutionOn s u ε) u (𝓝[>] (0 : ℝ)) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [eventually_supConvolutionOn_maximizer_estimates hs hu zero_lt_one hη]
    with ε he x hx
  obtain ⟨y, hy, hmax⟩ := exists_supConvolutionOn_eq_of_isCompact hs ⟨x, hx⟩
    hu.upperSemicontinuousOn ε x
  simpa only [dist_comm] using (he x hx y hy hmax).2.2

end RicciFlow.VolumeDichotomy
