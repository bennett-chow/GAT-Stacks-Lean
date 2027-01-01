/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PairCorrespondence

/-! Exact cone dilations on a proper pointed limit of approximate radial pairs. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Metric

private theorem tendsto_of_abs_sub_le {ι : Type*} {l : Filter ι} {f g e : ι → ℝ} {b : ℝ}
    (hg : Tendsto g l (𝓝 b)) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ j in l, |f j - g j| ≤ e j) : Tendsto f l (𝓝 b) := by
  apply hg.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  simpa only [Real.dist_eq, abs_sub_comm] using h

/-- Every fixed dilation factor and target point have an exact radial partner.
Uniformity in the test point allows passage to one compact limit for all tests. -/
theorem TendstoPointedGromovHausdorff.exists_exact_radial_pair {M : ℕ → Type*}
    [∀ i, MetricSpace (M i)] {o : ∀ i, M i} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {p : Y} (h : TendstoPointedGromovHausdorff M o p) (H : HasApproximateDilations o)
    (z : Y) {c : ℝ} (hc : 0 < c) : ∃ b : Y, ∀ y, radialDilationError p c z b y = 0 := by
  classical
  let R := fun j : ℕ => (j : ℝ) + (dist z p + 2)
  let T := fun j : ℕ => R j + c * (R j + 2) + 2
  let ε := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hR j : dist z p + 2 ≤ R j := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hRT j : R j ≤ T j := by
    have : 0 ≤ R j := (by positivity : 0 ≤ dist z p + 2).trans (hR j)
    dsimp [T]; nlinarith [mul_nonneg hc.le (by linarith : 0 ≤ R j + 2)]
  have hε j : 0 < ε j := by dsimp [ε]; positivity
  have hε₁ j : ε j ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose i C u x w b hu hw hx hb htest using
    fun j => exists_related_dilation_pair h H z hc (hR j) (hε j) (hε₁ j)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hεU := hεlim.mono_left hU
  obtain ⟨b₀, _, hb₀⟩ := (isCompact_closedBall p (c * (dist z p + 2) + 1)).ultrafilter_le_nhds'
    (U.map b) (show ∀ᶠ j in (U : Filter ℕ), b j ∈ closedBall p _ from Eventually.of_forall hb)
  have hblim : Tendsto b (U : Filter ℕ) (𝓝 b₀) := hb₀
  have close_pair {f g : ℕ → ℝ} {d : ℝ} (hg : Tendsto g (U : Filter ℕ) (𝓝 d))
      (hfg : ∀ᶠ j in (U : Filter ℕ), |f j - g j| ≤ ε j) : Tendsto f U (𝓝 d) :=
    tendsto_of_abs_sub_le hg hεU hfg
  have hxpert (v : ∀ j, M (i j)) (d : ℝ)
      (hv : Tendsto (fun j => dist (v j) (u j)) U (𝓝 d)) :
      Tendsto (fun j => dist (v j) (x j)) U (𝓝 d) := by
    apply close_pair hv
    filter_upwards with j
    simpa only [dist_comm (v j)] using (abs_dist_sub_le (x j) (u j) (v j)).trans (hx j).le
  have hox : Tendsto (fun j => dist (o (i j)) (x j)) U (𝓝 (dist p z)) := by
    apply hxpert (fun j => o (i j))
    apply close_pair tendsto_const_nhds
    exact Eventually.of_forall fun j => (C j).distortion (C j).center (hu j)
  refine ⟨b₀, fun y => ?_⟩
  obtain ⟨v, hv⟩ := exists_test_representatives hRlim hRT hε₁ C y
  have hvU : ∀ᶠ j in (U : Filter ℕ), (C j).rel (v j) y ∧ v j ∈ ball (o (i j)) (R j) := hU hv
  have hvw : Tendsto (fun j => dist (v j) (w j)) U (𝓝 (dist y b₀)) := by
    apply close_pair ((tendsto_const_nhds (x := y)).dist hblim)
    exact hvU.mono fun j hj => (C j).distortion hj.1 (hw j)
  have hvx : Tendsto (fun j => dist (v j) (x j)) U (𝓝 (dist y z)) := by
    apply hxpert v
    apply close_pair tendsto_const_nhds
    exact hvU.mono fun j hj => (C j).distortion hj.1 (hu j)
  have hov : Tendsto (fun j => dist (o (i j)) (v j)) U (𝓝 (dist p y)) := by
    apply close_pair tendsto_const_nhds
    exact hvU.mono fun j hj => (C j).distortion (C j).center hj.1
  have hE : Tendsto (fun j => radialDilationError (o (i j)) c (x j) (w j) (v j)) U
      (𝓝 (radialDilationError p c z b₀ y)) :=
    (hvw.pow 2).sub ((((hvx.pow 2).const_mul c).add ((hox.pow 2).const_mul (c^2-c))).add
      ((hov.pow 2).const_mul (1-c)))
  have hz : |radialDilationError p c z b₀ y| ≤ 0 := le_of_tendsto_of_tendsto hE.abs hεU
    (hvU.mono fun j hj => htest j (v j) hj.2)
  exact abs_nonpos_iff.mp hz

/-- The quadratic dilation structure on the actual proper pointed limit. -/
def TendstoPointedGromovHausdorff.coneDilationsOfApproximate {M : ℕ → Type*}
    [∀ i, MetricSpace (M i)] {o : ∀ i, M i} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {p : Y} (h : TendstoPointedGromovHausdorff M o p) (H : HasApproximateDilations o) :
    ConeDilations p where
  dilate c hc x := (h.exists_exact_radial_pair H x hc).choose
  dist_sq c hc x y := by
    have H' := sub_eq_zero.mp ((h.exists_exact_radial_pair H x hc).choose_spec y)
    rw [dist_comm _ y, dist_comm x y, dist_comm x p, dist_comm y p]
    exact H'

end Metric
