import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Uniform convergence on interior Euclidean balls from slope control and L² convergence. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace DifferentialGeometry
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem uniform_on_closedBall_of_lipschitzOn_eLpNorm {n : ℕ} {t s r : ℝ} (hts : t < s) (hsr : s ≤ r)
    {C : ℝ≥0} {f : ℕ → Euc n → ℝ} (hl : ∀ i, LipschitzOnWith C (f i) (ball 0 s))
    (he : Tendsto (fun i => eLpNorm (f i) 2 (volume.restrict (ball 0 r))) atTop (𝓝 0)) :
    TendstoUniformlyOn f (fun _ => 0) atTop (closedBall 0 t) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let b : ℝ := min ((s-t)/2) (ε/(4*((C:ℝ)+1)))
  have hb : 0 < b := lt_min (by linarith) (div_pos hε (by positivity))
  have hbs : b + t < s := by linarith [min_le_left ((s-t)/2) (ε/(4*((C:ℝ)+1)))]
  have hCb : C * b ≤ ε / 2 := by
    have h : b * (4 * ((C:ℝ)+1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith [show (0:ℝ) ≤ C from C.coe_nonneg]
  let N (x : Euc n) := eLpNorm (fun _ : Euc n => ε/2) 2 (volume.restrict (ball x b))
  have hNe (x : Euc n) : N x = ‖ε/2‖ₑ * volume (ball (0 : Euc n) b) ^ (1/(2 : ℝ)) := by
    dsimp only [N]
    rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ,
      Measure.addHaar_ball_center volume x b]
    norm_num
  have hN : 0 < N (0 : Euc n) := by
    rw [hNe]
    apply ENNReal.mul_pos
    · exact enorm_ne_zero.mpr (half_pos hε).ne'
    · exact (ENNReal.rpow_pos_of_nonneg (measure_ball_pos volume (0 : Euc n) hb)
        (by positivity)).ne'
  filter_upwards [he.eventually_lt_const hN] with i hi
  intro x hx
  rw [Real.dist_eq, zero_sub, abs_neg]
  by_contra! hn
  have hx' : x ∈ ball (0 : Euc n) s := closedBall_subset_ball hts hx
  have hsub : ball x b ⊆ ball 0 s := by
    intro y hy
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle y x 0) (by
      linarith [mem_ball.mp hy, mem_closedBall.mp hx]))
  have hm : N x ≤ eLpNorm (f i) 2 (volume.restrict (ball 0 r)) := by
    apply le_trans _ (eLpNorm_mono_measure _ (volume.restrict_mono_set
      (hsub.trans (ball_subset_ball hsr))))
    apply eLpNorm_mono_ae aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_ball (x := x) (ε := b)).measurableSet]
      with y hy
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp (hl i) y (hsub hy) x hx'
    have hle := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le C.coe_nonneg
    have ht := abs_sub_abs_le_abs_sub (f i x) (f i y)
    rw [Real.dist_eq, abs_sub_comm] at hdist
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hε), Real.norm_eq_abs]
    linarith
  rw [hNe x, ← hNe 0] at hm
  exact (not_le_of_gt hi) hm

end DifferentialGeometry
