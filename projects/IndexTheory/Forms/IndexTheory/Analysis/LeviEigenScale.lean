import IndexTheory.Analysis.LeviHeatIndexScale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Positive heat eigenvalues at dyadic times -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.LeviMcKeanSinger
open FibreTransport LeviL2
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

/-- A nonzero heat eigenvector has positive eigenvalue whenever that eigenvalue is nonzero. -/
theorem eigenvalue_pos (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) {f : Lp (Fib V) 2 μ} (hf0 : f ≠ 0) {m : ℝ} (hm : m ≠ 0)
    (hf : heatOp μ hP H hτT f = m • f) : 0 < m := by
  have h := heatOp_inner_self_nonneg μ hP H D hτ hτT f
  rw [hf, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right hn).mp h) (Ne.symm hm)

/-- The positive square root of a heat eigenvalue is its eigenvalue at half the time. -/
theorem eigen_half (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) {r : ℝ} (hr : 0 < r)
    (hf : heatOp μ hP H hτT f = (r * r) • f) :
    heatOp μ hP H (mem_Ioo_half hτT) f = r • f := by
  have hhalf : τ / 2 + τ / 2 = τ := add_halves τ
  have h2 : τ / 2 + τ / 2 ∈ Ioo 0 T := by rw [hhalf]; exact hτT
  have hd : heatOp μ hP H hτT = (heatOp μ hP H (mem_Ioo_half hτT)).comp
      (heatOp μ hP H (mem_Ioo_half hτT)) := by
    rw [← heatOp_congr μ hP H hhalf h2 hτT]
    exact heatOp_double μ hP H D (half_pos hτ.1) (by rw [hhalf]; exact hτ.2) _ h2
  set U := heatOp μ hP H (mem_Ioo_half hτT) with hU
  rw [hd, ContinuousLinearMap.comp_apply] at hf
  set w := U f - r • f with hw
  have hUw : U w = (-r) • w := by
    rw [hw, map_sub, map_smul, hf]
    module
  have hn := heatOp_inner_self_nonneg μ hP H D (mem_Ioo_half hτ) (mem_Ioo_half hτT) w
  rw [← hU, hUw, real_inner_smul_left, real_inner_self_eq_norm_sq] at hn
  have hs : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonneg_right hn (neg_neg_of_pos hr)
  have hz : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The scalar heat eigenvalue follows its exponential law along all dyadic times. -/
theorem eigen_dyadic (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) {m : ℝ} (hm : 0 < m)
    (hf : heatOp μ hP H hτT f = m • f) (n : ℕ) :
    heatOp μ hP H (pow_mem hτT n) f = Real.exp (Real.log m / 2 ^ n) • f := by
  induction n with
  | zero =>
    rw [heatOp_congr μ hP H (by simp : τ / 2 ^ 0 = τ) _ hτT]
    simpa only [pow_zero, div_one, Real.exp_log hm] using hf
  | succ n ih =>
    have e : τ / 2 ^ (n + 1) = τ / 2 ^ n / 2 := by rw [pow_succ, div_div]
    rw [heatOp_congr μ hP H e _ (mem_Ioo_half (pow_mem hτT n))]
    apply eigen_half μ hP H D (pow_mem hτ n) (pow_mem hτT n) f (Real.exp_pos _)
    rw [← Real.exp_add]
    convert ih using 2
    congr 1
    rw [pow_succ, ← add_div]
    field_simp
    ring

end IndexTheory.LeviMcKeanSinger
