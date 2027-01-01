/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Submanifold.Gauss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal curvatures in the proof of Huisken's theorem

First use the Gauss equation on two principal directions. The next five
results work in an orthonormal frame at a single point. In the reaction
term, use the principal curvatures twice, as values and as weights.
The last two results compare the centered support in a fixed normal direction
with the shrinking sphere by Cauchy's mean value theorem. They take as
inputs the support velocity, the endpoint value and, for the last result, the
two speed bounds. The geometric comparison, evolution equations and
convergence of the flow remain part of the written proof.
-/

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace RicciFlow.MeanCurvature

section Gauss

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Gauss evaluated on principal directions for a flat ambient curvature component.
Orthonormality is needed only to interpret the result as sectional curvature. -/
-- BEGIN READER gauss_principal
theorem gauss_principal [T2Space N] [T2Space M]
    {g : SmoothRiemannianMetric IN N} {G : SmoothRiemannianMetric I M} {f : N → M}
    (hf : ContMDiff IN I ∞ f)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      G.inner (f x) (mfderiv IN I f x u) (mfderiv IN I f x v) = g.inner x u v)
    (a : N) (X Y : TangentSpace IN a) (ν : TangentSpace I (f a)) (k l : ℝ)
    (hflat : Curvature.metricRm04StandardAt G (f a)
      (mfderiv IN I f a X) (mfderiv IN I f a Y)
      (mfderiv IN I f a Y) (mfderiv IN I f a X) = 0)
    (hunit : G.inner (f a) ν ν = 1)
    (hx : secondFundamentalFormAmbientAt g G f a X X = (-k) • ν)
    (hy : secondFundamentalFormAmbientAt g G f a Y Y = (-l) • ν)
    (hxy : secondFundamentalFormAmbientAt g G f a X Y = 0) :
    Curvature.metricRm04StandardAt g a X Y Y X = k * l := by
  rw [gauss_equation_of_inner_map hf hmetric, hflat, hx, hy, hxy, map_zero,
    zero_apply, (G.inner (f a)).map_smul,
    smul_apply, (G.inner (f a) ν).map_smul, hunit]
  simp
-- END READER gauss_principal

end Gauss

variable {ι : Type*}

section Sums

variable [Fintype ι]

/-- The weighted variance as a sum over ordered pairs, with no division. -/
-- BEGIN READER weighted_gap
theorem weighted_gap (w k : ι → ℝ) :
    2 * ((∑ i, w i) * (∑ i, w i * k i ^ 2) - (∑ i, w i * k i) ^ 2) =
      ∑ i, ∑ j, w i * w j * (k i - k j) ^ 2 := by
  let a := ∑ i, w i
  let b := ∑ i, w i * k i
  let c := ∑ i, w i * k i ^ 2
  calc
    _ = c * a + a * c - 2 * (b * b) := by unfold a b c; ring
    _ = _ := by
      unfold a b c
      rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum, Fintype.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
-- END READER weighted_gap

/-- The quartic term obtained by contracting Simons' identity. -/
-- BEGIN READER simons_gap
theorem simons_gap (k : ι → ℝ) :
    2 * ((∑ i, k i) * (∑ i, k i ^ 3) - (∑ i, k i ^ 2) ^ 2) =
      ∑ i, ∑ j, k i * k j * (k i - k j) ^ 2 := by
  simpa only [← pow_succ', ← sq] using weighted_gap k k
-- END READER simons_gap

/-- A lower bound on every principal curvature controls the unweighted variance. -/
-- BEGIN READER pinched_gap
theorem pinched_gap (k : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) (hk : ∀ i, m ≤ k i) :
    m ^ 2 * ((Fintype.card ι : ℝ) * (∑ i, k i ^ 2) - (∑ i, k i) ^ 2) ≤
      (∑ i, k i) * (∑ i, k i ^ 3) - (∑ i, k i ^ 2) ^ 2 := by
  have hu := weighted_gap (fun _ : ι => (1 : ℝ)) k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at hu
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [mul_left_comm, hu, simons_gap]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [sq m]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hk i) (hk j) hm (hm.trans (hk i)))
    (sq_nonneg _)
-- END READER pinched_gap


end Sums

/-- In a principal frame with parallel normalized shape operator, Codazzi
forces every component of the differential of the trace to vanish. -/
-- BEGIN READER trace_derivative_zero
theorem trace_derivative_zero [Nontrivial ι] [DecidableEq ι]
    (b d : ι → ℝ) (hb : ∀ i, 0 < b i)
    (codazzi : ∀ i j, d i * b j = d j * (if i = j then b j else 0)) :
    d = 0 := by
  funext i
  obtain ⟨j, hji⟩ := exists_ne i
  have h := codazzi i j
  rw [ite_eq_right (Ne.symm hji), mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (hb j).ne'
-- END READER trace_derivative_zero

/-- At a positive new maximum of the support quotient, the curvature
bound follows from the trace inequality and the sign of the reaction. -/
-- BEGIN READER support_quotient_bound
theorem support_quotient_bound {a u H S q n : ℝ} (ha : 0 < a) (hu : 2 * a ≤ u)
    (hq : 0 < q) (hn : 0 < n) (htrace : H ^ 2 ≤ n * S) (hquot : H = q * (u - a))
    (hmax : 0 ≤ 2 * H - a * S) :
    a ^ 2 * q ≤ 2 * n := by
  have hH : 0 < H := hquot.symm ▸ mul_pos hq (by linarith : 0 < u - a)
  have hlo : a * q ≤ H := by rw [hquot, mul_comm a]; gcongr; linarith
  have hhi : a * H ≤ 2 * n := by
    apply le_of_mul_le_mul_right _ hH
    calc
      _ = a * H ^ 2 := by ring
      _ ≤ a * (n * S) := mul_le_mul_of_nonneg_left htrace ha.le
      _ = n * (a * S) := by ring
      _ ≤ n * (2 * H) := mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = _ := by ring
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlo ha.le).trans hhi
-- END READER support_quotient_bound

/-- Fix the normal direction. The centered support vanishes at extinction.
Cauchy's mean value theorem relates today's support to the speed at a later
time, without requiring a derivative at the extinction time. -/
-- BEGIN READER support_speed_at_later_time
theorem support_speed_at_later_time {n t T : ℝ} {s H : ℝ → ℝ}
    (hn : 0 < n) (ht : t < T) (hc : ContinuousOn s (Set.Icc t T)) (hT : s T = 0)
    (hs : ∀ v ∈ Set.Ioo t T, HasDerivAt s (-H v) v) :
    ∃ u ∈ Set.Ioo t T,
      n * s t = Real.sqrt (2 * n * (T - t)) * (Real.sqrt (2 * n * (T - u)) * H u) := by
  let L (v : ℝ) := Real.sqrt (2 * n * (T - v))
  have hL : ContinuousOn L (Set.Icc t T) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).sqrt.continuousOn
  have hpos (v : ℝ) (hv : v < T) : 0 < 2 * n * (T - v) :=
    mul_pos (mul_pos two_pos hn) (sub_pos.mpr hv)
  have hd (v : ℝ) (hv : v ∈ Set.Ioo t T) :
      HasDerivAt L (2 * n * (-1) / (2 * L v)) v :=
    (((hasDerivAt_id' v).const_sub T).const_mul (2 * n)).sqrt (hpos v hv.2).ne'
  obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope s (fun v ↦ -H v)
    ht hc hs L (fun v ↦ 2 * n * (-1) / (2 * L v)) hL hd
  refine ⟨u, hu, ?_⟩
  have hzero : L T = 0 := by simp [L]
  have hLu : 0 < L u := Real.sqrt_pos.2 (hpos u hu.2)
  rw [hzero, hT, ← mul_div_assoc] at he
  have he' := (eq_div_iff (mul_pos two_pos hLu).ne').mp he
  change n * s t = L t * (L u * H u)
  linarith only [he']
-- END READER support_speed_at_later_time

/-- The speed bounds are in units of the shrinking sphere. They give support
bounds in the same fixed direction, centered at the extinction point. -/
-- BEGIN READER support_bounds_of_speed
theorem support_bounds_of_speed {n t T α δ : ℝ} {s H : ℝ → ℝ}
    (hn : 0 < n) (ht : t < T) (hc : ContinuousOn s (Set.Icc t T)) (hT : s T = 0)
    (hs : ∀ v ∈ Set.Ioo t T, HasDerivAt s (-H v) v)
    (hH : ∀ v ∈ Set.Ioo t T, Real.sqrt (2 * n * (T - v)) * H v ∈ Set.Icc α δ) :
    s t ∈ Set.Icc (α / n * Real.sqrt (2 * n * (T - t)))
      (δ / n * Real.sqrt (2 * n * (T - t))) := by
  obtain ⟨u, hu, he⟩ := support_speed_at_later_time hn ht hc hT hs
  have hL := Real.sqrt_nonneg (2 * n * (T - t))
  obtain ⟨hmin, hmax⟩ := hH u hu
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm (s t), he, mul_comm α]
    exact mul_le_mul_of_nonneg_left hmin hL
  · rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm (s t), he, mul_comm δ]
    exact mul_le_mul_of_nonneg_left hmax hL
-- END READER support_bounds_of_speed

end RicciFlow.MeanCurvature
