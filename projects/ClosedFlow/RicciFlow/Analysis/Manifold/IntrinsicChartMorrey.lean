/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartMorrey
import RicciFlow.Geometry.Metric.FiniteComponentChains
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Actual local chart Morrey estimates on an intrinsic ball

The charts are actual partial diffeomorphisms with metric bounds and actual
intrinsic fourth energy. The local derivative/volume and Morrey estimates
are derived and summed over a produced finite intrinsic chain. The entire
manifold need not be connected; the canonical compact component is used.
The selected-fiber energy theorem supplies the chart-energy bounds from the
upper original Gram Jacobian on each patch.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold
variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ N]
  [CompactSpace N] [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Uniform actual local charts and their intrinsic fourth energy imply
oscillation on the full intrinsic `h/10` ball. A fixed finite hop count is
constructed from `a`; no path, chain, connectedness, or local oscillation
estimate is supplied as input. All distances are those of the same metric. -/
theorem intrinsic_ball_oscillation_le_of_local_chart_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) N)
    {u : N → ℝ} (hu : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ u)
    (q : N) {a h P Q Henergy : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hHenergy : 0 ≤ Henergy)
    (hchart : ∀ x : N,
      riemannianEDistOf g q x < ENNReal.ofReal ((1 / 10 + a) * h) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) N ∞,
        Φ 0 = x ∧ Metric.ball 0 (2 * (a * h)) ⊆ Φ.source ∧
        (∀ y : N, riemannianEDistOf g x y < ENNReal.ofReal (a * h) →
          ∃ v ∈ Metric.ball 0 (a * h), Φ v = y) ∧
        (∀ z ∈ Metric.ball 0 (2 * (a * h)), ∀ v, ‖v‖ ^ 2 ≤ Q * g.inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ z v)) ∧
        (∀ z ∈ Metric.ball 0 (2 * (a * h)), ∀ v, g.inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ z v) ≤ P * ‖v‖ ^ 2) ∧
        (∫⁻ y in Φ '' Metric.ball 0 (2 * (a * h)),
          ENNReal.ofReal (normGradSqFun g u y ^ 2)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := N) g) ≤
              ENNReal.ofReal Henergy)
    {z : N} (hz : riemannianEDistOf g q z < ENNReal.ofReal (h / 10)) :
    |u z - u q| ≤ ((Nat.floor (1 / (10 * a)) + 1 : ℕ) : ℝ) *
      RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
        (a * h) ^ (1 / 2 : ℝ) * (P ^ 2 * Q * Henergy) ^ (1 / 4 : ℝ) := by
  let m : ℕ := Nat.floor (1 / (10 * a)) + 1
  let D := 1 / (200 * a)
  let R := 20 * a * h
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hDR : D * R = h / 10 := by
    dsimp only [D, R]
    field_simp [ha.ne']
    ring
  have hm : 20 * D < (m : ℝ) := by
    have hm' := Nat.lt_floor_add_one (1 / (10 * a))
    have hd : 20 * D = 1 / (10 * a) := by
      dsimp only [D]
      field_simp [ha.ne']
      ring
    simpa only [hd, m, Nat.cast_add, Nat.cast_one] using hm'
  have hma : (m : ℝ) * a ≤ 1 / 10 + a := by
    have hf := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (10 * a))
    calc
      (m : ℝ) * a = ((Nat.floor (1 / (10 * a)) : ℝ) + 1) * a := by
        simp only [m, Nat.cast_add, Nat.cast_one]
      _ ≤ (1 / (10 * a) + 1) * a :=
        mul_le_mul_of_nonneg_right (by linarith only [hf]) ha.le
      _ = 1 / 10 + a := by field_simp [ha.ne']
  obtain ⟨x, hx0, hxm, hhop⟩ :=
    RicciFlow.Geometry.Metric.exists_short_intrinsic_chain_in_component g q z hD hR
      (by rw [hDR]; exact hz) m hm
  have hhop' (k : ℕ) (hk : k < m) :
      riemannianEDistOf g (x k) (x (k + 1)) < ENNReal.ofReal (a * h) := by
    have he : R / 20 = a * h := by dsimp only [R]; ring
    simpa only [he] using hhop k hk
  have hcenter (k : ℕ) (hk : k ≤ m) :
      riemannianEDistOf g q (x k) ≤ ENNReal.ofReal ((k : ℝ) * a * h) := by
    induction k with
    | zero =>
      simp only [hx0, riemannianEDistOf_self, Nat.cast_zero, zero_mul,
        ENNReal.ofReal_zero, le_refl]
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      calc
        _ ≤ riemannianEDistOf g q (x k) + riemannianEDistOf g (x k) (x (k + 1)) :=
          riemannianEDistOf_triangle g q (x k) (x (k + 1))
        _ ≤ ENNReal.ofReal ((k : ℝ) * a * h) + ENNReal.ofReal (a * h) :=
          add_le_add (ih hkm.le) (hhop' k hkm).le
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * a * h) := by
          rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (k : ℝ) * a * h)
            (by positivity : 0 ≤ a * h)]
          congr 1
          push_cast
          ring
  let B := RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
    (a * h) ^ (1 / 2 : ℝ) * (P ^ 2 * Q * Henergy) ^ (1 / 4 : ℝ)
  have hstep (k : ℕ) (hk : k < m) : |u (x (k + 1)) - u (x k)| ≤ B := by
    have hkm : (k : ℝ) * a * h < (1 / 10 + a) * h := by
      have hk' : (k : ℝ) < m := by exact_mod_cast hk
      simpa only [mul_assoc] using
        (mul_lt_mul_of_pos_right hk' (mul_pos ha hh)).trans_le
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hma hh.le)
    have hx : riemannianEDistOf g q (x k) < ENNReal.ofReal ((1 / 10 + a) * h) :=
      (hcenter k hk.le).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hkm)
    obtain ⟨Φ, hzero, hsource, hcover, hlower, hupper, henergy⟩ := hchart (x k) hx
    obtain ⟨v, hv, hvx⟩ := hcover (x (k + 1)) (hhop' k hk)
    have he := oscillation_le_of_partial_chart_metric_bounds g Φ hu 0
      (mul_pos ha hh) hsource hP hQ hlower hupper hHenergy henergy
      (Metric.mem_ball_self (mul_pos ha hh)) hv
    rw [hzero, hvx, abs_sub_comm] at he
    exact he
  have hsum (k : ℕ) (hk : k ≤ m) : |u (x k) - u q| ≤ (k : ℝ) * B := by
    induction k with
    | zero => simp only [hx0, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      calc
        _ ≤ |u (x (k + 1)) - u (x k)| + |u (x k) - u q| := abs_sub_le _ _ _
        _ ≤ B + (k : ℝ) * B := add_le_add (hstep k hkm) (ih hkm.le)
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have he := hsum m le_rfl
  rw [hxm] at he
  simpa only [m, B, mul_assoc] using he

end RicciFlow.Analysis.Manifold
