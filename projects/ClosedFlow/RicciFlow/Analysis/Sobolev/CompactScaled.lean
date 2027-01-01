/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StationaryKernel
import RicciFlow.Analysis.Sobolev.Nash.Closed.Strong

/-!
# Uniform scaled Sobolev estimates on a compact manifold

The physical-dimensional bound for the actual spectral heat kernel supplies
the diagonal hypothesis of the strong Sobolev theorem. An analytic dimension
at least the physical dimension, and strictly larger than two, gives one
coefficient before the scale and test function. In particular this includes
physical dimension one, with analytic dimension three.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact metric has a single scaled Sobolev coefficient for every
positive scale up to a prescribed horizon. The analytic dimension can be
any integer at least the physical dimension and greater than two. Tests
are allowed to be signed and merely locally Lipschitz in charts. -/
theorem exists_uniform_scaled_sobolev
    (g : SmoothRiemannianMetric I M) (m : ℕ) (hm : 2 < m)
    (hdm : Module.finrank ℝ E ≤ m) (R : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : M → ℝ,
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (f ∘ (extChartAt I α).symm)) →
      (∫ x, |f x| ^ (2 * (m : ℝ) / ((m : ℝ) - 2))
          ∂riemannianVolumeMeasure I M g) ^ (((m : ℝ) - 2) / (m : ℝ)) ≤
        S * r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) *
          ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
            (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let p : ℝ := (m : ℝ) / 2
  let d : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have hmR : (2 : ℝ) < m := by exact_mod_cast hm
  have hp : 1 < p := by dsimp only [p]; linarith only [hmR]
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have he : 0 ≤ p - d := by
    have hd : (Module.finrank ℝ E : ℝ) ≤ m := by exact_mod_cast hdm
    dsimp only [p, d]
    linarith only [hd]
  obtain ⟨C, hC, hkernel⟩ := heatKernel_exists_uniform_power_bound g (R ^ 2)
  let S : ℝ := 16 * 2 ^ ((2 * p / (p - 1)) * (1 + p⁻¹)) *
    (2 ^ (p + 1) * C) ^ p⁻¹
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨S, hS, ?_⟩
  intro r hr hrR f hf
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hrR2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hdiag (t : ℝ) (ht : 0 < t) (htr : t ≤ r ^ 2)
      (x : M) : heatKernel g t x x ≤ (C * (r ^ 2) ^ (p - d)) * t ^ (-p) := by
    have hpow := Real.rpow_le_rpow ht.le htr he
    have hid : t ^ (-d) = t ^ (p - d) * t ^ (-p) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    calc
      heatKernel g t x x ≤ C * t ^ (-d) := hkernel t ht (htr.trans hrR2) x x
      _ = C * (t ^ (p - d) * t ^ (-p)) := by rw [hid]
      _ ≤ C * ((r ^ 2) ^ (p - d) * t ^ (-p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos ht _).le) hC.le
      _ = (C * (r ^ 2) ^ (p - d)) * t ^ (-p) := by ring
  have hstrong := closed_sobolev_of_local_diagonal_bound g hf
    (C := C * (r ^ 2) ^ (p - d)) (p := p) (T := r ^ 2)
    (by positivity) hp hr2 (fun t ht htr x _ => hdiag t ht htr x)
  have hexponent : 2 * (p - d) * p⁻¹ =
      2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ) := by
    dsimp only [p, d]
    have hm0 : (m : ℝ) ≠ 0 := by linarith only [hmR]
    field_simp
  have hpower :
      ((r ^ 2) ^ (p - d)) ^ p⁻¹ =
        r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le]
    norm_num only [Nat.cast_ofNat]
    rw [hexponent]
  have hcoef :
      16 * 2 ^ ((2 * p / (p - 1)) * (1 + p⁻¹)) *
        (2 ^ (p + 1) * (C * (r ^ 2) ^ (p - d))) ^ p⁻¹ =
      S * r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) := by
    rw [← mul_assoc (2 ^ (p + 1)), Real.mul_rpow (by positivity) (by positivity),
      hpower]
    simp only [S, mul_assoc]
  have hmass : (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / (3 * r ^ 2) ≤
      (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g := by
    have hnonneg : 0 ≤ ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g :=
      integral_nonneg (fun x => sq_nonneg (f x))
    have hh := div_le_div_of_nonneg_left hnonneg hr2
      (show r ^ 2 ≤ 3 * r ^ 2 by nlinarith only [hr2])
    simpa only [div_eq_mul_inv, mul_comm] using hh
  rw [hcoef] at hstrong
  have hq : 2 * p / (p - 1) = 2 * (m : ℝ) / ((m : ℝ) - 2) := by
    dsimp only [p]
    field_simp
  have hq' : 1 - p⁻¹ = ((m : ℝ) - 2) / (m : ℝ) := by
    dsimp only [p]
    have hm0 : (m : ℝ) ≠ 0 := by linarith only [hmR]
    field_simp
  rw [hq, hq'] at hstrong
  exact hstrong.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmass)
    (mul_nonneg hS.le (Real.rpow_pos_of_pos hr _).le))

end RicciFlow.Analysis.Sobolev
