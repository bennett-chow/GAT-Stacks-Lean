/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedImprovedKato

/-! Positive powers of actual regularized harmonic-gradient lengths. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
/-- The exact power coefficient follows from the scalar chain rule and the
actual Laplacian and gradient-energy bounds. -/
theorem laplacian_rpow_ge_of_improved_energy_bounds
    (g : SmoothRiemannianMetric I M) {q : M → ℝ}
    {V : Set M} (hV : IsOpen V) (hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q V)
    {x : M} (hx : x ∈ V) (hqx : 0 < q x)
    {n H κ β : ℝ} (hn : 0 < n) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hΔ : H / (n * q x) - κ * q x ≤ laplacian (LeviCivita g) g q x)
    (hgrad : n * normGradSqFun g q x ≤ (n - 1) * H) :
    (β * (1 - (1 - β) * (n - 1)) / n) * H * q x ^ (β - 2) -
      β * κ * q x ^ β ≤ laplacian (LeviCivita g) g (fun y => q y ^ β) x := by
  have hpow1 : q x ^ (β - 1) = q x ^ (β - 2) * q x := by
    rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add hqx, Real.rpow_one]
  have hpow2 : q x ^ β = q x ^ (β - 2) * q x ^ (2 : ℕ) := by
    nth_rw 1 [show β = (β - 2) + 2 by ring]
    rw [Real.rpow_add hqx, Real.rpow_two]
  have hK : normGradSqFun g q x ≤ (n - 1) * H / n :=
    (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hgrad)
  have hC : β * (β - 1) * q x ^ (β - 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr hβ1))
      (Real.rpow_nonneg hqx.le _)
  have hfirst := mul_le_mul_of_nonneg_left hΔ
    (mul_nonneg hβ0 (Real.rpow_nonneg hqx.le (β - 1)))
  have hsecond := mul_le_mul_of_nonpos_left hK hC
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) q y := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (hq.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hlap := laplacian_rpow_at (LeviCivita g) g β hnear hqx
    ((gradientFun_contMDiffAt g (hq.contMDiffAt (hV.mem_nhds hx))).mdifferentiableAt (by simp))
  change laplacian (LeviCivita g) g (fun y => q y ^ β) x =
    (β * q x ^ (β - 1)) * laplacian (LeviCivita g) g q x +
      (β * (β - 1) * q x ^ (β - 2)) * normGradSqFun g q x at hlap
  calc
    _ = (β * q x ^ (β - 1)) * (H / (n * q x) - κ * q x) +
        (β * (β - 1) * q x ^ (β - 2)) * ((n - 1) * H / n) := by
      rw [hpow1, hpow2]
      field_simp
      ring
    _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := hlap.symm


/-- Positive regularization gives the exact improved power inequality everywhere,
including critical points. Its coefficient includes the power beta. -/
theorem laplacian_regularized_gradient_power_ge_hessian_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ ε β : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U) :
    (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * normSq0S g x 2 (hessTensorAt g u x) *
          Real.sqrt (ε + normGradSqFun g u x) ^ (β - 2) -
      β * κ * Real.sqrt (ε + normGradSqFun g u x) ^ β ≤
        laplacian (LeviCivita g) g
          (fun y => Real.sqrt (ε + normGradSqFun g u y) ^ β) x := by
  have hq := contMDiff_sqrt_pos_add (normGradSqFun g u)
    (normGradSqFun_contMDiff g hu) (normGradSqFun_nonneg g u) hε
  apply laplacian_rpow_ge_of_improved_energy_bounds g isOpen_univ hq.contMDiffOn
    (mem_univ x) (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u x)))
    ?_ hβ0 hβ1
    (laplacian_regularized_gradient_norm_ge_hessian_of_harmonic g hu hU hharm hκ hε hRic hx)
    (finrank_mul_normGradSq_regularized_gradient_norm_le_of_laplacian_eq_zero
      g hu (hharm x hx) hε)
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))

/-- On the actual positive-gradient locus, the classical power Laplacian has
the exact weighted Hessian lower bound with the corrected coefficient. -/
theorem laplacian_gradient_power_ge_hessian_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hRic : ricciBoundedBelowOn g U (-κ)) {x : M} (hx : x ∈ U)
    (hpos : 0 < normGradSqFun g u x) :
    (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * normSq0S g x 2 (hessTensorAt g u x) *
          Real.sqrt (normGradSqFun g u x) ^ (β - 2) -
      β * κ * Real.sqrt (normGradSqFun g u x) ^ β ≤
        laplacian (LeviCivita g) g (fun y => Real.sqrt (normGradSqFun g u y) ^ β) x := by
  have he := normGradSqFun_contMDiff g hu
  have hV : IsOpen {y | 0 < normGradSqFun g u y} := isOpen_lt continuous_const he.continuous
  apply laplacian_rpow_ge_of_improved_energy_bounds g hV
    (contMDiffOn_sqrt_pos_locus he) hpos (Real.sqrt_pos.mpr hpos) ?_ hβ0 hβ1
    (laplacian_gradient_norm_ge_of_harmonic g hu hU hharm hRic hx hpos)
    (finrank_mul_normGradSq_gradient_norm_le_of_laplacian_eq_zero g hu (hharm x hx) hpos)
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))

end DifferentialGeometry
