/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashLocalRescaling

/-! # The density amplitude in the actual rescaled kernel equation -/
noncomputable section
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
namespace RicciFlow.VolumeDichotomy.Closing

/-- Multiplication by the physical density amplitude preserves the literal
nondivergence operator. Only the local spatial two-jet is used. -/
theorem parabolicNondivergenceOperator_const_mul
    {n : Type*} [Fintype n]
    (a : n → n → ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (b : n → ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (c : ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ n → ℝ) (d : ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ n))
    (hu : ContDiffAt ℝ 2 (u p.time) p.space) :
    parabolicNondivergenceOperator a b c (fun t x => d * u t x) p =
      d * parabolicNondivergenceOperator a b c u p := by
  have hjet (j : ℕ) (hj : j ≤ 2) :
      parabolicSpatialJet j (fun t x => d * u t x) p =
        d • parabolicSpatialJet j u p := by
    unfold parabolicSpatialJet
    simpa only [smul_eq_mul] using
      iteratedFDeriv_const_smul_apply' (a := d) (hu.of_le (by exact_mod_cast hj))
  have hg (i : n) : parabolicGradientComponent (fun t x => d * u t x) i p =
      d * parabolicGradientComponent u i p := by
    simp only [parabolicGradientComponent, hjet 1 (by norm_num), map_smul,
      smul_apply, smul_eq_mul]
  have hh (i j : n) : parabolicHessianComponent (fun t x => d * u t x) i j p =
      d * parabolicHessianComponent u i j p := by
    simp only [parabolicHessianComponent, hjet 2 (by norm_num), map_smul,
      smul_apply, smul_eq_mul]
  have ht : parabolicTimeDerivative (fun t x => d * u t x) p =
      d * parabolicTimeDerivative u p := by
    change deriv (fun t => d * u t p.space) p.time =
      d * deriv (fun t => u t p.space) p.time
    exact deriv_const_mul_field d
  simp only [parabolicNondivergenceOperator, parabolicVariableMatrixOperator,
    parabolicLowerOrderTerm, Pi.sub_apply, Pi.add_apply,
    parabolicVariableMatrixLap_apply, hh, ht, parabolicDriftTerm, hg, parabolicPotentialTerm,
    smul_eq_mul]
  simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm d]

end RicciFlow.VolumeDichotomy.Closing
