/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local Lipschitz continuity of the true lower gap through a double eigenvalue -/
noncomputable section
open Matrix Set Filter
open scoped ContDiff Topology NNReal Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- For a symmetric matrix the true gap is the Frobenius norm of its trace-free
lower block times √2. The statement allows a vanishing lower block. -/
theorem regularizedLowerBlockGap_zero_eq_frobenius {A : Mat} (hA : Aᵀ = A) :
    regularizedLowerBlockGap 0 A = Real.sqrt 2 * ‖traceFreeLowerBlock A‖ := by
  let C := traceFreeLowerBlock A
  have hC : Cᵀ = C := traceFreeLowerBlock_transpose hA
  have he (i j : Fin 3) : C j i = C i j := congrFun (congrFun hC i) j
  have htr : Matrix.trace (C*C) = ∑ i, ∑ j, (C i j)^2 := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he i j,pow_two]
  change Real.sqrt (2 * Matrix.trace (C*C) + (0:ℝ)^2) = Real.sqrt 2 * ‖C‖
  rw [htr,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow]

/-- One neighborhood and one Lipschitz constant control the unregularized gap
on its symmetric locus whenever the top spectral projector is smooth. -/
theorem lower_gap_lipschitz_on_simple_top {A : Mat}
    (hA : ContDiffAt ℝ ω topLineProjection A) :
    ∃ (K : ℝ≥0) (U : Set Mat), U ∈ 𝓝 A ∧
      LipschitzOnWith K (regularizedLowerBlockGap 0) (U ∩ {B | Bᵀ = B}) := by
  obtain ⟨K,U,hU,hLip⟩ := ((traceFreeLowerBlock_contDiffAt hA).of_le
    (show (1 : ℕ∞ω) ≤ ω by simp)).exists_lipschitzOnWith
  let r : ℝ≥0 := ⟨Real.sqrt 2,Real.sqrt_nonneg _⟩
  refine ⟨r*K,U,hU,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro B hB D hD
  rw [regularizedLowerBlockGap_zero_eq_frobenius hB.2,
    regularizedLowerBlockGap_zero_eq_frobenius hD.2,Real.dist_eq,← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hd := (abs_norm_sub_norm_le (traceFreeLowerBlock B) (traceFreeLowerBlock D)).trans
    (by simpa only [dist_eq_norm] using hLip.dist_le_mul B hB.1 D hD.1)
  change Real.sqrt 2 * _ ≤ (Real.sqrt 2*(K:ℝ))*dist B D
  simpa only [mul_assoc,dist_eq_norm] using mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)

end RicciFlow.VolumeDichotomy
