/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.NormedAlgebra.ExponentialCentralizer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# A dimensional exponential radius for real inner product spaces

For each dimension bound `n` we choose a positive radius, at most `1/64`, which
works for the endomorphism algebras of every real inner product space of dimension
at most `n`. The radius depends only on `n`, not on the space, its inner product,
or its operators. Passing to a lower-dimensional quotient therefore keeps the
same radius. Isometric conjugation supplies the transport from fixed Euclidean
models. No explicit lower bound for the radius is asserted.
-/

noncomputable section

/-- Conjugation by a linear isometry preserves the operator norm. -/
theorem LinearIsometryEquiv.norm_conjContinuousAlgEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (A : E →L[ℝ] E) :
    ‖e.toContinuousLinearEquiv.conjContinuousAlgEquiv A‖ = ‖A‖ := by
  change ‖(e : E →L[ℝ] F).comp (A.comp (e.symm : F →L[ℝ] E))‖ = ‖A‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv A e.symm

namespace InnerProductSpace

private def euclideanOperatorExpRadius (m : ℕ) : ℝ :=
  Classical.choose (NormedSpace.exists_exp_injOn_ball
    (A := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))

private theorem euclideanOperatorExpRadius_spec (m : ℕ) :
    0 < euclideanOperatorExpRadius m ∧
      Set.InjOn (NormedSpace.exp :
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) → _)
        (Metric.ball 0 (euclideanOperatorExpRadius m)) :=
  Classical.choose_spec (NormedSpace.exists_exp_injOn_ball
    (A := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))

/-- A fixed positive exponential radius shared by all real inner product spaces
of dimension at most `n`. The numerical upper cutoff is useful for Lie estimates. -/
def operatorExpRadius : ℕ → ℝ
  | 0 => min (1 / 64) (euclideanOperatorExpRadius 0)
  | n + 1 => min (operatorExpRadius n) (euclideanOperatorExpRadius (n + 1))

theorem operatorExpRadius_pos (n : ℕ) : 0 < operatorExpRadius n := by
  induction n with
  | zero => exact lt_min (by norm_num) (euclideanOperatorExpRadius_spec 0).1
  | succ n ih => exact lt_min ih (euclideanOperatorExpRadius_spec (n + 1)).1

theorem operatorExpRadius_le (n : ℕ) : operatorExpRadius n ≤ 1 / 64 := by
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih => exact (min_le_left _ _).trans ih

private theorem operatorExpRadius_le_euclidean {m n : ℕ} (hm : m ≤ n) :
    operatorExpRadius n ≤ euclideanOperatorExpRadius m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact min_le_right _ _
  | succ n ih =>
    by_cases h : m = n + 1
    · subst m
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The fixed dimensional radius is an injectivity radius in the actual operator
norm on any real inner product space within the dimension bound. -/
theorem exp_injOn_ball_operatorExpRadius {n : ℕ} (hdim : Module.finrank ℝ E ≤ n) :
    Set.InjOn (NormedSpace.exp : (E →L[ℝ] E) → _)
      (Metric.ball 0 (operatorExpRadius n)) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let φ := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  intro A hA B hB hAB
  have hnorm (T : E →L[ℝ] E) : ‖φ T‖ = ‖T‖ :=
    e.norm_conjContinuousAlgEquiv T
  have hA' : φ A ∈ Metric.ball 0 (euclideanOperatorExpRadius (Module.finrank ℝ E)) := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    have hAn : ‖A‖ < operatorExpRadius n := by
      simpa only [Metric.mem_ball, dist_zero_right] using hA
    exact hAn.trans_le (operatorExpRadius_le_euclidean hdim)
  have hB' : φ B ∈ Metric.ball 0 (euclideanOperatorExpRadius (Module.finrank ℝ E)) := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    have hBn : ‖B‖ < operatorExpRadius n := by
      simpa only [Metric.mem_ball, dist_zero_right] using hB
    exact hBn.trans_le (operatorExpRadius_le_euclidean hdim)
  have he : NormedSpace.exp (φ A) = NormedSpace.exp (φ B) := by
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    simpa only [NormedSpace.map_exp φ φ.continuous] using congrArg φ hAB
  exact φ.injective ((euclideanOperatorExpRadius_spec (Module.finrank ℝ E)).2 hA' hB' he)

/-- Exponentiation reflects the identity at the same dimensional radius. -/
theorem exp_eq_one_iff_of_norm_lt_operatorExpRadius {n : ℕ}
    (hdim : Module.finrank ℝ E ≤ n) {A : E →L[ℝ] E}
    (hA : ‖A‖ < operatorExpRadius n) : NormedSpace.exp A = 1 ↔ A = 0 := by
  constructor
  · intro h
    apply exp_injOn_ball_operatorExpRadius hdim
      (by simpa only [Metric.mem_ball, dist_zero_right] using hA)
      (Metric.mem_ball_self (operatorExpRadius_pos n))
    simpa only [NormedSpace.exp_zero] using h
  · rintro rfl
    exact NormedSpace.exp_zero

/-- Two small operators commute exactly when their exponentials commute, uniformly
over every real inner product space within the dimension bound. -/
theorem exp_commute_iff_of_norm_lt_operatorExpRadius {n : ℕ}
    (hdim : Module.finrank ℝ E ≤ n) {A B : E →L[ℝ] E}
    (hA : ‖A‖ < operatorExpRadius n) (hB : ‖B‖ < operatorExpRadius n) :
    Commute (NormedSpace.exp A) (NormedSpace.exp B) ↔ Commute A B := by
  constructor
  · exact NormedSpace.commute_of_exp_commute_of_injOn Metric.isOpen_ball
      (exp_injOn_ball_operatorExpRadius hdim)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hA)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hB)
  · let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact Commute.exp

end InnerProductSpace
