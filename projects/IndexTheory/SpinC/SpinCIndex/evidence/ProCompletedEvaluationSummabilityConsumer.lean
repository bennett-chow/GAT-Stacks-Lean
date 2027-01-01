import IndexTheory.SpinCIndex.RegularityHeatSummability

/-! Heat summability from point evaluations on a completed regularity space.
The integral norm identity is required on that completion itself, so no smooth
representative of a spectral mode is assumed. The geometric norm identity is
a separate producer, obtainable from its dense smooth image. -/

noncomputable section
open ContinuousLinearMap MeasureTheory
open scoped BigOperators

namespace IndexTheory.SpinCIndex.ProCompletedEvaluationSummabilityConsumer

variable {ι X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, InnerProductSpace ℂ (B x)] [∀ x, FiniteDimensional ℂ (B x)]

omit [CompleteSpace H] in
/-- The original resolvent power has the expected weighted mode in the
original Hilbert space. No injectivity of a regularity realization is needed. -/
theorem inclusion_resolventPower_mode
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (j : ι) :
    J (Q (b j)) = ((((rate j + 1) ^ p)⁻¹ : ℝ) : ℂ) • b j := by
  have hpow (n : ℕ) : (R ^ n) (b j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) ^ n • b j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change R ((R ^ n) (b j)) = _
      rw [ih, map_smul, hR, smul_smul, pow_succ]
  have h := congrArg (fun T : H →L[ℂ] H => T (b j)) hQ
  change J (Q (b j)) = (R ^ p) (b j) at h
  rw [h, hpow, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]

/-- A bounded resolvent-power lift and the completed integral norm identity
give heat summability without a smooth-eigenvector hypothesis. -/
theorem summable_heat_of_completed_evaluation
    (μ : Measure X) [IsFiniteMeasure μ]
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (ev : ∀ x, G →L[ℂ] B x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2)
    (d : ℕ) (hd : ∀ x, Module.finrank ℂ (B x) ≤ d)
    (A : ℝ) (hEval : ∀ x, ‖ev x‖ ≤ A) :
    Summable (fun j => (((rate j + 1) ^ p)⁻¹) ^ 2) ∧
      (∑' j, (((rate j + 1) ^ p)⁻¹) ^ 2) ≤
        (d : ℝ) * (A * ‖Q‖) ^ 2 * μ.real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  let w (j : ι) : ℝ := ((rate j + 1) ^ p)⁻¹
  let v (j : ι) : G := (((rate j + 1) ^ p : ℝ) : ℂ) • Q (b j)
  let ψ (j : ι) (x : X) := ev x (v j)
  have hfac (j : ι) : (w j : ℂ) * (((rate j + 1) ^ p : ℝ) : ℂ) = 1 := by
    dsimp only [w]
    rw [Complex.ofReal_inv, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (by linarith [hrate j])))
  have hJv (j : ι) : J (v j) = b j := by
    dsimp only [v]
    rw [map_smul, inclusion_resolventPower_mode b rate R hR J Q p hQ j, smul_smul]
    rw [mul_comm, hfac j, one_smul]
  have hψn (j : ι) : (∫ x, ‖ψ j x‖ ^ 2 ∂μ) = 1 := by
    rw [hn, hJv, b.orthonormal.norm_eq_one, one_pow]
  let T (x : X) : H →L[ℂ] B x := (ev x).comp Q
  have hmode (j : ι) (x : X) : T x (b j) = (w j : ℂ) • ψ j x := by
    change ev x (Q (b j)) = (w j : ℂ) • ev x (v j)
    dsimp only [v]
    rw [map_smul, smul_smul, hfac j, one_smul]
  have hT (x : X) : ‖T x‖ ≤ A * ‖Q‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hEval x) (norm_nonneg _))
  have hs := summable_sq_weights_of_finiteFiber_evaluation μ b b.orthonormal
    ψ (fun j => hi (v j)) hψn T w hmode d hd (A * ‖Q‖) hT
  exact ⟨hs.1, hs.2, fun t ht =>
    Real.summable_heat_of_inverse_power_square rate hrate p hs.1 ht⟩

#check @inclusion_resolventPower_mode
#print axioms inclusion_resolventPower_mode
#check @summable_heat_of_completed_evaluation
#print axioms summable_heat_of_completed_evaluation

end IndexTheory.SpinCIndex.ProCompletedEvaluationSummabilityConsumer
