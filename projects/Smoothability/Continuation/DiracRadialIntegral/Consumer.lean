import Continuation.DiracRadialIntegral.All

/-! A variable-radius parameter domain and a nonzero scalar source consumer. -/

noncomputable section

open MeasureTheory Set

example
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ∞) (k : ℕ) (r : P → ℝ) (hr : Continuous r) (hrpos : ∀ p, 0 < r p)
    (f : P → E → F)
    (hf : ContDiffOn ℝ n (Function.uncurry f) {q : P × E | ‖q.2‖ < r q.1}) :
    let D : Set (P × E) := {q | ‖q.2‖ < r q.1}
    IsOpen D ∧
      (∀ p, (p, (0 : E)) ∈ D) ∧
      (∀ q ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, (q.1, s • q.2) ∈ D) ∧
      ContDiffOn ℝ n (fun q : P × E => radialIntegral k (f q.1) q.2) D ∧
      (∀ p, radialIntegral k (f p) 0 = ((k + 1 : ℕ) : ℝ)⁻¹ • f p 0) ∧
      ∀ p v t, ‖t • v‖ < r p →
        t • deriv (fun s : ℝ => radialIntegral k (f p) (s • v)) t +
          (k + 1 : ℝ) • radialIntegral k (f p) (t • v) = f p (t • v) := by
  dsimp only
  let D : Set (P × E) := {q | ‖q.2‖ < r q.1}
  have hD : IsOpen D := isOpen_lt continuous_snd.norm (hr.comp continuous_fst)
  have hU (p : P) : IsOpen {v : E | ‖v‖ < r p} :=
    isOpen_lt continuous_norm continuous_const
  have hstar (p : P) : StarConvex ℝ (0 : E) {v : E | ‖v‖ < r p} := by
    apply starConvex_zero_iff.mpr
    intro v hv a ha₀ ha₁
    change ‖v‖ < r p at hv
    change ‖a • v‖ < r p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀]
    calc
      a * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ha₁ (norm_nonneg v)
      _ < r p := by simpa only [one_mul] using hv
  have hradial : ∀ q ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, (q.1, s • q.2) ∈ D := by
    intro q hq s hs
    exact (hstar q.1).smul_mem hq hs.1 hs.2
  have hslice (p : P) : ContinuousOn (f p) {v : E | ‖v‖ < r p} := by
    have hpair : Continuous (fun v : E => (p, v)) := by fun_prop
    exact hf.continuousOn.comp hpair.continuousOn (fun _ hv => hv)
  refine ⟨hD, ?_, hradial, contDiffOn_radialIntegral_joint n k hD hradial hf, ?_, ?_⟩
  · intro p
    change ‖(0 : E)‖ < r p
    simpa only [norm_zero] using hrpos p
  · intro p
    exact radialIntegral_zero k (f p)
  · intro p v t ht
    exact smul_deriv_radialIntegral_smul_add k (hU p) (hstar p) (hslice p) v t ht

example (k : ℕ) (p : ℝ) :
    0 < radialIntegral k (fun v : ℝ => 1 + p ^ 2 + v ^ 2) 0 := by
  rw [radialIntegral_zero]
  change 0 < ((k + 1 : ℕ) : ℝ)⁻¹ * (1 + p ^ 2 + (0 : ℝ) ^ 2)
  positivity
