import IndexTheory.SpinCIndex.HeatRegularityLift
import IndexTheory.SpinCIndex.KernelAction

/-!
# The original kernel from a faithful resolvent regularity lift

A bounded lift of the SAME resolvent power into a space with continuous
evaluation suffices to identify the spectral kernel action. Full joint
smoothness of a kernel is not an input. The geometric regularity space,
faithful inclusion, bounded evaluation and original smooth representatives
are still explicit inputs, not constructed by this abstract module.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap

namespace IndexTheory.SpinCIndex

variable {ι H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Faithfulness identifies a regularity representative of an original
eigenvector with its resolvent lift, including the precise polynomial weight. -/
theorem resolventPowerLift_eigenvector
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (j : ι) (v : G) (hv : J v = b j) :
    (((rate j + 1) ^ p : ℝ) : ℂ) • Q (b j) = v := by
  have hpow (n : ℕ) : (R ^ n) (b j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) ^ n • b j := by
    induction n with
    | zero => simp
    | succ p ih =>
      rw [pow_succ']
      change R ((R ^ p) (b j)) = _
      rw [ih, map_smul, hR, smul_smul, pow_succ]
  have hn : ((rate j + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hrate j]))
  apply hJ
  rw [map_smul, hv]
  have hh := congrArg (fun T : H →L[ℂ] H => T (b j)) hQ
  change J (Q (b j)) = (R ^ p) (b j) at hh
  rw [hh, hpow, smul_smul, Complex.ofReal_pow, ← mul_pow, mul_inv_cancel₀ hn,
    one_pow, one_smul]

/-- The regularity-space heat lift is the original eigenvector series in G.
This convergence uses the bounded shifted multiplier, without heat trace
summability or arbitrary-order geometric derivative estimates. -/
theorem resolventHeatLift_hasSum
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (v : ι → G) (hv : ∀ j, J (v j) = b j)
    (t : ℝ) (ht : 0 < t) (u : H) :
    HasSum (fun j => (Real.exp (-t * rate j) : ℂ) • (b.repr u j • v j))
      (resolventHeatLift b rate hrate Q p t ht u) := by
  have hh := (b.hasSum_repr (b.shiftedHeat rate hrate p t ht u)).mapL Q
  change HasSum (fun j => Q (b.repr (b.shiftedHeat rate hrate p t ht u) j • b j))
    (resolventHeatLift b rate hrate Q p t ht u) at hh
  have halgebra (j : ι) (a : ℂ) :
      ((((rate j + 1) ^ p * Real.exp (-t * rate j) : ℝ) : ℂ) * a) • Q (b j) =
        (Real.exp (-t * rate j) : ℂ) • (a • v j) := by
    rw [← resolventPowerLift_eigenvector b rate hrate R hR J hJ Q p hQ j (v j) (hv j)]
    simp only [Complex.ofReal_mul, smul_smul]
    congr 1
    ring
  convert hh using 1
  funext j
  exact (calc
    Q (b.repr (b.shiftedHeat rate hrate p t ht u) j • b j) =
        ((((rate j + 1) ^ p * Real.exp (-t * rate j) : ℝ) : ℂ) * b.repr u j) • Q (b j) := by
      rw [b.shiftedHeat_repr, map_smul]
      rfl
    _ = _ := halgebra j (b.repr u j)).symm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Pointwise eigensection bounds follow from the SAME regularity lift.
The exponent is the resolvent power; no separate eigensection estimate is
assumed in this deduction. -/
theorem norm_evaluate_resolventPowerLift_eigenvector
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (ev : G →L[ℂ] B)
    (j : ι) (v : G) (hv : J v = b j) :
    ‖ev v‖ ≤ (‖ev‖ * ‖Q‖) * (rate j + 1) ^ p := by
  rw [← resolventPowerLift_eigenvector b rate hrate R hR J hJ Q p hQ j v hv,
    map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by linarith [hrate j]) p)]
  have hbound : ‖ev (Q (b j))‖ ≤ ‖ev‖ * ‖Q‖ := by
    calc
      _ ≤ ‖ev‖ * ‖Q (b j)‖ := ev.le_opNorm _
      _ ≤ ‖ev‖ * (‖Q‖ * ‖b j‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [b.orthonormal.norm_eq_one, mul_one]
  exact (mul_le_mul_of_nonneg_left hbound (pow_nonneg (by linarith [hrate j]) p)).trans_eq
    (by ring)

/-- The same convergent regularity-space series can be evaluated by its actual
bounded evaluation map, with the original complex Fourier coefficients. -/
theorem evaluate_resolventHeatLift_hasSum
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (v : ι → G) (hv : ∀ j, J (v j) = b j)
    (ev : G →L[ℂ] B) (t : ℝ) (ht : 0 < t) (u : H) :
    HasSum (fun j => Real.exp (-t * rate j) • (b.repr u j • ev (v j)))
      (ev (resolventHeatLift b rate hrate Q p t ht u)) := by
  have hh := (resolventHeatLift_hasSum b rate hrate R hR J hJ Q p hQ v hv t ht u).mapL ev
  convert hh using 1
  funext j
  rw [map_smul, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

section Kernel

variable {X S : Type*} [MeasurableSpace X]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {F : X → Type*} [∀ x, NormedAddCommGroup (F x)] [∀ x, InnerProductSpace ℂ (F x)]
  [∀ x, CompleteSpace (F x)]

/-- The SAME lifted heat acts by the actual two-fiber spectral kernel on an
original section. Its pointwise eigenvector bounds are derived from bounded
evaluation of the resolvent power. Arbitrary-order kernel smoothness is not
needed, and point evaluation is never presumed bounded on the original L². -/
theorem evaluate_resolventHeatLift_eq_kernel_integral
    (μ : Measure X) (ev : S → ∀ x, F x) (embed : S →ₗᵢ[ℂ] H)
    (hi : ∀ s u, Integrable (fun x => inner ℂ (ev s x) (ev u x)) μ)
    (hn : ∀ s u, ∫ x, inner ℂ (ev s x) (ev u x) ∂μ = inner ℂ s u)
    (b : HilbertBasis ι ℂ H) (ψ : ι → S) (hψb : ∀ j, embed (ψ j) = b j)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p)
    (lift : S →ₗ[ℂ] G) (hlift : ∀ s, J (lift s) = embed s)
    (eval : ∀ x, G →L[ℂ] F x) (heval : ∀ s x, eval x (lift s) = ev s x)
    (A : ℝ) (hA : 0 ≤ A) (hEval : ∀ x, ‖eval x‖ ≤ A)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (u : S) (hu : Integrable (fun x => ‖ev u x‖) μ) (x : X) :
    Integrable (fun y => spectralSectionKernel (fun j => ev (ψ j)) rate t x y (ev u y)) μ ∧
      eval x (resolventHeatLift b rate hrate Q p t ht (embed u)) =
        ∫ y, spectralSectionKernel (fun j => ev (ψ j)) rate t x y (ev u y) ∂μ := by
  have hv (j : ι) : J (lift (ψ j)) = b j := (hlift (ψ j)).trans (hψb j)
  have hb (j : ι) (y : X) : ‖ev (ψ j) y‖ ≤ (A * ‖Q‖) * (rate j + 1) ^ p := by
    rw [← heval]
    exact (norm_evaluate_resolventPowerLift_eigenvector b rate hrate R hR J hJ Q p hQ
      (eval y) j (lift (ψ j)) (hv j)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hEval y) (norm_nonneg _))
        (pow_nonneg (by linarith [hrate j]) p))
  have hint := integrable_and_integral_spectralSectionKernel_apply μ (fun j => ev (ψ j))
    rate hrate (A * ‖Q‖) (mul_nonneg hA (norm_nonneg _)) p hb ht hs (ev u) hu
    (fun j => hi (ψ j) u) x
  have hsum := evaluate_resolventHeatLift_hasSum b rate hrate R hR J hJ Q p hQ
    (fun j => lift (ψ j)) hv (eval x) t ht (embed u)
  refine ⟨hint.1, ?_⟩
  rw [hint.2, ← hsum.tsum_eq]
  apply tsum_congr
  intro j
  rw [heval, hn, b.repr_apply_apply, ← hψb, embed.inner_map_map]

end Kernel

end IndexTheory.SpinCIndex
