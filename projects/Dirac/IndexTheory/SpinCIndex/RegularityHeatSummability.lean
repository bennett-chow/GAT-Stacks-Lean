import IndexTheory.SpinCIndex.RegularityKernelAction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Heat summability from a finite-fiber regularity lift

A bounded evaluation map out of a regularity space gives a finite-rank Bessel
bound. Integrating that bound using the original section L² norm proves square
summability of the inverse resolvent weights. Exponential heat weights are then
summable, with no independent eigenvalue-counting assumption.

The last theorem is an abstract adapter. Its geometric inputs must be constructed
for the same original operator and sections. In dimension four the planned
application uses `p = 2`, an actual H⁴ lift of `(1 + P)⁻²`, and bounded H⁴ point
evaluation. This file does not construct that geometric lift.
-/

noncomputable section
open ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace

namespace IndexTheory.SpinCIndex
variable {ι 𝕜 H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The image of an orthonormal family under a map into a finite-dimensional
fiber has square sum bounded by the fiber rank times the squared operator norm.
Only a finite subsum is used, so no separability or summability is presupposed. -/
theorem finite_sum_norm_sq_apply_le_rank (v : ι → H) (hv : Orthonormal 𝕜 v)
    (T : H →L[𝕜] F) (s : Finset ι) :
    ∑ j ∈ s, ‖T (v j)‖ ^ 2 ≤ (Module.finrank 𝕜 F : ℝ) * ‖T‖ ^ 2 := by
  classical
  let : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  let c := stdOrthonormalBasis 𝕜 F
  calc
    _ = ∑ j ∈ s, ∑ k, ‖inner 𝕜 (T (v j)) (c k)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact (c.sum_sq_norm_inner_left (T (v j))).symm
    _ = ∑ k, ∑ j ∈ s, ‖inner 𝕜 (v j) (T.adjoint (c k))‖ ^ 2 := by
      simp_rw [← T.adjoint_inner_right]
      rw [Finset.sum_comm]
    _ ≤ ∑ k, ‖T.adjoint (c k)‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hv.sum_inner_products_le (T.adjoint (c k)))
    _ ≤ ∑ k : Fin (Module.finrank 𝕜 F), ‖T‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (T.adjoint.le_opNorm (c k)).trans_eq (by simp [c, adjoint.norm_map])
    _ = _ := by simp

section Fibers
variable {X : Type*} [MeasurableSpace X] {B : X → Type*}
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace 𝕜 (B x)]
  [∀ x, FiniteDimensional 𝕜 (B x)]

/-- Integrating the finite-fiber Bessel bound proves summability of squared
weights. The sections are normalized in the original measure, and each weighted
section is the pointwise evaluation of the same Hilbert-space mode. -/
theorem summable_sq_weights_of_finiteFiber_evaluation
    (μ : Measure X) [IsFiniteMeasure μ] (v : ι → H) (hv : Orthonormal 𝕜 v)
    (ψ : ι → ∀ x, B x)
    (hψi : ∀ j, Integrable (fun x => ‖ψ j x‖ ^ 2) μ)
    (hψn : ∀ j, ∫ x, ‖ψ j x‖ ^ 2 ∂μ = 1)
    (T : ∀ x, H →L[𝕜] B x) (w : ι → ℝ)
    (hmode : ∀ j x, T x (v j) = (w j : 𝕜) • ψ j x)
    (d : ℕ) (hd : ∀ x, Module.finrank 𝕜 (B x) ≤ d)
    (A : ℝ) (hT : ∀ x, ‖T x‖ ≤ A) :
    Summable (fun j => w j ^ 2) ∧
      (∑' j, w j ^ 2) ≤ (d : ℝ) * A ^ 2 * μ.real Set.univ := by
  have hnorm (j : ι) (x : X) : ‖T x (v j)‖ ^ 2 = w j ^ 2 * ‖ψ j x‖ ^ 2 := by
    rw [hmode, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hInt (j : ι) : Integrable (fun x => ‖T x (v j)‖ ^ 2) μ := by
    simpa only [hnorm] using (hψi j).const_mul (w j ^ 2)
  have hIntegral (j : ι) : (∫ x, ‖T x (v j)‖ ^ 2 ∂μ) = w j ^ 2 := by
    simp_rw [hnorm]
    rw [integral_const_mul, hψn, mul_one]
  have hbound (s : Finset ι) : ∑ j ∈ s, w j ^ 2 ≤ (d : ℝ) * A ^ 2 * μ.real Set.univ := by
    calc
      _ = ∫ x, ∑ j ∈ s, ‖T x (v j)‖ ^ 2 ∂μ := by
        rw [integral_finsetSum s (fun j _ => hInt j)]
        simp only [hIntegral]
      _ ≤ ∫ _ : X, (d : ℝ) * A ^ 2 ∂μ := by
        apply integral_mono (integrable_finsetSum s (fun j _ => hInt j)) (integrable_const _)
        intro x
        apply (finite_sum_norm_sq_apply_le_rank v hv (T x) s).trans
        have hd' : (Module.finrank 𝕜 (B x) : ℝ) ≤ d := by exact_mod_cast hd x
        exact mul_le_mul hd' (pow_le_pow_left₀ (norm_nonneg _) (hT x) 2)
          (sq_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hbound⟩

end Fibers

end IndexTheory.SpinCIndex

namespace Real
variable {ι : Type*}

/-- Square summability of any inverse polynomial weight controls every positive
time exponential heat sum for nonnegative rates. -/
theorem summable_heat_of_inverse_power_square
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (p : ℕ)
    (hs : Summable (fun j => (((rate j + 1) ^ p)⁻¹) ^ 2))
    {t : ℝ} (ht : 0 < t) : Summable (fun j => exp (-t * rate j)) := by
  let C := exp t * ((Nat.factorial (p * 2) : ℝ) / (t / 2) ^ (p * 2))
  apply Summable.of_nonneg_of_le (fun j => (exp_pos _).le) _ (hs.mul_left C)
  intro j
  have hn : (rate j + 1) ^ p ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith [hrate j]))
  have hh := mul_le_mul_of_nonneg_right (one_add_pow_mul_heat_le (hrate j) ht (p * 2))
    (sq_nonneg (((rate j + 1) ^ p)⁻¹))
  have he : ((rate j + 1) ^ (p * 2) * exp (-t * rate j)) *
      (((rate j + 1) ^ p)⁻¹) ^ 2 = exp (-t * rate j) := by
    rw [pow_mul, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
  exact he ▸ hh

end Real

namespace IndexTheory.SpinCIndex
variable {ι X S H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℂ (B x)]
  [∀ x, FiniteDimensional ℂ (B x)]

/-- A faithful lift of a power of the original resolvent, with uniformly bounded
finite-dimensional point evaluations, implies inverse-weight and heat
summability. The isometric embedding and its integral norm identity tie the
estimate to the original section L² space. No heat trace hypothesis is assumed. -/
theorem summable_heat_of_resolventPowerLift
    (μ : Measure X) [IsFiniteMeasure μ] (ev : S → ∀ x, B x)
    (hi : ∀ s, Integrable (fun x => ‖ev s x‖ ^ 2) μ)
    (hn : ∀ s, ∫ x, ‖ev s x‖ ^ 2 ∂μ = ‖s‖ ^ 2)
    (embed : S →ₗᵢ[ℂ] H) (b : HilbertBasis ι ℂ H) (ψ : ι → S)
    (hψb : ∀ j, embed (ψ j) = b j)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p)
    (lift : S →ₗ[ℂ] G) (hlift : ∀ s, J (lift s) = embed s)
    (eval : ∀ x, G →L[ℂ] B x) (heval : ∀ s x, eval x (lift s) = ev s x)
    (d : ℕ) (hd : ∀ x, Module.finrank ℂ (B x) ≤ d)
    (A : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ A) :
    Summable (fun j => (((rate j + 1) ^ p)⁻¹) ^ 2) ∧
      (∑' j, (((rate j + 1) ^ p)⁻¹) ^ 2) ≤
        (d : ℝ) * (A * ‖Q‖) ^ 2 * μ.real Set.univ ∧
      ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j)) := by
  let w (j : ι) : ℝ := ((rate j + 1) ^ p)⁻¹
  let T (x : X) : H →L[ℂ] B x := (eval x).comp Q
  have hmode (j : ι) (x : X) : T x (b j) = (w j : ℂ) • ev (ψ j) x := by
    have hnz : (((rate j + 1) ^ p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (by linarith [hrate j])))
    have hfac : (w j : ℂ) * (((rate j + 1) ^ p : ℝ) : ℂ) = 1 := by
      dsimp only [w]
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hnz]
    have hvec : Q (b j) = (w j : ℂ) • lift (ψ j) := by
      calc
        _ = (w j : ℂ) • ((((rate j + 1) ^ p : ℝ) : ℂ) • Q (b j)) := by
          rw [smul_smul, hfac, one_smul]
        _ = _ := by
          rw [resolventPowerLift_eigenvector b rate hrate R hR J hJ Q p hQ j
            (lift (ψ j)) ((hlift (ψ j)).trans (hψb j))]
    change eval x (Q (b j)) = _
    rw [hvec, map_smul, heval]
  have hψn (j : ι) : ∫ x, ‖ev (ψ j) x‖ ^ 2 ∂μ = 1 := by
    rw [hn, ← embed.norm_map, hψb, b.orthonormal.norm_eq_one, one_pow]
  have hT (x : X) : ‖T x‖ ≤ A * ‖Q‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hEval x) (norm_nonneg _))
  have hs := summable_sq_weights_of_finiteFiber_evaluation μ b b.orthonormal
    (fun j => ev (ψ j)) (fun j => hi (ψ j)) hψn T w hmode d hd (A * ‖Q‖) hT
  exact ⟨hs.1, hs.2, fun t ht => Real.summable_heat_of_inverse_power_square rate hrate p hs.1 ht⟩

end IndexTheory.SpinCIndex
