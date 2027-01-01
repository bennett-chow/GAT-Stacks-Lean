import IndexTheory.Geometry.TwoSidedSphereTrace
import IndexTheory.Geometry.TwoSidedEtaTerm
import IndexTheory.Algebra.TwoSidedRotation

/-!
# Q02: the even eta invariant of a round space form `S³/ρΓ`

For a finite group `Γ` acting freely on `S³` through `ρ : Γ →* SO(4)`, the even eta invariant of
the quotient (descended round metric, quotient orientation) is the cotangent defect
`-(1/|Γ|) Σ_{γ ≠ 1} cot(α_γ/2) cot(β_γ/2)` computed from the actual matrices
(`etaEven_eq_cotangentDefect_rho`).

Each `ρ(γ)` is `x ↦ a x b̄` for unit quaternions `a, b` (`exists_twoSided`); its traces on the
eigenspaces of `B` on `S³` are products of Chebyshev values (`trace_twoSided_A`, …), so the eta
series of the quotient is `(1/|Γ|) Σ_γ etaPair (Re a) (Re b)`, whose value at `0` is
`(Re a + Re b)/(Re a - Re b) = -rotationCotProduct (ρ γ)`.
-/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace TwoSidedEta

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic
open SpectralEta CotZeta SpaceFormEta TwoSidedBridge TwoSidedChar

/-! ### Two-sided data of the action -/

section Data

variable {Γ : Type*} [Group Γ] (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)

include hdet in
theorem exists_unitary_twoSided (γ : Γ) :
    ∃ uv : unitary ℍ × unitary ℍ, IsTwoSided (ρ γ) uv.1 uv.2 := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_twoSided (ρ γ) (hdet γ)
  exact ⟨(⟨a, mem_unitary_of_normSq_eq_one ha⟩, ⟨b, mem_unitary_of_normSq_eq_one hb⟩), h⟩

/-- A choice of unit quaternions `(a, b)` with `ρ(γ) x = a x b̄`. -/
def uvOf (γ : Γ) : unitary ℍ × unitary ℍ :=
  (exists_unitary_twoSided ρ hdet γ).choose

theorem isTwoSided_uvOf (γ : Γ) :
    IsTwoSided (ρ γ) (uvOf ρ hdet γ).1 (uvOf ρ hdet γ).2 :=
  (exists_unitary_twoSided ρ hdet γ).choose_spec

/-- `Re a` for `ρ(γ) x = a x b̄`. -/
def reA (γ : Γ) : ℝ := ((uvOf ρ hdet γ).1 : ℍ).re

/-- `Re b` for `ρ(γ) x = a x b̄`. -/
def reB (γ : Γ) : ℝ := ((uvOf ρ hdet γ).2 : ℍ).re

theorem abs_reA_le (γ : Γ) : |reA ρ hdet γ| ≤ 1 :=
  abs_re_le_one (normSq_eq_one_of_mem_unitary (uvOf ρ hdet γ).1.2)

theorem abs_reB_le (γ : Γ) : |reB ρ hdet γ| ≤ 1 :=
  abs_re_le_one (normSq_eq_one_of_mem_unitary (uvOf ρ hdet γ).2.2)

/-! ### Traces of the deck transformations -/

theorem trace_rho_A (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace ((n : ℝ) + 2))
        (eigenPull (ρ γ) (hdet γ) ((n : ℝ) + 2)) =
      chU (reA ρ hdet γ) (n + 2) * chU (reB ρ hdet γ) n :=
  trace_twoSided_A _ _ (isTwoSided_uvOf ρ hdet γ) (hdet γ) n

/-- The coefficient of the eigenvalue `-(n + 1)`. -/
def coefB (α β : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else chU α (n - 1) * chU β (n + 1)

theorem trace_rho_B (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-((n : ℝ) + 1)))
        (eigenPull (ρ γ) (hdet γ) (-((n : ℝ) + 1))) =
      coefB (reA ρ hdet γ) (reB ρ hdet γ) n := by
  rcases n with _ | k
  · rw [coefB, ite_eq_left rfl]
    have e : -(((0 : ℕ) : ℝ) + 1) = -1 := by norm_num
    rw [e]
    exact trace_twoSided_B0 _ _ (isTwoSided_uvOf ρ hdet γ) (hdet γ)
  · rw [coefB, ite_eq_right (Nat.succ_ne_zero k)]
    have e : -(((k + 1 : ℕ) : ℝ) + 1) = -((k : ℝ) + 2) := by push_cast; ring
    rw [e, trace_twoSided_B _ _ (isTwoSided_uvOf ρ hdet γ) (hdet γ) k]
    rfl

theorem trace_rho_P (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (sqrtEig n)) (eigenPull (ρ γ) (hdet γ) (sqrtEig n)) =
      chU (reA ρ hdet γ) (n + 1) * chU (reB ρ hdet γ) (n + 1) :=
  trace_twoSided_P _ _ (isTwoSided_uvOf ρ hdet γ) (hdet γ) n

theorem trace_rho_N (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-sqrtEig n))
        (eigenPull (ρ γ) (hdet γ) (-sqrtEig n)) =
      chU (reA ρ hdet γ) (n + 1) * chU (reB ρ hdet γ) (n + 1) :=
  trace_twoSided_N _ _ (isTwoSided_uvOf ρ hdet γ) (hdet γ) n

/-! ### The `γ`-terms of the eta series -/

/-- The terms with eigenvalue `n + 2`. -/
def sA (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((chU (reA ρ hdet γ) (n + 2) * chU (reB ρ hdet γ) n : ℝ) : ℂ) * wt s ((n : ℝ) + 2)

/-- The terms with eigenvalue `-(n + 1)`. -/
def sB (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((coefB (reA ρ hdet γ) (reB ρ hdet γ) n : ℝ) : ℂ) * wt s (-((n : ℝ) + 1))

/-- The terms with eigenvalue `√((n+1)(n+3))`. -/
def sP (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((chU (reA ρ hdet γ) (n + 1) * chU (reB ρ hdet γ) (n + 1) : ℝ) : ℂ) * wt s (sqrtEig n)

theorem norm_sA_le (γ : Γ) (s : ℂ) (n : ℕ) :
    ‖sA ρ hdet γ s n‖ ≤ ((n : ℝ) + 2) ^ (-(s.re - 2)) := by
  have hU1 := abs_chU_le (abs_reA_le ρ hdet γ) (n + 2)
  have hU2 := abs_chU_le (abs_reB_le ρ hdet γ) n
  have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [sA, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wt_of_pos hp, abs_mul]
  have e : ((n : ℝ) + 2) ^ (-(s.re - 2)) = ((n : ℝ) + 2) ^ (2 : ℝ) * ((n : ℝ) + 2) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [e, Real.rpow_two]
  have h1 : |chU (reA ρ hdet γ) (n + 2)| * |chU (reB ρ hdet γ) n| ≤ ((n : ℝ) + 2) ^ 2 := by
    push_cast at hU1
    have := abs_nonneg (chU (reA ρ hdet γ) (n + 2))
    have := abs_nonneg (chU (reB ρ hdet γ) n)
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

theorem norm_sB_le (γ : Γ) (s : ℂ) (n : ℕ) :
    ‖sB ρ hdet γ s n‖ ≤ ((n : ℝ) + 1) ^ (-(s.re - 2)) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : ((n : ℝ) + 1) ^ (-(s.re - 2)) = ((n : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [sB, norm_mul, Complex.norm_real, Real.norm_eq_abs, wt_neg, norm_neg, norm_wt_of_pos hp, e,
    Real.rpow_two]
  have h1 : |coefB (reA ρ hdet γ) (reB ρ hdet γ) n| ≤ ((n : ℝ) + 1) ^ 2 := by
    unfold coefB
    split_ifs with hn
    · rw [abs_zero]
      positivity
    · have hU1 := abs_chU_le (abs_reA_le ρ hdet γ) (n - 1)
      have hU2 := abs_chU_le (abs_reB_le ρ hdet γ) (n + 1)
      have e1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
        ring
      rw [e1] at hU1
      push_cast at hU2
      rw [abs_mul]
      have := abs_nonneg (chU (reA ρ hdet γ) (n - 1))
      have := abs_nonneg (chU (reB ρ hdet γ) (n + 1))
      nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

theorem norm_sP_le (γ : Γ) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖sP ρ hdet γ s n‖ ≤ 4 * ((n : ℝ) + 1) ^ (-(s.re - 2)) := by
  have hU1 := abs_chU_le (abs_reA_le ρ hdet γ) (n + 1)
  have hU2 := abs_chU_le (abs_reB_le ρ hdet γ) (n + 1)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hq : 0 < sqrtEig n := by linarith
  rw [sP, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wt_of_pos hq, abs_mul]
  have e : ((n : ℝ) + 1) ^ (-(s.re - 2)) = ((n : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [e, Real.rpow_two]
  have h1 : |chU (reA ρ hdet γ) (n + 1)| * |chU (reB ρ hdet γ) (n + 1)| ≤
      4 * ((n : ℝ) + 1) ^ 2 := by
    push_cast at hU1 hU2
    have := abs_nonneg (chU (reA ρ hdet γ) (n + 1))
    have := abs_nonneg (chU (reB ρ hdet γ) (n + 1))
    nlinarith
  have h2 : sqrtEig n ^ (-s.re) ≤ ((n : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hp b1.le (by linarith)
  calc |chU (reA ρ hdet γ) (n + 1)| * |chU (reB ρ hdet γ) (n + 1)| * sqrtEig n ^ (-s.re)
      ≤ (4 * ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ (-s.re) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hq.le _) (by positivity)
    _ = 4 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (-s.re)) := by ring

theorem summable_sA (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (sA ρ hdet γ s) :=
  Summable.of_norm_bounded (summable_shift_rpow two_pos (by linarith)) (norm_sA_le ρ hdet γ s)

theorem summable_sB (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (sB ρ hdet γ s) :=
  Summable.of_norm_bounded (summable_shift_rpow one_pos (by linarith)) (norm_sB_le ρ hdet γ s)

theorem summable_sP (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (sP ρ hdet γ s) :=
  Summable.of_norm_bounded ((summable_shift_rpow one_pos (by linarith)).mul_left 4)
    (norm_sP_le ρ hdet γ (by linarith))

/-- **The `γ`-term identity:** the `A` and `B` families combine to `etaPair (Re a) (Re b)`. -/
theorem tsum_sA_add_tsum_sB (γ : Γ) {s : ℂ} (hs : 3 < s.re) :
    ∑' n, sA ρ hdet γ s n + ∑' n, sB ρ hdet γ s n =
      etaPair (reA ρ hdet γ) (reB ρ hdet γ) s := by
  set α := reA ρ hdet γ
  set β := reB ρ hdet γ
  have hA := (summable_sA ρ hdet γ hs).hasSum
  have hB := (summable_sB ρ hdet γ hs).hasSum
  let fA : ℕ → ℂ := fun m => if 2 ≤ m then sA ρ hdet γ s (m - 2) else 0
  let fB : ℕ → ℂ := fun m => if 1 ≤ m then sB ρ hdet γ s (m - 1) else 0
  have hfA : HasSum fA (∑' n, sA ρ hdet γ s n) := by
    rw [← hasSum_nat_add_iff' 2]
    have e : ∑ i ∈ Finset.range 2, fA i = 0 := by simp [fA, Finset.sum_range_succ]
    rw [e, sub_zero]
    convert hA using 1
    funext n
    simp [fA]
  have hfB : HasSum fB (∑' n, sB ρ hdet γ s n) := by
    rw [← hasSum_nat_add_iff' 1]
    have e : ∑ i ∈ Finset.range 1, fB i = 0 := by simp [fB]
    rw [e, sub_zero]
    convert hB using 1
    funext n
    simp [fB]
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hcoef : ∀ m : ℕ, fA m + fB m = ((pairCoef α β m : ℝ) : ℂ) / (m : ℂ) ^ s := by
    intro m
    rcases Nat.lt_or_ge m 1 with h0 | h1
    · have : m = 0 := by omega
      subst this
      simp [fA, fB, pairCoef, Complex.zero_cpow hs0]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      subst this
      simp [fA, fB, sB, coefB, pairCoef]
    · have hm2 : ((m - 2 : ℕ) : ℝ) + 2 = m := by
        rw [Nat.cast_sub h2]
        ring
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        ring
      have hmpos : (0 : ℝ) < m := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast h2
        linarith
      have hne : m - 1 ≠ 0 := by omega
      simp only [fA, fB, ite_eq_left h2, ite_eq_left h1, sA, sB, coefB, ite_eq_right hne,
        pairCoef]
      rw [hm2, hm1, wt_neg, wt_of_pos hmpos, show m - 2 + 2 = m by omega,
        show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega]
      push_cast
      ring
  have hD : HasSum (fun m : ℕ => ((pairCoef α β m : ℝ) : ℂ) / (m : ℂ) ^ s)
      (∑' n, sA ρ hdet γ s n + ∑' n, sB ρ hdet γ s n) := by
    convert hfA.add hfB using 1
    funext m
    exact (hcoef m).symm
  exact hD.unique (hasSum_etaPair (abs_reA_le ρ hdet γ) (abs_reB_le ρ hdet γ) (by linarith))

/-- **The value at `0` is minus the cotangent product of `ρ(γ)`.** -/
theorem etaPair_rho_zero (γ : Γ) :
    etaPair (reA ρ hdet γ) (reB ρ hdet γ) 0 =
      ((-rotationCotProduct (standardMatrix (ρ γ).toLinearEquiv.toLinearMap) : ℝ) : ℂ) := by
  rw [etaPair_zero (abs_reA_le ρ hdet γ) (abs_reB_le ρ hdet γ),
    standardMatrix_twoSided (isTwoSided_uvOf ρ hdet γ),
    rotationCotProduct_twoMat (normSq_eq_one_of_mem_unitary (uvOf ρ hdet γ).1.2)
      (normSq_eq_one_of_mem_unitary (uvOf ρ hdet γ).2.2), neg_neg]
  rfl

end Data

/-! ### The eta invariant of `S³/ρΓ` -/

section Final

variable {Γ : Type*} [Group Γ] [Fintype Γ] (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The weighted multiplicity function of the spectrum of `B` on `S³/ρΓ`. -/
def multW (s : ℂ) (μ : ℝ) : ℂ :=
  (Nat.card {i | evenSigEigenvalue (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation i = μ} : ℂ) * wt s μ

theorem multW_eq (s : ℂ) (μ : ℝ) :
    multW ρ hdet hfree s μ = ((Fintype.card Γ : ℝ)⁻¹ * ∑ γ, LinearMap.trace ℝ
      (sphereEvenEigenspace μ) (eigenPull (ρ γ) (hdet γ) μ) : ℝ) * wt s μ := by
  unfold multW
  have e : (∑ γ, LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull (ρ γ) (hdet γ) μ)) =
      ∑ γ, LinearMap.trace ℝ (sphereEvenEigenspace μ) (sphereEigenPull ρ hdet hfree γ μ) := rfl
  rw [e, ← card_evenSigEigenvalue_orthogonalSphereQuotient_eq_average]
  push_cast
  rfl

theorem multW_A (s : ℂ) (n : ℕ) :
    multW ρ hdet hfree s ((n : ℝ) + 2) =
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, sA ρ hdet γ s n := by
  rw [multW_eq]
  simp only [trace_rho_A ρ hdet, sA]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem multW_B (s : ℂ) (n : ℕ) :
    multW ρ hdet hfree s (-((n : ℝ) + 1)) =
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, sB ρ hdet γ s n := by
  rw [multW_eq]
  simp only [trace_rho_B ρ hdet, sB]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem multW_P (s : ℂ) (n : ℕ) :
    multW ρ hdet hfree s (sqrtEig n) =
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, sP ρ hdet γ s n := by
  rw [multW_eq]
  simp only [trace_rho_P ρ hdet, sP]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem multW_N (s : ℂ) (n : ℕ) :
    multW ρ hdet hfree s (-sqrtEig n) =
      -(((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, sP ρ hdet γ s n) := by
  rw [multW_eq]
  simp only [trace_rho_N ρ hdet, sP, wt_neg]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

theorem multW_eq_zero (s : ℂ) {μ : ℝ}
    (h : ¬ (μ = 0 ∨ (∃ n : ℕ, μ = (n : ℝ) + 2) ∨ (∃ n : ℕ, μ = -((n : ℝ) + 1)) ∨
      (∃ n : ℕ, μ = sqrtEig n) ∨ (∃ n : ℕ, μ = -sqrtEig n))) : multW ρ hdet hfree s μ = 0 := by
  rw [multW_eq]
  have hker : ∀ j, LinearMap.ker (frameBSub j μ) = ⊥ := fun j =>
    ker_frameBSub_eq_bot fun hs => h (inSpec_cases hs)
  simp only [fun γ => trace_eigenPull_eq_zero (hdet γ) μ hker, Finset.sum_const_zero, mul_zero,
    Complex.ofReal_zero, zero_mul]

/-- **The eta series of `S³/ρΓ`** for `Re s` large. -/
theorem spectralEta_rho {s : ℂ} (hs : 3 < s.re)
    (hsum : Summable fun i => wt s (evenSigEigenvalue (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation i)) :
    spectralEta (evenSigEigenvalue (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) s =
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaPair (reA ρ hdet γ) (reB ρ hdet γ) s := by
  have hF := hasSum_spectralEta_fiber (evenSigEigenvalue
    (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) s hsum
  have hFm : HasSum (multW ρ hdet hfree s) (spectralEta (evenSigEigenvalue
      (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) s) := hF
  have hTA : HasSum (fun n : ℕ => multW ρ hdet hfree s ((n : ℝ) + 2))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, sA ρ hdet γ s n) := by
    simp only [multW_A ρ hdet hfree]
    exact (hasSum_sum fun γ _ => (summable_sA ρ hdet γ hs).hasSum).mul_left _
  have hTB : HasSum (fun n : ℕ => multW ρ hdet hfree s (-((n : ℝ) + 1)))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, sB ρ hdet γ s n) := by
    simp only [multW_B ρ hdet hfree]
    exact (hasSum_sum fun γ _ => (summable_sB ρ hdet γ hs).hasSum).mul_left _
  have hTP : HasSum (fun n : ℕ => multW ρ hdet hfree s (sqrtEig n))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, sP ρ hdet γ s n) := by
    simp only [multW_P ρ hdet hfree]
    exact (hasSum_sum fun γ _ => (summable_sP ρ hdet γ hs).hasSum).mul_left _
  have hTN : HasSum (fun n : ℕ => multW ρ hdet hfree s (-sqrtEig n))
      (-(((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, sP ρ hdet γ s n)) := by
    simp only [multW_N ρ hdet hfree]
    exact hTP.neg.congr_fun fun n => by rw [multW_P ρ hdet hfree]
  have iA : Function.Injective fun n : ℕ => (n : ℝ) + 2 := fun a b h => by
    simpa using h
  have iB : Function.Injective fun n : ℕ => -((n : ℝ) + 1) := fun a b h => by
    simpa using h
  have iP : Function.Injective sqrtEig := fun a b h => by
    have h2 : sqrtEig a ^ 2 = sqrtEig b ^ 2 := by rw [h]
    rw [sqrtEig_sq, sqrtEig_sq] at h2
    have h3 : ((a + 2 : ℕ) : ℝ) ^ 2 = ((b + 2 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
    have h4 : (a + 2) ^ 2 = (b + 2) ^ 2 := by exact_mod_cast h3
    have := (Nat.pow_left_injective two_ne_zero) h4
    omega
  have iN : Function.Injective fun n : ℕ => -sqrtEig n := fun a b h => iP (by simpa using h)
  have hU := (((hasSum_range_of_injective iA hTA).add_disjoint range_A_disjoint_B
      (hasSum_range_of_injective iB hTB)).add_disjoint range_AB_disjoint_P
      (hasSum_range_of_injective iP hTP)).add_disjoint range_ABP_disjoint_N
      (hasSum_range_of_injective iN hTN)
  have hsupp : Function.support (multW ρ hdet hfree s) ⊆
      (((range fun n : ℕ => (n : ℝ) + 2) ∪ range fun n : ℕ => -((n : ℝ) + 1)) ∪
        range sqrtEig) ∪ range fun n : ℕ => -sqrtEig n := by
    intro μ hμ
    by_contra hnot
    apply hμ
    rcases eq_or_ne μ 0 with h0 | h0
    · rw [h0, multW, wt_zero, mul_zero]
    · refine multW_eq_zero ρ hdet hfree s fun hc => hnot ?_
      rcases hc with h | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact absurd h h0
      · exact Or.inl (Or.inl (Or.inl ⟨n, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
      · exact Or.inl (Or.inr ⟨n, rfl⟩)
      · exact Or.inr ⟨n, rfl⟩
  have hall := (hasSum_subtype_iff_of_support_subset hsupp).mp hU
  rw [hFm.unique hall, add_neg_cancel_right, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact tsum_sA_add_tsum_sB ρ hdet γ hs

/-- The cotangent defect as the average of the values `etaPair · · 0`. -/
theorem sum_etaPair_zero [DecidableEq Γ] :
    ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaPair (reA ρ hdet γ) (reB ρ hdet γ) 0 =
      (cotangentDefect ρ : ℂ) := by
  simp only [etaPair_rho_zero ρ hdet]
  rw [cotangentDefect, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Γ))]
  have h1 : rotationCotProduct (standardMatrix (ρ 1).toLinearEquiv.toLinearMap) = 0 := by
    rw [map_one]
    have hI : standardMatrix ((1 : E4 ≃ₗᵢ[ℝ] E4).toLinearEquiv.toLinearMap) = 1 := by
      ext i j
      rw [standardMatrix_apply]
      simp [Matrix.one_apply]
    rw [hI, rotationCotProduct]
    simp [pfaffianFour]
  rw [h1, neg_zero, Complex.ofReal_zero, zero_add]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

/-- **Q02: `η_even(S³/ρΓ)` is the cotangent defect.** For a finite group `Γ` acting freely on the
round three-sphere by orientation-preserving isometries `ρ : Γ →* SO(4)`, the even eta invariant
of the quotient (descended round metric, quotient orientation) is
`cotangentDefect ρ = -(1/|Γ|) Σ_{γ ≠ 1} cot(α_γ/2) cot(β_γ/2)`. -/
theorem etaEven_eq_cotangentDefect_rho [DecidableEq Γ] :
    etaEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      (cotangentDefect ρ : ℂ) := by
  set g := orientedOrthogonalSphereRoundMetric ρ hdet hfree
  set o := (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
  obtain ⟨-, -, hfin, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have : Countable (evenSigIdx g o) := countable_of_finite_sublevels' _ hfin
  have hb' : signedHeatTrace (evenSigEigenvalue g o) =O[𝓝[>] 0]
      (· ^ (-(-1 / 2 : ℝ))) := by
    have e : (fun t : ℝ => t ^ (-(-1 / 2 : ℝ))) = fun t : ℝ => t ^ ((1 : ℝ) / 2) := by
      funext t
      norm_num
    rw [e]
    exact signedHeatTrace_evenSigEigenvalue_isBigO g o
  have hG : DifferentiableOn ℂ
      (fun s => ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaPair (reA ρ hdet γ) (reB ρ hdet γ) s)
      {s | 2 * (-1 / 2 : ℝ) - 1 < s.re} :=
    ((differentiable_const _).mul (Differentiable.fun_sum fun γ _ =>
      differentiable_etaPair _ _)).differentiableOn
  have hGeq : ∀ s : ℂ, max σ 3 < s.re →
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaPair (reA ρ hdet γ) (reB ρ hdet γ) s =
        spectralEta (evenSigEigenvalue g o) s := by
    intro s hs
    have h1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h3 : 3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    exact (spectralEta_rho ρ hdet hfree h3 (summable_wt _ hc hgap hσ h1.le)).symm
  have hE := eq_spectralEtaZero_of_differentiableOn (evenSigEigenvalue g o) hc hgap hσ hb'
    (by norm_num) hG hGeq
  rw [etaEven, ← hE]
  exact sum_etaPair_zero ρ hdet

end Final

end TwoSidedEta

end IndexTheory

end
