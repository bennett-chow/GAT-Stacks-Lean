import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracPartialConnection.BundleOperations
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.ContMDiff.RPow
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! Joint regularity of finite Gaussian bundle polynomials and their time derivatives. -/

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞ω}

private theorem gaussian_scalar_regular (d : ℝ) {U : Set (P × M)}
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (fun z => τ z.1) U)
    (hτ0 : ∀ z ∈ U, τ z.1 ≠ 0) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n
      (fun z => (4 * Real.pi * τ z.1) ^ (-d / 2) *
        Real.exp (-e z.1 z.2 / (2 * τ z.1))) U := by
  have hp : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n
      (fun z => (4 * Real.pi * τ z.1) ^ (-d / 2)) U := by
    intro z hz
    exact (Real.contDiffAt_rpow_const_of_ne (p := -d / 2)
      (mul_ne_zero (by positivity) (hτ0 z hz))).contMDiffAt.comp_contMDiffWithinAt z
        ((contMDiffWithinAt_const (c := 4 * Real.pi)).mul (hτ z hz))
  exact hp.mul (Real.contDiff_exp.contMDiff.comp_contMDiffOn
    (he.neg.div₀ ((contMDiffOn_const (c := (2 : ℝ))).mul hτ)
      (fun z hz => mul_ne_zero (by norm_num) (hτ0 z hz))))

/-- A finite Gaussian bundle polynomial is jointly `C^n` on any parameter domain
where time is nonzero and its phase and finitely many coefficients are jointly `C^n`. -/
theorem contMDiffOn_bundleGaussianPolynomial
    (d : ℝ) {U : Set (P × M)} {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (fun z => τ z.1) U)
    (hτ0 : ∀ z ∈ U, τ z.1 ≠ 0)
    {a : ℕ → P → ∀ x, V x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z => TotalSpace.mk' F z.2 (a k z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z => TotalSpace.mk' F z.2
        (bundleGaussianPolynomial d (e z.1) (fun k => a k z.1) N (τ z.1) z.2)) U := by
  have hsum := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := V) (F := F) (Finset.range (N + 1))
    (fun k hk => (hτ.pow k).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  exact (gaussian_scalar_regular d he hτ hτ0).smul_totalSpace hsum

/-- The fixed-fiber time derivative of the same finite Gaussian family is jointly
`C^n` for positive time, without losing regularity in its parameter and space variables. -/
theorem contMDiffOn_deriv_bundleGaussianPolynomial
    (d : ℝ) {U : Set (P × M)} {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n (fun z => τ z.1) U)
    (hτpos : ∀ z ∈ U, 0 < τ z.1)
    {a : ℕ → P → ∀ x, V x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z => TotalSpace.mk' F z.2 (a k z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z => TotalSpace.mk' F z.2
        (deriv (fun u => bundleGaussianPolynomial d (e z.1)
          (fun k => a k z.1) N u z.2) (τ z.1))) U := by
  have hτ0 : ∀ z ∈ U, τ z.1 ≠ 0 := fun z hz => (hτpos z hz).ne'
  have hsum := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := V) (F := F) (Finset.range (N + 1))
    (fun k hk => (hτ.pow k).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hsum' := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := V) (F := F) (Finset.range (N + 1))
    (fun k hk => ((contMDiffOn_const (c := (k : ℝ))).mul (hτ.pow (k - 1))).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hfactor :=
    (he.div₀ ((contMDiffOn_const (c := (2 : ℝ))).mul (hτ.pow 2))
      (fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero _ (hτ0 z hz)))).sub
    ((contMDiffOn_const (c := d)).div₀ ((contMDiffOn_const (c := (2 : ℝ))).mul hτ)
      (fun z hz => mul_ne_zero (by norm_num) (hτ0 z hz)))
  have h := (gaussian_scalar_regular d he hτ hτ0).smul_totalSpace
    ((hfactor.smul_totalSpace hsum).add_bundle hsum')
  apply h.congr
  intro z hz
  congr 1
  exact (hasDerivAt_bundleGaussianPolynomial d (e z.1) (fun k => a k z.1)
    N z.2 (hτpos z hz)).deriv

end DifferentialGeometry.Analysis.HeatEquation
