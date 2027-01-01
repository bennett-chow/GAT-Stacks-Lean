import Continuation.DiracHeatKernel.HeatSeries
import Continuation.DiracHeatKernel.DependentSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spectral section kernels on possibly nontrivial complex bundles

The values at two points lie in their original, possibly different fibers.
Explicit polynomial section bounds and heat summability give an operator-norm
convergent rank-one series. Identifying this series with the geometric heat
operator still requires the original L² integration and regularity comparisons.
-/

noncomputable section

open Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]

/-- The spectral rank-one series maps the fiber at `y` to the fiber at `x`.
No global trivialization of the bundle is assumed. -/
def spectralSectionKernel (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (t : ℝ) (x y : X) :
    E y →L[ℂ] E x :=
  ∑' j, Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)

/-- Polynomial bounds on both section values bound the actual rank-one map. -/
theorem norm_rankOne_section_le (ψ : ι → ∀ x, E x) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m) (j : ι) (x y : X) :
    ‖InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)‖ ≤
      C ^ 2 * (rate j + 1) ^ (m + m) := by
  rw [InnerProductSpace.norm_rankOne]
  calc
    _ ≤ (C * (rate j + 1) ^ m) * (C * (rate j + 1) ^ m) :=
      mul_le_mul (hψ j x) (hψ j y) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg (add_nonneg (hrate j) zero_le_one) m))
    _ = _ := by rw [pow_add]; ring

/-- Absolute operator-norm convergence at every pair of original fibers. -/
theorem summable_norm_spectralSectionKernel (ψ : ι → ∀ x, E x) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (x y : X) :
    Summable (fun j =>
      ‖Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)‖) :=
  summable_norm_heat_smul_of_polynomial_bound rate hrate
    (fun j => InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)) (C ^ 2) (m + m)
    (fun j => norm_rankOne_section_le ψ rate hrate C hC m hψ j x y) ht hs

variable [∀ x, CompleteSpace (E x)]

/-- The defining series genuinely converges, rather than relying on the default
value of an undefined totalized infinite sum. -/
theorem hasSum_spectralSectionKernel (ψ : ι → ∀ x, E x) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (x y : X) :
    HasSum (fun j =>
      Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y))
      (spectralSectionKernel ψ rate t x y) :=
  (summable_norm_spectralSectionKernel ψ rate hrate C hC m hψ ht hs x y).of_norm.hasSum

/-- One finite set controls the tails simultaneously in all original fibers
and at every time bounded below by `δ`. This does not identify distinct fibers
or require a global bundle frame. -/
theorem spectralSectionKernel_uniform_tails
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {δ : ℝ} (hδ : 0 < δ) (hs : Summable (fun j => Real.exp (-(δ / 2) * rate j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : Finset ι in atTop, ∀ t : ℝ, δ ≤ t → ∀ x y,
      ‖spectralSectionKernel ψ rate t x y -
        ∑ j ∈ a, Real.exp (-t * rate j) •
          InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)‖ < ε := by
  let u : ι → ℝ := fun j => C ^ 2 * ((rate j + 1) ^ (m + m) * Real.exp (-δ * rate j))
  have hu : Summable u :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate hδ hs (m + m)).mul_left _
  have hb (j : ι) (t : ℝ) (ht : δ ≤ t) (x y : X) :
      ‖Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)‖ ≤ u j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-δ * rate j) * ‖InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_neg_mul_le_of_le_time (hrate j) ht)
          (norm_nonneg _)
      _ ≤ Real.exp (-δ * rate j) * (C ^ 2 * (rate j + 1) ^ (m + m)) :=
        mul_le_mul_of_nonneg_left (norm_rankOne_section_le ψ rate hrate C hC m hψ j x y)
          (Real.exp_pos _).le
      _ = u j := by dsimp [u]; ring
  let Z := {t : ℝ // δ ≤ t} × X × X
  let f (j : ι) (z : Z) : E z.2.2 →L[ℂ] E z.2.1 :=
    Real.exp (-z.1.1 * rate j) • InnerProductSpace.rankOne ℂ (ψ j z.2.1) (ψ j z.2.2)
  have he := uniform_tails_dependentSeries f hu
    (fun j z => hb j z.1.1 z.1.2 z.2.1 z.2.2) hε
  filter_upwards [he] with a ha t ht x y
  exact ha (⟨t, ht⟩, x, y)

/-- Hermitian symmetry swaps the two original bundle fibers. -/
theorem spectralSectionKernel_adjoint
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (x y : X) :
    (spectralSectionKernel ψ rate t x y).adjoint = spectralSectionKernel ψ rate t y x := by
  have hh := (hasSum_spectralSectionKernel ψ rate hrate C hC m hψ ht hs x y).mapL
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun j => (Real.exp (-t * rate j) •
    InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)).adjoint)
      (spectralSectionKernel ψ rate t x y).adjoint at hh
  have hh' : HasSum (fun j => Real.exp (-t * rate j) •
      InnerProductSpace.rankOne ℂ (ψ j y) (ψ j x))
      (spectralSectionKernel ψ rate t x y).adjoint := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ,
      RCLike.conj_ofReal, InnerProductSpace.adjoint_rankOne] using hh
  exact hh'.tsum_eq.symm

end IndexTheory.SpinCIndex
