/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FiniteJetSymmetry
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Polynomial realization of a finite differentiable jet

The Taylor polynomial formed from the actual Frechet derivatives of a real
Cn map has exactly those derivatives through order n at its center. Its
smoothness does not impose extra regularity on the original function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace FiniteJetRealization
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual finite Taylor coefficients, extended by zero after order n. -/
def taylorSeries (n : ℕ) (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun k => if k ≤ n then (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x else 0

/-- The finite Taylor polynomial centered at x. -/
def taylorPolynomial (n : ℕ) (f : E → F) (x : E) : E → F :=
  fun y => (taylorSeries n f x).sum (y - x)

/-- The Taylor series has no coefficients above the selected order. -/
theorem taylorSeries_finite (n : ℕ) (f : E → F) (x : E) :
    ∀ k, n + 1 ≤ k → taylorSeries n f x k = 0 := by
  intro k hk
  simp only [taylorSeries, ite_eq_right (show ¬k ≤ n by omega)]

/-- The finite Taylor polynomial is smooth at every order, irrespective
of the regularity of the original function used to select its coefficients. -/
theorem contDiff_taylorPolynomial (n : ℕ) (f : E → F) (x : E) (q : ℕ∞ω) :
    ContDiff ℝ q (taylorPolynomial n f x) := by
  have hs : ContDiff ℝ q (taylorSeries n f x).sum := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact ((taylorSeries n f x).hasFiniteFPowerSeriesOnBall_of_finite
      (taylorSeries_finite n f x) |>.cpolynomialAt_of_mem (by simp)).contDiffAt
  exact hs.comp (contDiff_id.sub contDiff_const)

/-- The actual finite Taylor polynomial realizes all selected Frechet jets
of a Cn map on an open neighborhood of the center. -/
theorem iteratedFDeriv_taylorPolynomial {U : Set E} (hU : IsOpen U)
    {f : E → F} {x : E} (hx : x ∈ U) {n : ℕ} (hf : ContDiffOn ℝ n f U)
    {k : ℕ} (hk : k ≤ n) :
    iteratedFDeriv ℝ k (taylorPolynomial n f x) x = iteratedFDeriv ℝ k f x := by
  classical
  have hp : HasFPowerSeriesOnBall (taylorPolynomial n f x) (taylorSeries n f x) x ⊤ := by
    change HasFPowerSeriesOnBall (fun z => (taylorSeries n f x).sum (z - x)) _ x ⊤
    convert ((taylorSeries n f x).hasFiniteFPowerSeriesOnBall_of_finite
        (taylorSeries_finite n f x)).toHasFPowerSeriesOnBall.comp_sub x using 1
    simp
  ext v
  rw [hp.iteratedFDeriv_eq_sum ((contDiff_taylorPolynomial n f x ω).analyticOnNhd.analyticOn)]
  have hperm (σ : Equiv.Perm (Fin k)) :
      taylorSeries n f x k (fun i => v (σ i)) =
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x v := by
    simp only [taylorSeries, ite_eq_left hk, smul_apply]
    change (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (v ∘ σ) = _
    rw [FiniteJetSymmetry.iteratedFDeriv_comp_perm hU
      (hf.of_le (by exact_mod_cast hk)) hx σ v]
  simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Finite differentiability at a single point suffices for one globally
smooth polynomial to match every actual jet through the specified order. -/
theorem exists_smooth_jet_representative {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ p : E → F, ContDiff ℝ ∞ p ∧ ∀ k ≤ n, iteratedFDeriv ℝ k p x =
      iteratedFDeriv ℝ k f x := by
  obtain ⟨U, hUx, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hUx
  exact ⟨taylorPolynomial n f x, contDiff_taylorPolynomial n f x ∞,
    fun k hk => iteratedFDeriv_taylorPolynomial hV hxV (hfU.mono hVU) hk⟩

end FiniteJetRealization
