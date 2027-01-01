/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscWindow

/-! # Lower metric comparison in the reference frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- One projected sheet with radius c q^p. Its height is a proper
exhaustion toward zero, and the potential representatives need
only agree modulo harmonic terms along the discs. -/
def nativeDiscSheetData {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (q : X → ℝ) (u : ℝ → X → ℝ) (y : X → E) (I : X → E → X)
    (f : X → ℝ → E → ℝ) (p : ℕ) (b C L d κ c F : ℝ) : Prop :=
  Continuous q ∧ (∀ x, q x ∈ Ioc (0 : ℝ) 1) ∧
  (∀ r : ℝ, 0 < r → IsCompact {x | r ≤ q x}) ∧
  ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 b, ∀ x, 1 - κ * Real.log (q x) ≤ u t x) ∧
  (∀ x, ContinuousAt (I x) (y x) ∧ I x (y x) = x ∧
    ∀ᶠ w in 𝓝 (y x), y (I x w) = w) ∧
  let R := fun x => c * q x ^ p
  nativeDiscBranches R y f b F ∧
  ∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x →
    nativeDiscChartData (f x) (fun s z => u s (I x z)) (y x) v t C L d

/-- In the real frame for h use a lower bound on the squared
volume ratio. The upper estimate costs m−1 real eigenvalues. -/
def nativeDiscEllipticityContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (e : Module.Basis (Fin m) ℝ E) (g h : E →L[ℝ] E →L[ℝ] ℝ),
    1 ≤ m → Matrix.of (fun i j => h (e i) (e j)) = 1 →
    (∀ x y, g x y = g y x) → (∀ x, x ≠ 0 → 0 < g x x) →
    ∀ C D ρ δ ell : ℝ, 0 < C → 0 < ρ →
    (∀ w, g w w ≤ C * Real.exp (D * ell) * h w w) →
    ρ * Real.exp (-δ * ell) ≤ (Matrix.of (fun i j => g (e i) (e j))).det →
    ∀ w, ρ / (m * C) ^ (m - 1) * Real.exp (-(δ + ((m - 1 : ℕ) : ℝ) * D) * ell) *
      h w w ≤ g w w

open Matrix

private theorem exponential_floor (k : ℕ) (U D ρ δ ell g h : ℝ)
    (hu : 0 < U) (hle : ρ * Real.exp (-δ * ell) * h ≤ (U * Real.exp (D * ell)) ^ k * g) :
    ρ / U ^ k * Real.exp (-(δ + k * D) * ell) * h ≤ g := by
  have ht : 0 < (U * Real.exp (D * ell)) ^ k := by positivity
  apply (mul_le_mul_iff_right₀ ht).mp
  refine le_trans (le_of_eq ?_) hle
  rw [mul_pow, ← Real.exp_nat_mul]
  rw [show -(δ + k * D) * ell = -δ * ell - k * (D * ell) by ring, Real.exp_sub]
  field_simp

/-- Bound the trace in the reference frame, then use the same
coordinates for the determinant and the two quadratic forms. -/
theorem native_disc_ellipticity : nativeDiscEllipticityContract := by
  intro E _ _ m e g h hdim he hs hp C D ρ δ ell hc _ hu hd w
  let B := g.toBilinForm.toMatrix e
  have hB : B = Matrix.of (fun i j => g (e i) (e j)) := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply _ _ _ _
  have pos : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial, hB, Matrix.of_apply, Matrix.of_apply]
      exact hs _ _
    · intro a ha
      unfold B
      rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hp _ ((LinearEquiv.map_ne_zero_iff _).mpr ha)
  let c := fun i => h (e i) w
  have hw : e.equivFun.symm c = w := by
    rw [e.equivFun_symm_apply]
    exact native_frame_resolve h e he w
  have hh : c ⬝ᵥ c = h w w := by
    have ha := congrArg (h.flip w) (native_frame_resolve h e he w)
    simpa only [c, dotProduct, map_sum, map_smul, smul_eq_mul,
      ContinuousLinearMap.flip_apply] using ha
  have hg : c ⬝ᵥ B *ᵥ c = g w w := by
    unfold B
    rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hw]
    rfl
  have hT : B.trace = ∑ i, g (e i) (e i) := by simp [hB, Matrix.trace]
  have hl := native_disc_spectrum B pos.posSemidef c
  rw [hh, hg] at hl
  rw [← hB] at hd
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply exponential_floor (m - 1) (m * C) D ρ δ ell (g w w) (h w w) (by positivity)
  have hh₀ : 0 ≤ h w w := by
    rw [← hh]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hg₀ : 0 ≤ g w w := by
    by_cases hz : w = 0
    · simp [hz]
    · exact (hp w hz).le
  have ht : 0 ≤ B.trace := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ => (hp _ (e.ne_zero i)).le
  have htr : B.trace ≤ m * C * Real.exp (D * ell) := by
    rw [hT, mul_assoc]
    have hub (i : Fin m) : g (e i) (e i) ≤ C * Real.exp (D * ell) := by
      have hii : h (e i) (e i) = 1 := by
        simpa only [Matrix.of_apply, Matrix.one_apply_eq] using congrArg (fun A => A i i) he
      simpa only [hii, mul_one] using hu (e i)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hub i)
  exact (mul_le_mul_of_nonneg_right hd hh₀).trans (hl.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htr _) hg₀))

end DifferentialGeometry.PDE.RicciFlow
end
