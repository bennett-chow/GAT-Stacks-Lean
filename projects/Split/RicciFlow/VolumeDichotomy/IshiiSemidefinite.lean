/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.Taylor.QuadraticBound
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Directional square-root estimates for the Euclidean Ishii theorem

The contraction with a diagonalized test Hessian uses the square roots of
the scalar quadratic forms of the principal matrix. Their Lipschitz bounds
can be uniform in the direction even where the matrix changes rank.
-/

noncomputable section
open Set DifferentialGeometry.Analysis
open scoped ContDiff Matrix Topology

namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A nonnegative function with a uniform upper quadratic expansion has
a Lipschitz square root. This includes points where the function vanishes. -/
private theorem sqrt_sub_le_of_quadratic_majorant {g : X → ℝ}
    {p : X → X →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x y, g y ≤ g x + p x (y - x) + K ^ 2 * ‖y - x‖ ^ 2) (x y : X) :
    Real.sqrt (g y) ≤ Real.sqrt (g x) + K * ‖y - x‖ := by
  let w := y - x
  have hquad (t : ℝ) :
      0 ≤ (K ^ 2 * ‖w‖ ^ 2) * (t * t) + p x w * t + g x := by
    have hh := (hg _).trans (h x (x + t • w))
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hh
    linarith only [hh]
  have hd := discrim_le_zero hquad
  have hgrad : p x w ≤ 2 * Real.sqrt (g x) * K * ‖w‖ := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    unfold discrim at hd
    calc
      (p x w) ^ 2 ≤ 4 * (K ^ 2 * ‖w‖ ^ 2) * g x := by linarith only [hd]
      _ = (2 * Real.sqrt (g x) * K * ‖w‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hg x)]
        ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  dsimp only [w] at hgrad
  nlinarith only [h x y, hgrad, Real.sq_sqrt (hg x)]

set_option maxHeartbeats 1200000 in
-- Elaborating the iterated derivatives and both finite sums uses a higher heartbeat limit.
/-- A uniform Lipschitz constant for all directional square roots of a
compactly supported nonnegative matrix field with twice continuous entries.
The direction coordinates may range independently over the unit interval
in absolute value. -/
theorem exists_lipschitz_sqrt_principal_quadratic {ι : Type*} [Fintype ι]
    (A : X → Matrix ι ι ℝ) (hA : ∀ i j, ContDiff ℝ 2 (fun x => A x i j))
    (hc : ∀ i j, HasCompactSupport (fun x => A x i j)) (hp : ∀ x, (A x).PosSemidef) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ι → ℝ, (∀ i, |v i| ≤ 1) → ∀ x y : X,
      |Real.sqrt (v ⬝ᵥ (A y *ᵥ v)) - Real.sqrt (v ⬝ᵥ (A x *ᵥ v))| ≤ K * ‖y - x‖ := by
  classical
  have hbound (i j : ι) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ z, ‖iteratedFDeriv ℝ 2 (fun x => A x i j) z‖ ≤ M := by
    let g (z : X) := ‖iteratedFDeriv ℝ 2 (fun x => A x i j) z‖
    have hg : Continuous g := (hA i j).continuous_iteratedFDeriv'.norm
    have hgc : HasCompactSupport g := ((hc i j).iteratedFDeriv (𝕜 := ℝ) 2).norm
    obtain ⟨z, hz⟩ := hg.exists_forall_ge_of_hasCompactSupport hgc
    exact ⟨_, norm_nonneg _, hz⟩
  choose M hM0 hM using hbound
  let C := ∑ i, ∑ j, M i j / 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    exact div_nonneg (hM0 i j) (by norm_num)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro v hv
  let a (i j : ι) (x : X) := A x i j
  let g (x : X) := v ⬝ᵥ (A x *ᵥ v)
  let p (x : X) : X →L[ℝ] ℝ := ∑ i, ∑ j, (v i * v j) • fderiv ℝ (a i j) x
  have hg (x : X) : 0 ≤ g x := by
    simpa only [star_trivial] using (hp x).dotProduct_mulVec_nonneg v
  have hexp (x : X) : g x = ∑ i, ∑ j, (v i * v j) * a i j x := by
    simp only [g, a, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hupper (x y : X) : g y ≤ g x + p x (y - x) + (Real.sqrt C) ^ 2 * ‖y - x‖ ^ 2 := by
    have hterm (i j : ι) :
        (v i * v j) * (a i j y - a i j x - fderiv ℝ (a i j) x (y - x)) ≤
          M i j / 2 * ‖y - x‖ ^ 2 := by
      have ht := norm_sub_sub_fderiv_le_of_iteratedFDeriv_two_le (f := a i j) (q := x) (y := y)
        (fun _ _ => (hA i j).contDiffAt) (fun _ _ => hM i j _)
      have hw : |v i * v j| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (hv i) (hv j) (abs_nonneg _) (zero_le_one' ℝ)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ht)
    rw [Real.sq_sqrt hC, hexp x, hexp y]
    apply sub_le_iff_le_add'.mp
    simp only [p, C, sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      linarith only [hterm i j]
  have hle := sqrt_sub_le_of_quadratic_majorant (Real.sqrt_nonneg C) hg hupper
  intro x y
  change |Real.sqrt (g y) - Real.sqrt (g x)| ≤ _
  have hxy := hle x y
  have hyx := hle y x
  rw [norm_sub_rev x y] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The directional estimate on a compact subset of the original open
set needs coefficient regularity and semidefiniteness only on that set's
open neighborhood. -/
theorem exists_lipschitzOn_sqrt_principal_quadratic [FiniteDimensional ℝ X]
    {ι : Type*} [Fintype ι] {Ω s : Set X} (hΩ : IsOpen Ω) (hs : IsCompact s) (hsΩ : s ⊆ Ω)
    (A : X → Matrix ι ι ℝ) (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A x i j) Ω)
    (hp : ∀ x ∈ Ω, (A x).PosSemidef) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ι → ℝ, (∀ i, |v i| ≤ 1) → ∀ x ∈ s, ∀ y ∈ s,
      |Real.sqrt (v ⬝ᵥ (A y *ᵥ v)) - Real.sqrt (v ⬝ᵥ (A x *ᵥ v))| ≤ K * ‖y - x‖ := by
  obtain ⟨χ, hχ, hχc, hχone, hχs, hχrange⟩ := exists_bump_compact hs hΩ hsΩ
  let B (x : X) := χ x • A x
  have hb (i j : ι) : ContDiff ℝ 2 (fun x => B x i j) := by
    change ContDiff ℝ 2 (fun x => χ x * A x i j)
    exact (((hχ.of_le (by simp)).contDiffOn).mul (hA i j)).contDiff_of_tsupport_subset
      hΩ (tsupport_mul_subset_left.trans hχs)
  have hbp (x : X) : (B x).PosSemidef := by
    by_cases hx : x ∈ Ω
    · exact (hp x hx).smul (hχrange (mem_range_self x)).1
    · have hz := image_eq_zero_of_notMem_tsupport (f := χ) (fun h => hx (hχs h))
      simpa only [B, hz, zero_smul] using (Matrix.PosSemidef.zero (n := ι) (R := ℝ))
  obtain ⟨K, hK, hbound⟩ := exists_lipschitz_sqrt_principal_quadratic B hb
    (fun _ _ => hχc.mul_right) hbp
  refine ⟨K, hK, fun v hv x hx y hy => ?_⟩
  simpa only [B, hχone.self_of_nhdsSet hx, hχone.self_of_nhdsSet hy, Pi.one_apply,
    one_smul] using hbound v hv x y

end RicciFlow.VolumeDichotomy
