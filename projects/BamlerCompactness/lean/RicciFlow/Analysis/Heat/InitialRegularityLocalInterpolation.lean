/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.CoordinateJetDerivativeNorm
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Interpolating a first derivative between a function and a high derivative

An elementary Landau–Kolmogorov type inequality, used to control low spatial derivatives of a
solution with zero initial data near the initial time.

## Main results

- `abs_coeff_le_of_abs_eval_le`: a polynomial of degree `< M` that is bounded by `B` at the
  nodes `(k + 1) / M` has all coefficients bounded by `interpolationConstant M * B`
  (inverse of the Vandermonde matrix).
- `abs_deriv_le_of_interpolation`: if `g` is `C^M` (`M ≥ 2`) near `[0, r]`, `|g| ≤ A` and
  `|g^{(M)}| ≤ B` on `[0, r]`, then `|g'(0)| ≤ interpolationConstant M * (A / r + B r^{M-1})`.
  The proof compares `g` at the nodes `r (k + 1) / M` with its Taylor polynomial at `0`.
- `norm_iteratedFDeriv_succ_le_of_interpolation`: the multivariate version for one more
  derivative: `‖D^{k+1} F(x)‖ ≤ n^{k+1} C_M (A / r + B r^{M-1})` when `‖D^k F‖ ≤ A` and
  `‖D^{k+M} F‖ ≤ B` on `B̄(x, r)`, obtained from the one-dimensional inequality along
  coordinate lines applied to coordinate components of `D^k F`.
-/

open Set Filter Metric
open scoped Topology ContDiff Nat Matrix

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

open RicciFlow.Analysis.Calculus

/-- The interpolation nodes `(k + 1) / M`, `k < M`, which lie in `(0, 1]`. -/
def interpolationNode (M : ℕ) (k : Fin M) : ℝ := ((k : ℝ) + 1) / M

/-- The interpolation nodes are pairwise distinct. -/
theorem interpolationNode_injective (M : ℕ) : Function.Injective (interpolationNode M) := by
  intro k l h
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
  unfold interpolationNode at h
  rw [div_left_inj' hM] at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-- The interpolation nodes lie in `[0, 1]`. -/
theorem interpolationNode_mem_Icc (M : ℕ) (k : Fin M) :
    interpolationNode M k ∈ Icc (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast k.pos
  unfold interpolationNode
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hM]
  exact_mod_cast Nat.succ_le_of_lt k.isLt

/-- The coefficient-recovery constant: the sum of the absolute values of the entries of the
inverse Vandermonde matrix of the nodes `interpolationNode M`. -/
def interpolationConstant (M : ℕ) : ℝ :=
  ∑ i, ∑ k, |(Matrix.vandermonde (interpolationNode M))⁻¹ i k|

/-- The coefficient-recovery constant is nonnegative. -/
theorem interpolationConstant_nonneg (M : ℕ) : 0 ≤ interpolationConstant M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Coefficient recovery.** A polynomial `σ ↦ ∑ j, b j σ ^ j` of degree `< M` that is bounded
by `B` at the nodes `interpolationNode M` has every coefficient bounded by
`interpolationConstant M * B`. -/
theorem abs_coeff_le_of_abs_eval_le {M : ℕ} (b : Fin M → ℝ) {B : ℝ}
    (h : ∀ k, |∑ j, b j * interpolationNode M k ^ (j : ℕ)| ≤ B) (i : Fin M) :
    |b i| ≤ interpolationConstant M * B := by
  set V := Matrix.vandermonde (interpolationNode M) with hV
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (interpolationNode_injective M))
  have hB : 0 ≤ B := (abs_nonneg _).trans (h i)
  have hb : b = V⁻¹ *ᵥ (V *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
  have hc : ∀ k, |(V *ᵥ b) k| ≤ B := by
    intro k
    have hk : (V *ᵥ b) k = ∑ j, b j * interpolationNode M k ^ (j : ℕ) := by
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.vandermonde_apply, mul_comm]
    rw [hk]
    exact h k
  have hi : b i = ∑ k, V⁻¹ i k * (V *ᵥ b) k := by
    conv_lhs => rw [hb]
    rfl
  calc |b i| = |∑ k, V⁻¹ i k * (V *ᵥ b) k| := by rw [hi]
    _ ≤ ∑ k, |V⁻¹ i k| * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
    _ = (∑ k, |V⁻¹ i k|) * B := by rw [Finset.sum_mul]
    _ ≤ interpolationConstant M * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact Finset.single_le_sum (f := fun i => ∑ k, |V⁻¹ i k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- **One-dimensional interpolation.** If `g` is `C^M` (`M ≥ 2`) at every point of `[0, r]`,
`|g| ≤ A` and `|g^{(M)}| ≤ B` on `[0, r]`, then
`|g'(0)| ≤ interpolationConstant M * (A / r + B * r ^ (M - 1))`. -/
theorem abs_deriv_le_of_interpolation {M : ℕ} (hM : 2 ≤ M) {g : ℝ → ℝ} {r A B : ℝ}
    (hr : 0 < r) (hg : ∀ s ∈ Icc 0 r, ContDiffAt ℝ M g s)
    (hA : ∀ s ∈ Icc 0 r, |g s| ≤ A) (hB : ∀ s ∈ Icc 0 r, |iteratedDeriv M g s| ≤ B) :
    |deriv g 0| ≤ interpolationConstant M * (A / r + B * r ^ (M - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 h0)
  have hcd : ContDiffOn ℝ (n + 1 : ℕ) g (Icc 0 r) := fun s hs' => (hg s hs').contDiffWithinAt
  set b : Fin (n + 1) → ℝ :=
    fun i => r ^ (i : ℕ) / ((i : ℕ)! : ℝ) * iteratedDerivWithin i g (Icc 0 r) 0 with hbdef
  have hrem : ∀ k : Fin (n + 1),
      |∑ j, b j * interpolationNode (n + 1) k ^ (j : ℕ)| ≤ A + B * r ^ (n + 1) / n ! := by
    intro k
    obtain ⟨hk0, hk1⟩ := interpolationNode_mem_Icc (n + 1) k
    set x := r * interpolationNode (n + 1) k with hxdef
    have hx : x ∈ Icc 0 r := ⟨mul_nonneg hr.le hk0, by nlinarith⟩
    have htay := taylor_mean_remainder_bound (n := n) hr.le (by exact_mod_cast hcd) hx
      (C := B) (fun y hy => by
        rw [iteratedDerivWithin_eq_iteratedDeriv hs (hg y hy) hy, Real.norm_eq_abs]
        exact hB y hy)
    have heq : taylorWithinEval g n (Icc 0 r) 0 x =
        ∑ j, b j * interpolationNode (n + 1) k ^ (j : ℕ) := by
      rw [taylor_within_apply, Finset.sum_range
        (fun j => (((j ! : ℕ) : ℝ)⁻¹ * (x - 0) ^ j) • iteratedDerivWithin j g (Icc 0 r) 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hbdef, smul_eq_mul, sub_zero, hxdef, mul_pow]
      field_simp
    rw [← heq]
    have hxr : (x - 0) ^ (n + 1) ≤ r ^ (n + 1) := by
      rw [sub_zero]
      exact pow_le_pow_left₀ hx.1 hx.2 _
    have hgx := hA x hx
    rw [Real.norm_eq_abs] at htay
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have hmono : B * (x - 0) ^ (n + 1) / n ! ≤ B * r ^ (n + 1) / n ! := by
      gcongr
    calc |taylorWithinEval g n (Icc 0 r) 0 x|
        ≤ |g x| + |g x - taylorWithinEval g n (Icc 0 r) 0 x| := by
          have := abs_sub_abs_le_abs_sub (taylorWithinEval g n (Icc 0 r) 0 x) (g x)
          rw [abs_sub_comm] at this
          linarith [abs_nonneg (g x)]
      _ ≤ A + B * r ^ (n + 1) / n ! := by linarith
  have h1 : (1 : ℕ) < n + 1 := by omega
  have hcoeff := abs_coeff_le_of_abs_eval_le b hrem ⟨1, h1⟩
  have hb1 : b ⟨1, h1⟩ = r * deriv g 0 := by
    have hd : DifferentiableAt ℝ g 0 :=
      (hg 0 h0).differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
    simp only [hbdef, pow_one, Nat.factorial_one, Nat.cast_one, div_one, iteratedDerivWithin_one]
    rw [hd.derivWithin (hs 0 h0)]
  rw [hb1, abs_mul, abs_of_pos hr] at hcoeff
  have hC := interpolationConstant_nonneg (n + 1)
  have hfac1 : (1 : ℝ) ≤ n ! := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrn : 0 ≤ B * r ^ n := mul_nonneg hB0 (pow_nonneg hr.le n)
  rw [Nat.add_sub_cancel]
  have hdiv : |deriv g 0| ≤ interpolationConstant (n + 1) * (A + B * r ^ (n + 1) / n !) / r := by
    rw [le_div_iff₀ hr]
    linarith
  have hsplit : interpolationConstant (n + 1) * (A + B * r ^ (n + 1) / n !) / r =
      interpolationConstant (n + 1) * (A / r + B * r ^ n / n !) := by
    field_simp
    ring
  rw [hsplit] at hdiv
  refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := div_le_self hrn hfac1
  linarith

section Multivariate

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- A coordinate component of `D^k F` is bounded by `‖D^k F‖`. -/
theorem abs_coordinateJetComponent_le (e : OrthonormalBasis ι ℝ V) (k : ℕ) (F : V → ℝ)
    (v : Fin k → ι) (y : V) :
    |coordinateJetComponent e k F v y| ≤ ‖iteratedFDeriv ℝ k F y‖ := by
  simpa only [coordinateJetComponent, Real.norm_eq_abs, e.norm_eq_one,
    Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ k F y).le_opNorm (fun j => e (v j))

/-- A coordinate component of the derivatives of a smooth function is smooth. -/
theorem contDiffAt_coordinateJetComponent (e : OrthonormalBasis ι ℝ V) (k : ℕ) {F : V → ℝ}
    {y : V} (hF : ContDiffAt ℝ ∞ F y) (v : Fin k → ι) :
    ContDiffAt ℝ ∞ (coordinateJetComponent e k F v) y := by
  have h : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k F) y :=
    hF.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) ℝ
    (fun j => e (v j))).contDiff.contDiffAt.comp y h

/-- Along the coordinate line through `x` in direction `e i`, a coordinate component of `D^k F`
has derivative the coordinate component of `D^{k+1} F` with the index `i` prepended. -/
theorem hasDerivAt_line_coordinateJetComponent (e : OrthonormalBasis ι ℝ V) (k : ℕ)
    {F : V → ℝ} (x : V) (i : ι) (v : Fin k → ι) {s : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x + s • e i)) :
    HasDerivAt (fun s' => coordinateJetComponent e k F v (x + s' • e i))
      (coordinateJetComponent e (k + 1) F (Fin.cons i v) (x + s • e i)) s := by
  have hline : HasDerivAt (fun s' : ℝ => x + s' • e i) (e i) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (e i)).const_add x
  have hd : DifferentiableAt ℝ (coordinateJetComponent e k F v) (x + s • e i) :=
    (contDiffAt_coordinateJetComponent e k hF v).differentiableAt (by simp)
  refine (hd.hasFDerivAt.comp_hasDerivAt s hline).congr_deriv ?_
  rw [fderiv_coordinateJetComponent_apply e k
    (hF.of_le (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))) v]
  unfold coordinateJetComponent
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- Iterated derivatives along a coordinate line of a coordinate component of `D^k F` are
bounded by the norm of the derivative of the combined order. -/
theorem abs_iteratedDeriv_line_coordinateJetComponent_le (e : OrthonormalBasis ι ℝ V)
    {F : V → ℝ} {U : Set V} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (x : V) (i : ι) :
    ∀ (m k : ℕ) (v : Fin k → ι) (s : ℝ), x + s • e i ∈ U →
      |iteratedDeriv m (fun s' => coordinateJetComponent e k F v (x + s' • e i)) s| ≤
        ‖iteratedFDeriv ℝ (k + m) F (x + s • e i)‖ := by
  intro m
  induction m with
  | zero =>
    intro k v s _
    simp only [iteratedDeriv_zero, Nat.add_zero]
    exact abs_coordinateJetComponent_le e k F v _
  | succ m ih =>
    intro k v s hs
    have hO : IsOpen {s' : ℝ | x + s' • e i ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hev : deriv (fun s' => coordinateJetComponent e k F v (x + s' • e i)) =ᶠ[𝓝 s]
        fun s' => coordinateJetComponent e (k + 1) F (Fin.cons i v) (x + s' • e i) := by
      filter_upwards [hO.mem_nhds hs] with s' hs'
      exact (hasDerivAt_line_coordinateJetComponent e k x i v
        (hF.contDiffAt (hU.mem_nhds hs'))).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv,
      ((hev.iteratedFDeriv ℝ m).self_of_nhds), ← iteratedDeriv_eq_iteratedFDeriv]
    have h := ih (k + 1) (Fin.cons i v) s hs
    rwa [show k + 1 + m = k + (m + 1) by omega] at h

/-- **Multivariate interpolation for one more derivative.** If `F` is smooth on an open set
containing `B̄(x, r)`, `‖D^k F‖ ≤ A` and `‖D^{k+M} F‖ ≤ B` on `B̄(x, r)` (`M ≥ 2`), then
`‖D^{k+1} F(x)‖ ≤ n^{k+1} * interpolationConstant M * (A / r + B * r ^ (M - 1))`, where `n` is
the dimension. -/
theorem norm_iteratedFDeriv_succ_le_of_interpolation (e : OrthonormalBasis ι ℝ V)
    {F : V → ℝ} {U : Set V} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {x : V} {r : ℝ}
    (hr : 0 < r) (hxU : closedBall x r ⊆ U) (k : ℕ) {M : ℕ} (hM : 2 ≤ M) {A B : ℝ}
    (hA : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ k F y‖ ≤ A)
    (hB : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ (k + M) F y‖ ≤ B) :
    ‖iteratedFDeriv ℝ (k + 1) F x‖ ≤
      (Fintype.card ι : ℝ) ^ (k + 1) * interpolationConstant M * (A / r + B * r ^ (M - 1)) := by
  have hline (i : ι) {s : ℝ} (hs : s ∈ Icc 0 r) : x + s • e i ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, e.norm_eq_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hcomp (w : Fin (k + 1) → ι) :
      |iteratedFDeriv ℝ (k + 1) F x (fun j => e (w j))| ≤
        interpolationConstant M * (A / r + B * r ^ (M - 1)) := by
    set g : ℝ → ℝ := fun s => coordinateJetComponent e k F (Fin.tail w) (x + s • e (w 0))
      with hgdef
    have hxs (s : ℝ) (hs : s ∈ Icc 0 r) : x + s • e (w 0) ∈ U := hxU (hline (w 0) hs)
    have hder : deriv g 0 = iteratedFDeriv ℝ (k + 1) F x (fun j => e (w j)) := by
      have h0 : x + (0 : ℝ) • e (w 0) ∈ U := hxs 0 ⟨le_rfl, hr.le⟩
      have h := (hasDerivAt_line_coordinateJetComponent e k x (w 0) (Fin.tail w)
        (hF.contDiffAt (hU.mem_nhds h0))).deriv
      rw [hgdef, h, zero_smul, add_zero, Fin.cons_self_tail]
      rfl
    rw [← hder]
    refine abs_deriv_le_of_interpolation hM hr (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · have hline' : ContDiff ℝ ∞ (fun s' : ℝ => x + s' • e (w 0)) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hM' : (M : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (M : ℕ∞) ≤ ⊤)
      exact ((contDiffAt_coordinateJetComponent e k (hF.contDiffAt (hU.mem_nhds (hxs s hs)))
        (Fin.tail w)).comp s hline'.contDiffAt).of_le hM'
    · exact (abs_coordinateJetComponent_le e k F _ _).trans (hA _ (hline (w 0) hs))
    · exact (abs_iteratedDeriv_line_coordinateJetComponent_le e hU hF x (w 0) M k
        (Fin.tail w) s (hxs s hs)).trans (hB _ (hline (w 0) hs))
  refine (norm_multilinear_le_sum_basis e (iteratedFDeriv ℝ (k + 1) F x)).trans ?_
  refine (Finset.sum_le_sum fun w _ => hcomp w).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_assoc]

end Multivariate

end RicciFlow.Analysis.Heat.InitialRegularityLocal
