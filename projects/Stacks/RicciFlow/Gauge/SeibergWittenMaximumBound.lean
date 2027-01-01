/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! # The pointwise algebra of the Seiberg–Witten maximum bound

Source: Differential Geometry Stacks Project, *Regularity of the Seiberg–Witten moduli space*,
`threetheorems/gauge-theory/donaldson/regularity.html`, sections `#maximum`, `#weitzenboeck`,
`#pairs`, `#product` and `#average`.

On a closed spinᶜ four-manifold with scalar curvature `s`, a solution `(A, ψ)` of the perturbed
Seiberg–Witten equations satisfies, for `u = |ψ|²` and the Laplacian `Δ = div ∇`,
`½ Δu = |∇_A ψ|² + ¼ s u + ¼ u² + ½ ⟨ρ(η)ψ, ψ⟩`. At a point where `u` attains a positive maximum
`m` one has `Δu ≤ 0`, and with `a = ‖ρ(η)‖_op` this gives `0 ≥ ¼ s m + ¼ m² − ½ a m`, hence
`m ≤ −s + 2a` and `max u ≤ ‖s₋‖_∞ + 2 ‖ρ(η)‖_{∞,op}` with `s₋ = max(−s, 0)`.

This file checks the finite-dimensional algebra of that argument. The geometric inputs (the
Weitzenböck formula itself, the product rule for `u`, the second derivative test and the
identity `½⟨ρ(q(ψ))ψ, ψ⟩ = ¼ u²`) are hypotheses here, not proved here.

* Clifford pairs. Suppose `C i * C i = −1` for every `i` and `C i * C j = −(C j * C i)` for
  `i ≠ j` in a ring. If `i ≠ j`, then `(C_i C_j)(C_i C_l) = C_j C_l` for every `l`
  (`cliffordPair_mul_shared`) and `(C_i C_j)² = −1` (`cliffordPair_mul_self`). If `i ≠ l` and
  `j ≠ l`, then `(C_i C_l)(C_i C_j) = −C_j C_l` (`cliffordPair_mul_shared_swap`). So for
  pairwise distinct `i, j, l` the two orders cancel. When `l = j ≠ i` the left side is
  `(C_i C_j)² = −1` and the right side is `−C_j C_j = 1`, so in a general ring the swapped
  identity holds there exactly when `−1 = 1` (in `𝔽₂` take `C_0 = C_1 = 1`). For the spinor
  endomorphisms the two signs differ: when `l = j ≠ i` the pair contributes `(C_i C_j)² = −1`
  to the trace. In a real algebra, for `a ≠ b` the infinitesimal rotation `½ C_a C_b` has
  commutator `C_b` with `C_a`, `−C_a` with `C_b`, and `0` with every `C_j`
  with `j ∉ {a, b}` (`rotation_commutator_left`, `_right`, `_other`).
* Four distinct indices. Skew symmetry in the first pair, pair symmetry and one instance of the
  first Bianchi identity give `R₁₂₃₄ − R₁₃₂₄ + R₁₄₂₃ = 0` (`bianchi_partition_sum`, indices
  shifted to `0, 1, 2, 3`).
* The scalar trace. For a symmetric array `K`, `½ ∑_{i<j} K_ij = ¼ ∑_{i≠j} K_ij`
  (`half_sum_Ioi_eq_quarter_sum_ne`); with `K_ij = −R_ijij` this is `½ ∑_{i<j}(−R_ijij) = ¼ s`.
* Cauchy–Schwarz. `Re⟨Aψ, ψ⟩ ≥ −‖A‖ ‖ψ‖²` for a bounded operator `A`
  (`neg_opNorm_mul_sq_le_re_inner`).
* The maximum step (`maximum_inequality_of_identity`, `le_neg_add_of_maximum`,
  `le_max_neg_add_of_maximum`, `eq_zero_of_nonneg_scalar`) and its assembly
  `norm_sq_le_of_maximum`: if `½Δ = G + ¼ s ‖ψ‖² + ¼ ‖ψ‖⁴ + ½ Re⟨Aψ, ψ⟩` with `G ≥ 0` and
  `Δ ≤ 0`, then `‖ψ‖² ≤ max(−s, 0) + 2‖A‖`.
* The flat torus average. The derivative of a `1`-periodic function has integral zero over a
  period (`integral_deriv_eq_zero_of_periodic`).

The quadratic map `q`, its eigenvalues and `ρ(q(ψ))ψ = ½|ψ|²ψ` are treated in the separate module
`RicciFlow.Gauge.SeibergWittenQuadratic`; this file does not import or repeat them.
-/

namespace RicciFlow.Gauge.SeibergWittenMaximumBound

/-! ### Clifford pairs -/

section Clifford

variable {R ι : Type*} [Ring R]

/-- Two Clifford pairs sharing their first index. Let `C i` be the Clifford multiplications by
an orthonormal frame, so that `C i * C i = −1` and distinct `C i` anticommute. If `i ≠ j`, then
`(C_i C_j)(C_i C_l) = C_j C_l` for every `l`: moving the second `C_i` past `C_j` costs a sign,
and `C_i C_i = −1` cancels it. -/
theorem cliffordPair_mul_shared (C : ι → R) (hsq : ∀ i, C i * C i = -1)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {i j : ι} (hij : i ≠ j) (l : ι) :
    C i * C j * (C i * C l) = C j * C l := by
  calc C i * C j * (C i * C l) = C i * (C j * C i) * C l := by noncomm_ring
    _ = C i * (-(C i * C j)) * C l := by rw [hanti j i hij.symm]
    _ = -(C i * C i) * C j * C l := by noncomm_ring
    _ = C j * C l := by rw [hsq i]; noncomm_ring

/-- The same two pairs in the opposite order. If `i ≠ l` and `j ≠ l`, then
`(C_i C_l)(C_i C_j) = C_l C_j = −C_j C_l`; with `cliffordPair_mul_shared` this shows that the
two orders of pairs sharing exactly one index cancel. -/
theorem cliffordPair_mul_shared_swap (C : ι → R) (hsq : ∀ i, C i * C i = -1)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {i j l : ι} (hil : i ≠ l) (hjl : j ≠ l) :
    C i * C l * (C i * C j) = -(C j * C l) := by
  rw [cliffordPair_mul_shared C hsq hanti hil j, hanti l j hjl.symm]

/-- The square of a Clifford pair. If `i ≠ j`, then `(C_i C_j)² = −1`. This is the minus sign of
the surviving trace in the Weitzenböck formula. -/
theorem cliffordPair_mul_self (C : ι → R) (hsq : ∀ i, C i * C i = -1)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {i j : ι} (hij : i ≠ j) :
    C i * C j * (C i * C j) = -1 := by
  rw [cliffordPair_mul_shared C hsq hanti hij j, hsq j]

variable [Algebra ℝ R]

/-- The infinitesimal rotation `C_a C_b / 2` (rotating `e_a` towards `e_b`) has commutator `C_b`
with `C_a` when `a ≠ b`. -/
theorem rotation_commutator_left (C : ι → R) (hsq : ∀ i, C i * C i = -1)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {a b : ι} (hab : a ≠ b) :
    (1 / 2 : ℝ) • (C a * C b) * C a - C a * ((1 / 2 : ℝ) • (C a * C b)) = C b := by
  have h1 : C a * C b * C a = C b := by
    calc C a * C b * C a = C a * (C b * C a) := mul_assoc _ _ _
      _ = C a * (-(C a * C b)) := by rw [hanti b a hab.symm]
      _ = -(C a * C a) * C b := by noncomm_ring
      _ = C b := by rw [hsq a]; noncomm_ring
  have h2 : C a * (C a * C b) = -C b := by rw [← mul_assoc, hsq a, neg_one_mul]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, h2, sub_neg_eq_add, ← two_smul ℝ (C b),
    smul_smul]
  norm_num

/-- The infinitesimal rotation `C_a C_b / 2` has commutator `−C_a` with `C_b` when `a ≠ b`. -/
theorem rotation_commutator_right (C : ι → R) (hsq : ∀ i, C i * C i = -1)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {a b : ι} (hab : a ≠ b) :
    (1 / 2 : ℝ) • (C a * C b) * C b - C b * ((1 / 2 : ℝ) • (C a * C b)) = -C a := by
  have h1 : C a * C b * C b = -C a := by rw [mul_assoc, hsq b, mul_neg_one]
  have h2 : C b * (C a * C b) = C a := by
    rw [← mul_assoc, hanti b a hab.symm, neg_mul, mul_assoc, hsq b, mul_neg_one, neg_neg]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, h2, sub_eq_add_neg, ← neg_add,
    ← two_smul ℝ (C a), smul_neg, smul_smul]
  norm_num

/-- The infinitesimal rotation `C_a C_b / 2` commutes with every `C_j` with `j ∉ {a, b}`: `C_j`
anticommutes with both factors. Only anticommutation is used here. -/
theorem rotation_commutator_other (C : ι → R)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {a b j : ι} (hja : j ≠ a) (hjb : j ≠ b) :
    (1 / 2 : ℝ) • (C a * C b) * C j - C j * ((1 / 2 : ℝ) • (C a * C b)) = 0 := by
  have h : C a * C b * C j = C j * (C a * C b) := by
    calc C a * C b * C j = C a * (C b * C j) := mul_assoc _ _ _
      _ = C a * (-(C j * C b)) := by rw [hanti b j hjb.symm]
      _ = -(C a * C j) * C b := by noncomm_ring
      _ = C j * C a * C b := by rw [hanti a j hja.symm, neg_neg]
      _ = C j * (C a * C b) := mul_assoc _ _ _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, sub_self, smul_zero]

end Clifford

/-! ### Four distinct indices and the scalar trace -/

/-- The coefficient of `C₁C₂C₃C₄` in the Riemannian part of the Dirac square vanishes. Here
`R i j a b = ⟨R(e_i, e_j)e_a, e_b⟩` on `Fin 4` (the page's indices `1, 2, 3, 4` are `0, 1, 2, 3`).
Skew symmetry in the first pair turns `−R₀₂₁₃` into `R₂₀₁₃`, pair symmetry turns `R₀₃₁₂` into
`R₁₂₀₃`, and the first Bianchi identity `R₀₁₂₃ + R₂₀₁₃ + R₁₂₀₃ = 0` (cyclic in the first three
indices) finishes. -/
theorem bianchi_partition_sum (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hskew : ∀ i j a b, R i j a b = -R j i a b) (hpair : ∀ i j a b, R i j a b = R a b i j)
    (hbianchi : R 0 1 2 3 + R 2 0 1 3 + R 1 2 0 3 = 0) :
    R 0 1 2 3 - R 0 2 1 3 + R 0 3 1 2 = 0 := by
  linarith [hskew 2 0 1 3, hpair 1 2 0 3]

/-- The scalar trace counts each plane twice. For a symmetric array `K` on `Fin n`,
`½ ∑_{i<j} K_ij = ¼ ∑_{i≠j} K_ij`. With `K_ij = −R_ijij` (the sectional curvature of the plane
`e_i ∧ e_j` in this sign convention) the right side is `¼ s`, where `s = ∑_{i≠j} K_ij` is the
scalar curvature; this identification of `s` is not proved here. -/
theorem half_sum_Ioi_eq_quarter_sum_ne {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    (1 / 2 : ℝ) * (∑ i, ∑ j ∈ Finset.Ioi i, K i j) =
      (1 / 4 : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, K i j) := by
  have hsplit : ∀ i, ∑ j ∈ Finset.univ.erase i, K i j =
      (∑ j ∈ Finset.Ioi i, K i j) + ∑ j ∈ Finset.Iio i, K i j := by
    intro i
    have hset : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') (fun h => h.ne)⟩
    rw [hset, Finset.sum_union (Finset.disjoint_left.2 fun j h1 h2 =>
      lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2))]
  have hcomm : (∑ i, ∑ j ∈ Finset.Iio i, K i j) = ∑ i, ∑ j ∈ Finset.Ioi i, K i j := by
    calc (∑ i, ∑ j ∈ Finset.Iio i, K i j) = ∑ j, ∑ i ∈ Finset.Ioi j, K i j :=
          Finset.sum_comm' (fun x y => by simp)
      _ = ∑ i, ∑ j ∈ Finset.Ioi i, K i j :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hK i j
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hcomm]
  ring

/-! ### The maximum estimate -/

section Maximum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Cauchy–Schwarz for the perturbation term. For a bounded operator `A` (in the application
`A = ρ(η(p))`, with operator norm `a_p`), `Re⟨Aψ, ψ⟩ ≥ −‖A‖ ‖ψ‖²`. -/
theorem neg_opNorm_mul_sq_le_re_inner (A : E →L[𝕜] E) (ψ : E) :
    -(‖A‖ * ‖ψ‖ ^ 2) ≤ RCLike.re (inner 𝕜 (A ψ) ψ) := by
  have h1 := RCLike.abs_re_le_norm (inner 𝕜 (A ψ) ψ)
  have h2 := norm_inner_le_norm (𝕜 := 𝕜) (A ψ) ψ
  have h3 := mul_le_mul_of_nonneg_right (A.le_opNorm ψ) (norm_nonneg ψ)
  have h4 := neg_abs_le (RCLike.re (inner 𝕜 (A ψ) ψ))
  rw [sq, ← mul_assoc]
  linarith

/-- From the norm identity to the inequality at a maximum. Suppose
`½Δ = G + ¼ s u + ¼ u² + ½ P` with gradient term `G ≥ 0`, Laplacian value `Δ ≤ 0` (the second
derivative test at a maximum) and perturbation term `P ≥ −a u` (Cauchy–Schwarz). Dropping `G`
gives `¼ s u + ¼ u² − ½ a u ≤ 0`. -/
theorem maximum_inequality_of_identity {s a u P G Δ : ℝ} (hP : -(a * u) ≤ P) (hG : 0 ≤ G)
    (hΔ : Δ ≤ 0) (hid : (1 / 2) * Δ = G + (1 / 4) * s * u + (1 / 4) * u ^ 2 + (1 / 2) * P) :
    (1 / 4) * s * u + (1 / 4) * u ^ 2 - (1 / 2) * a * u ≤ 0 := by
  linarith

/-- The one-point bound. If `m > 0` and `¼ s m + ¼ m² − ½ a m ≤ 0`, dividing by `m / 4` gives
`m ≤ −s + 2a`. The positive sign of the quartic term `¼ m²` is what bounds `m`. -/
theorem le_neg_add_of_maximum {s a m : ℝ} (hm : 0 < m)
    (h : (1 / 4) * s * m + (1 / 4) * m ^ 2 - (1 / 2) * a * m ≤ 0) : m ≤ -s + 2 * a := by
  by_contra hc
  have hc' : 0 < s + m - 2 * a := by linarith [not_le.mp hc]
  nlinarith [mul_pos hm hc']

/-- The one-point bound in the form that also covers `m = 0`. With `s₋ = max (−s) 0` and `a ≥ 0`,
`m ≥ 0` and `¼ s m + ¼ m² − ½ a m ≤ 0` give `m ≤ s₋ + 2a`. Bounding `s₋(p) ≤ ‖s₋‖_∞` and
`a_p ≤ ‖ρ(η)‖_{∞,op}` then gives the page's uniform bound (that last step is not proved here). -/
theorem le_max_neg_add_of_maximum {s a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h : (1 / 4) * s * m + (1 / 4) * m ^ 2 - (1 / 2) * a * m ≤ 0) :
    m ≤ max (-s) 0 + 2 * a := by
  rcases hm.eq_or_lt with h0 | hpos
  · rw [← h0]
    linarith [le_max_right (-s) 0]
  · linarith [le_neg_add_of_maximum hpos h, le_max_left (-s) 0]

/-- The sign test with nonnegative scalar curvature and no perturbation (`a = 0`): if `s ≥ 0`,
`m ≥ 0` and `¼ s m + ¼ m² ≤ 0`, then `m = 0`, so the spinor vanishes. -/
theorem eq_zero_of_nonneg_scalar {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (h : (1 / 4) * s * m + (1 / 4) * m ^ 2 ≤ 0) : m = 0 := by
  have hsq : m ^ 2 ≤ 0 := by linarith [mul_nonneg hs hm]
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg m))

/-- The pointwise spinor bound at a maximum, assembled. Let `ψ` be the value of the spinor at a
point `p` where `u = ‖ψ‖²` is largest, `A = ρ(η(p))`, `s = s(p)`, `G = |∇_A ψ|²(p) ≥ 0` and
`Δ = Δu(p) ≤ 0`. If the norm identity `½Δ = G + ¼ s u + ¼ u² + ½ Re⟨Aψ, ψ⟩` holds at `p`, then
`‖ψ‖² ≤ max(−s, 0) + 2‖A‖`. The identity, the second derivative test and the choice of `p` are
hypotheses here, not proved here. -/
theorem norm_sq_le_of_maximum (A : E →L[𝕜] E) (ψ : E) {s G Δ : ℝ} (hG : 0 ≤ G) (hΔ : Δ ≤ 0)
    (hid : (1 / 2) * Δ = G + (1 / 4) * s * ‖ψ‖ ^ 2 + (1 / 4) * (‖ψ‖ ^ 2) ^ 2 +
      (1 / 2) * RCLike.re (inner 𝕜 (A ψ) ψ)) :
    ‖ψ‖ ^ 2 ≤ max (-s) 0 + 2 * ‖A‖ := by
  have h := maximum_inequality_of_identity (neg_opNorm_mul_sq_le_re_inner A ψ) hG hΔ hid
  exact le_max_neg_add_of_maximum (norm_nonneg A) (by positivity) h

end Maximum

/-! ### The average on the flat torus -/

/-- Each derivative of a periodic function has mean zero. If `f` has derivative `f'` everywhere,
`f'` is integrable on `[0, 1]` and `f (x + 1) = f x`, then `∫₀¹ f' = f 1 − f 0 = 0`. Applied in
each coordinate of the unit cube (by Fubini, not proved here) this is the page's cancellation on
opposite faces. -/
theorem integral_deriv_eq_zero_of_periodic {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' MeasureTheory.volume 0 1) (hper : Function.Periodic f 1) :
    ∫ x in (0 : ℝ)..1, f' x = 0 := by
  have h1 : f 1 = f 0 := by simpa using hper 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) hint, h1, sub_self]

end RicciFlow.Gauge.SeibergWittenMaximumBound
