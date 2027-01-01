/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block

/-! # The theta series of a positive definite integral lattice

Let `M` be an `n × n` integer matrix and let `xᵀMx` (written `x ⬝ᵥ M *ᵥ x`) be the integral
quadratic form on the lattice `ℤⁿ`; call `xᵀMx` the *norm* of `x`. The form is *positive definite*
when `xᵀMx > 0` for every nonzero `x ∈ ℤⁿ`. Its *theta series* is
`θ_M(τ) = ∑_{x ∈ ℤⁿ} exp(πi τ · xᵀMx) = ∑_{x ∈ ℤⁿ} q^{xᵀMx}`, with nome `q = exp(πiτ)`, on the upper
half-plane `Im τ > 0`. This is the normalization of Mathlib's `jacobiTheta`.

For `M` positive definite this file proves:

* finitely many lattice vectors have norm at most `k` (`finite_setOf_le`);
* the series converges absolutely for `Im τ > 0` (`summable_norm_term`), uniformly on each
  half-plane `Im τ ≥ t > 0` (`tendstoUniformlyOn_theta`), and `θ_M` is holomorphic on the upper
  half-plane (`differentiableOn_theta`);
* `θ_M(τ + 2) = θ_M(τ)` (`theta_add_two`, valid for every integer `M`);
* `θ_M(τ) = ∑_{k ≥ 0} r_M(k) qᵏ` with `r_M(k) = #{x : xᵀMx = k}` (`hasSum_qExpansion`), so
  `(θ_M(τ) - 1)/q → r_M(1)` (`tendsto_theta_sub_one_div`) and `θ_M(τ) → 1`
  (`tendsto_theta`) as `Im τ → ∞`, uniformly in `Re τ`;
* `θ_I = θⁿ` for the standard lattice, `θ = jacobiTheta` (`theta_one`), and
  `θ_{M ⊕ N} = θ_M θ_N` for an orthogonal sum (`theta_fromBlocks`);
* the series `∑_x |exp(πi τ (x+b)ᵀM(x+b))|` over a translate `ℤⁿ + b` converges
  (`summable_norm_translate`).

The key estimate is coercivity (`exists_pos_mul_sum_sq_le`): there is `c > 0` with
`yᵀMy ≥ c ∑ yᵢ²` for all real `y`. Definiteness on `ℤⁿ` passes to `ℝⁿ` as semidefiniteness by
approximation with scaled lattice points; the determinant of `M + Mᵀ` is nonzero because a nonzero
integer kernel vector would have norm `0`; a semidefinite matrix with nonzero determinant is
definite; compactness of the unit sphere then gives `c`. The theta series is then dominated by a
product of one-variable Gaussians.

Source: Differential Geometry Stacks Project, gauge theory, `gauge-theory/donaldson/elkies.html`
(anchors `#series`, `#convergence` and `#ratio`), the theta-series input to Elkies'
characterization of the standard lattice.
-/

open Matrix Complex Filter Topology Real

namespace RicciFlow.Gauge.LatticeTheta

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The theta series of the integral quadratic form `x ↦ xᵀMx` on `ℤⁿ`:
`θ_M(τ) = ∑_{x ∈ ℤⁿ} exp(πi τ · xᵀMx)`, written in Mathlib's normalization `exp(π · i · Q · τ)`.
With the nome `q = exp(πiτ)` this is `∑_x q^{xᵀMx}`. It is a Mathlib `tsum`: when `M` is positive
definite and `Im τ > 0` the series converges absolutely (`summable_norm_term`); otherwise the
value may be the junk value `0`. -/
noncomputable def theta (M : Matrix ι ι ℤ) (τ : ℂ) : ℂ :=
  ∑' x : ι → ℤ, cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ)

/-- Symmetrizing a matrix doubles its quadratic form: `yᵀ(A + Aᵀ)y = 2 yᵀAy`, because
`yᵀAᵀy = (Ay)ᵀy = yᵀAy`. No symmetry of `A` is assumed. -/
theorem dotProduct_add_transpose_mulVec {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (y : ι → R) : y ⬝ᵥ (A + Aᵀ) *ᵥ y = 2 * (y ⬝ᵥ A *ᵥ y) := by
  rw [add_mulVec, dotProduct_add, dotProduct_mulVec y Aᵀ, vecMul_transpose, dotProduct_comm]
  ring

/-- The integer value `xᵀMx` of the form, cast to `ℝ`, is the real quadratic form of the real
matrix `M` evaluated at the real vector with the same integer coordinates. -/
theorem intCast_dotProduct_mulVec (M : Matrix ι ι ℤ) (x : ι → ℤ) :
    ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ) =
      (fun i => (x i : ℝ)) ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) := by
  simp [dotProduct, mulVec]

/-- Approximation by grid points: `⌊(k+1)y⌋ / (k+1) → y` as `k → ∞`, since the error lies in
`(-1/(k+1), 0]`. -/
theorem tendsto_floor_div (y : ℝ) :
    Tendsto (fun k : ℕ => (⌊((k : ℝ) + 1) * y⌋ : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 y) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hlow : ∀ k : ℕ, y - 1 / ((k : ℝ) + 1) ≤ (⌊((k : ℝ) + 1) * y⌋ : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have e : y - 1 / ((k : ℝ) + 1) = (((k : ℝ) + 1) * y - 1) / ((k : ℝ) + 1) := by
      field_simp
    rw [e]
    gcongr
    have := Int.lt_floor_add_one (((k : ℝ) + 1) * y)
    linarith
  have hup : ∀ k : ℕ, (⌊((k : ℝ) + 1) * y⌋ : ℝ) / ((k : ℝ) + 1) ≤ y := by
    intro k
    rw [div_le_iff₀ (hpos k)]
    have := Int.floor_le (((k : ℝ) + 1) * y)
    linarith
  have h0 : Tendsto (fun k : ℕ => y - 1 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlow hup

/-- If an integer matrix `S` has `xᵀSx > 0` for every nonzero integer vector `x`, then the real form
`yᵀSy` is nonnegative on all of `ℝⁿ`. The grid points `⌊(k+1)y⌋/(k+1)` have values
`(k+1)⁻² · (integer value) ≥ 0`, they converge to `y`, and the real form is continuous. -/
theorem real_quad_nonneg (S : Matrix ι ι ℤ) (hS : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x)
    (y : ι → ℝ) : 0 ≤ y ⬝ᵥ S.map (Int.cast : ℤ → ℝ) *ᵥ y := by
  set A := S.map (Int.cast : ℤ → ℝ)
  have hcont : Continuous fun v : ι → ℝ => v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, mulVec]; fun_prop
  let z : ℕ → ι → ℝ := fun k i => (⌊((k : ℝ) + 1) * y i⌋ : ℝ) / ((k : ℝ) + 1)
  have hz : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i => tendsto_floor_div (y i)
  refine ge_of_tendsto' ((hcont.tendsto y).comp hz) fun k => ?_
  let x : ι → ℤ := fun i => ⌊((k : ℝ) + 1) * y i⌋
  have hx : z k = ((k : ℝ) + 1)⁻¹ • fun i => (x i : ℝ) := by
    ext i; simp [z, x, div_eq_inv_mul]
  have hQ : 0 ≤ ((x ⬝ᵥ S *ᵥ x : ℤ) : ℝ) := by
    rcases eq_or_ne x 0 with h | h
    · simp [h]
    · exact_mod_cast (hS x h).le
  rw [intCast_dotProduct_mulVec] at hQ
  have hc : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
  simp only [Function.comp_apply, hx, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  exact mul_nonneg hc (mul_nonneg hc hQ)

/-- **Coercivity.** If `xᵀMx > 0` for every nonzero `x ∈ ℤⁿ`, then there is `c > 0` with
`c (y₁² + ⋯ + yₙ²) ≤ yᵀMy` for every real vector `y`.

Proof. Put `S = M + Mᵀ`, an integer symmetric matrix with `xᵀSx = 2xᵀMx`. The real form of `S` is
nonnegative (`real_quad_nonneg`). The determinant of `S` is nonzero: otherwise some nonzero integer
vector `v` has `Sv = 0`, so `vᵀSv = 0`, against definiteness. A positive semidefinite real matrix
with nonzero determinant is positive definite. Hence the continuous form `yᵀSy` has a positive
minimum `c₀` on the compact unit sphere of the sup norm, and by homogeneity
`yᵀSy ≥ c₀‖y‖²_∞ ≥ (c₀/n) ∑ yᵢ²`. Halving gives the bound for `M`. -/
theorem exists_pos_mul_sum_sq_le (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ι → ℝ, c * ∑ i, y i ^ 2 ≤ y ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ y := by
  classical
  set S : Matrix ι ι ℤ := M + Mᵀ with hSdef
  have hS : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x := fun x hx => by
    rw [hSdef, dotProduct_add_transpose_mulVec]
    have := hM x hx
    omega
  set A : Matrix ι ι ℝ := S.map (Int.cast : ℤ → ℝ) with hAdef
  have hAM : ∀ y : ι → ℝ, y ⬝ᵥ A *ᵥ y = 2 * (y ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ y) := by
    intro y
    rw [hAdef, hSdef, Matrix.map_add _ (fun a b => Int.cast_add a b), Matrix.transpose_map,
      dotProduct_add_transpose_mulVec]
  have hdet : S.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have := hS v hv
    rw [hSv, dotProduct_zero] at this
    exact lt_irrefl 0 this
  have hsymm : Aᵀ = A := by
    rw [hAdef, ← Matrix.transpose_map, hSdef, transpose_add, transpose_transpose, add_comm]
  have hherm : A.IsHermitian := by
    change Aᴴ = A
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  have hpsd : A.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hherm, fun y => by simpa using real_quad_nonneg S hS y⟩
  have hpd : A.PosDef := by
    rw [hpsd.posDef_iff_det_ne_zero]
    have h1 : ((S.det : ℤ) : ℝ) = A.det := by
      simpa [A] using RingHom.map_det (Int.castRingHom ℝ) S
    rw [← h1]
    exact_mod_cast hdet
  have hpos : ∀ y : ι → ℝ, y ≠ 0 → 0 < y ⬝ᵥ A *ᵥ y := fun y hy => by
    simpa using (posDef_iff_dotProduct_mulVec.mp hpd).2 hy
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun y => by simp [dotProduct]⟩
  have hcont : Continuous fun v : ι → ℝ => v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, mulVec]; fun_prop
  have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hne hcont.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hc0 : 0 < u ⬝ᵥ A *ᵥ u := hpos u hu0
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨(u ⬝ᵥ A *ᵥ u) / (2 * Fintype.card ι), by positivity, fun y => ?_⟩
  have hsum : ∑ i, y i ^ 2 ≤ Fintype.card ι * ‖y‖ ^ 2 := by
    calc ∑ i, y i ^ 2 ≤ ∑ _i : ι, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hQ : (u ⬝ᵥ A *ᵥ u) * ‖y‖ ^ 2 ≤ y ⬝ᵥ A *ᵥ y := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := isMinOn_iff.mp hmin _ hmem
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
    have e : ‖y‖⁻¹ * (‖y‖⁻¹ * (y ⬝ᵥ A *ᵥ y)) = (y ⬝ᵥ A *ᵥ y) / ‖y‖ ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at h1
    exact h1
  rw [hAM y] at hQ
  calc (u ⬝ᵥ A *ᵥ u) / (2 * Fintype.card ι) * ∑ i, y i ^ 2
      ≤ (u ⬝ᵥ A *ᵥ u) / (2 * Fintype.card ι) * (Fintype.card ι * ‖y‖ ^ 2) := by gcongr
    _ = (u ⬝ᵥ A *ᵥ u) * ‖y‖ ^ 2 / 2 := by field_simp
    _ ≤ _ := by linarith

/-- A product of summable nonnegative sequences is summable over `ℤ^ι`: every finite partial sum
of `x ↦ ∏ᵢ fᵢ(xᵢ)` is bounded by a sum over a box, which factors as `∏ᵢ ∑ⱼ fᵢ(j) ≤ ∏ᵢ ∑' fᵢ`. -/
theorem summable_prod_of_nonneg {f : ι → ℤ → ℝ} (h0 : ∀ i n, 0 ≤ f i n)
    (hf : ∀ i, Summable (f i)) : Summable fun x : ι → ℤ => ∏ i, f i (x i) := by
  classical
  refine summable_of_sum_le (c := ∏ i, ∑' n, f i n)
    (fun x => Finset.prod_nonneg fun i _ => h0 i (x i)) fun u => ?_
  let t : ι → Finset ℤ := fun i => u.image (fun x => x i)
  calc ∑ x ∈ u, ∏ i, f i (x i) ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, f i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx)
          (fun x _ _ => Finset.prod_nonneg fun i _ => h0 i (x i))
    _ = ∏ i, ∑ n ∈ t i, f i n := (Finset.prod_univ_sum t f).symm
    _ ≤ ∏ i, ∑' n, f i n := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => h0 i n)
          fun i _ => Summable.sum_le_tsum _ (fun n _ => h0 i n) (hf i)

/-- For absolutely summable complex sequences `fᵢ`, the series `∑_{x ∈ ℤ^ι} ∏ᵢ fᵢ(xᵢ)` converges
(absolutely) to `∏ᵢ ∑_{n ∈ ℤ} fᵢ(n)`. The sums over the boxes `sⁱ` are the products of the
partial sums, and the boxes exhaust `ℤ^ι`. -/
theorem hasSum_prod {f : ι → ℤ → ℂ} (hf : ∀ i, Summable fun n => ‖f i n‖) :
    HasSum (fun x : ι → ℤ => ∏ i, f i (x i)) (∏ i, ∑' n, f i n) := by
  classical
  have hs : Summable fun x : ι → ℤ => ∏ i, f i (x i) := by
    refine Summable.of_norm ?_
    simp only [norm_prod]
    exact summable_prod_of_nonneg (f := fun i n => ‖f i n‖) (fun i n => norm_nonneg _) hf
  have hT : Tendsto (fun s : Finset ℤ => Fintype.piFinset fun _ : ι => s) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun u => ⟨Finset.univ.biUnion fun i => u.image (· i),
      fun s hs x hx => Fintype.mem_piFinset.mpr fun i => hs ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩
  have h1 := hs.hasSum.comp hT
  have h2 : Tendsto (fun s : Finset ℤ => ∏ i, ∑ n ∈ s, f i n) atTop
      (𝓝 (∏ i, ∑' n, f i n)) := tendsto_finsetProd _ fun i _ => ((hf i).of_norm).hasSum
  have h3 : (fun s : Finset ℤ => ∏ i, ∑ n ∈ s, f i n) =
      (fun s : Finset ℤ => ∑ x ∈ Fintype.piFinset fun _ : ι => s, ∏ i, f i (x i)) :=
    funext fun s => Finset.prod_univ_sum _ _
  rw [h3] at h2
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

/-- The shifted Gaussian `n ↦ exp(-a (n + β)²)` is summable over `ℤ` when `a > 0`. It is a constant
multiple of the norm of Mathlib's term `jacobiTheta₂_term n z τ` with `Im τ = a/π` and
`Im z = aβ/π`. -/
theorem summable_exp_neg_mul_sq_add {a : ℝ} (ha : 0 < a) (β : ℝ) :
    Summable fun n : ℤ => rexp (-a * ((n : ℝ) + β) ^ 2) := by
  have h := ((summable_jacobiTheta₂_term_iff ((a * β / π : ℝ) * I) ((a / π : ℝ) * I)).mpr
    (by rw [show (((a / π : ℝ) : ℂ) * I).im = a / π by simp]; positivity)).norm
  refine (h.mul_left (rexp (-a * β ^ 2))).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  field_simp
  ring

/-- Gaussian majorant for a translated lattice. If `M` is positive definite on `ℤⁿ`
(hypothesis `hM`) and `a > 0`, then `x ↦ exp(-a · (x+b)ᵀM(x+b))` is summable over `x ∈ ℤⁿ`
for every real shift `b`. Coercivity (`exists_pos_mul_sum_sq_le`, which uses `hM`) bounds the
term by `∏ᵢ exp(-ac (xᵢ + bᵢ)²)`, a product of summable one-variable Gaussians. -/
theorem summable_exp_neg_quad_add (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) {a : ℝ} (ha : 0 < a) (b : ι → ℝ) :
    Summable fun x : ι → ℤ => rexp (-a * ((fun i => (x i : ℝ) + b i) ⬝ᵥ
      M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ) + b i))) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_sum_sq_le M hM
  have hprod : Summable fun x : ι → ℤ => ∏ i, rexp (-(a * c) * ((x i : ℝ) + b i) ^ 2) :=
    summable_prod_of_nonneg (f := fun i n => rexp (-(a * c) * ((n : ℝ) + b i) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) fun i => summable_exp_neg_mul_sq_add (by positivity) (b i)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) hprod
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h := hle (fun i => (x i : ℝ) + b i)
  calc -a * ((fun i => (x i : ℝ) + b i) ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun i => (x i : ℝ) + b i))
      ≤ -a * (c * ∑ i, ((x i : ℝ) + b i) ^ 2) := mul_le_mul_of_nonpos_left h (by linarith)
    _ = ∑ i, -(a * c) * ((x i : ℝ) + b i) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Gaussian majorant on the lattice itself: for `M` positive definite on `ℤⁿ` (hypothesis `hM`) and
`a > 0`, the series `∑_{x ∈ ℤⁿ} exp(-a · xᵀMx)` converges. This is the case `b = 0` of
`summable_exp_neg_quad_add`. -/
theorem summable_exp_neg_quad (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) {a : ℝ} (ha : 0 < a) :
    Summable fun x : ι → ℤ => rexp (-a * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ)) := by
  simpa only [Pi.zero_apply, add_zero, ← intCast_dotProduct_mulVec] using
    summable_exp_neg_quad_add M hM ha 0

/-- For `M` positive definite on `ℤⁿ` the norm `xᵀMx` of every lattice vector is nonnegative; it is
`0` at `x = 0` and positive elsewhere by `hM`. -/
theorem quad_nonneg (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (x : ι → ℤ) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (hM x h).le

/-- **Finitely many vectors of bounded norm.** If `M` is positive definite on `ℤⁿ`
(hypothesis `hM`), then for every integer `k` only finitely many `x ∈ ℤⁿ` have `xᵀMx ≤ k`.
Coercivity gives `c xᵢ² ≤ xᵀMx ≤ k`, so `|xᵢ| ≤ xᵢ² ≤ ⌈k/c⌉` and `x` lies in a finite box. -/
theorem finite_setOf_le (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (k : ℤ) : {x : ι → ℤ | x ⬝ᵥ M *ᵥ x ≤ k}.Finite := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_sum_sq_le M hM
  set B : ℤ := ⌈(k : ℝ) / c⌉
  refine (Set.Finite.pi (t := fun _ : ι => Set.Icc (-B) B) fun _ => Set.finite_Icc _ _).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have h1 := hle (fun i => (x i : ℝ))
  rw [← intCast_dotProduct_mulVec] at h1
  have h2 : ((x i : ℝ)) ^ 2 ≤ ∑ j, ((x j : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((x j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hk : ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ) ≤ k := by exact_mod_cast hx
  have h3 : ((x i : ℝ)) ^ 2 ≤ k / c := by
    rw [le_div_iff₀ hc]
    nlinarith
  have h5 : ((x i : ℝ)) ^ 2 ≤ (B : ℝ) := h3.trans (Int.le_ceil _)
  have h6 : (x i) ^ 2 ≤ B := by exact_mod_cast h5
  have := Int.le_self_sq (x i)
  have := Int.le_self_sq (-x i)
  constructor <;> nlinarith

/-- The modulus of `exp(πi r τ)` for real `r` is `exp(-π r Im τ)`. -/
theorem norm_exp_real (r : ℝ) (τ : ℂ) :
    ‖cexp (π * I * (r : ℂ) * τ)‖ = rexp (-(π * τ.im) * r) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]
  ring

/-- The modulus of a term of the theta series: `|exp(πi τ xᵀMx)| = exp(-π Im τ · xᵀMx)`. -/
theorem norm_term (M : Matrix ι ι ℤ) (x : ι → ℤ) (τ : ℂ) :
    ‖cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ)‖ =
      rexp (-(π * τ.im) * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ)) := by
  rw [← norm_exp_real, Complex.ofReal_intCast]

/-- Uniform bound on a half-plane: if `M` is positive definite (`hM`, used only for `xᵀMx ≥ 0`) and
`t ≤ Im τ`, then `|exp(πi τ xᵀMx)| ≤ exp(-π t · xᵀMx)`. -/
theorem norm_term_le (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (x : ι → ℤ) {t : ℝ} {τ : ℂ} (hτ : t ≤ τ.im) :
    ‖cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ)‖ ≤
      rexp (-(π * t) * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ)) := by
  rw [norm_term]
  apply Real.exp_le_exp.mpr
  have hQ : (0 : ℝ) ≤ ((x ⬝ᵥ M *ᵥ x : ℤ) : ℝ) := by exact_mod_cast quad_nonneg M hM x
  have : π * t ≤ π * τ.im := mul_le_mul_of_nonneg_left hτ pi_pos.le
  nlinarith

/-- **Absolute convergence.** If `M` is positive definite on `ℤⁿ` (hypothesis `hM`) and `Im τ > 0`,
then `∑_{x ∈ ℤⁿ} |exp(πi τ xᵀMx)|` converges. The terms equal `exp(-π Im τ · xᵀMx)`, which is
summable by `summable_exp_neg_quad` with `a = π Im τ > 0`. -/
theorem summable_norm_term (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun x : ι → ℤ => ‖cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ)‖ :=
  (summable_exp_neg_quad M hM (a := π * τ.im) (by positivity)).congr fun x =>
    (norm_term M x τ).symm

/-- **Locally uniform convergence.** If `M` is positive definite on `ℤⁿ` (hypothesis `hM`) and
`t > 0`, then the finite partial sums of the theta series converge to `θ_M` uniformly on the
half-plane `Im τ ≥ t`. The Weierstrass majorant is `exp(-π t · xᵀMx)` (`norm_term_le`), which is
summable by `summable_exp_neg_quad` with `a = πt > 0`. -/
theorem tendstoUniformlyOn_theta (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (t : ℝ) (ht : 0 < t) :
    TendstoUniformlyOn
      (fun (s : Finset (ι → ℤ)) (τ : ℂ) => ∑ x ∈ s, cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ))
      (theta M) atTop {τ : ℂ | t ≤ τ.im} :=
  tendstoUniformlyOn_tsum (summable_exp_neg_quad M hM (mul_pos pi_pos ht))
    fun x _ hτ => norm_term_le M hM x hτ

/-- **Holomorphy.** For `M` positive definite on `ℤⁿ` (hypothesis `hM`) the theta series `θ_M` is
complex differentiable on the upper half-plane. Near `τ₀` we use the open half-plane
`Im τ > Im τ₀ / 2`, on which the entire terms have the summable majorant of `norm_term_le`;
a locally uniform limit of holomorphic functions is holomorphic. -/
theorem differentiableOn_theta (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    DifferentiableOn ℂ (theta M) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ (theta M) {w : ℂ | τ.im / 2 < w.im} :=
    differentiableOn_tsum_of_summable_norm
      (F := fun x w => cexp (π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * w))
      (summable_exp_neg_quad M hM (a := π * (τ.im / 2)) (by positivity))
      (fun x => (by fun_prop : Differentiable ℂ _).differentiableOn) hU
      (fun x w hw => norm_term_le M hM x (le_of_lt hw))
  exact (hd.differentiableAt (hU.mem_nhds (show τ.im / 2 < τ.im by linarith)))
    |>.differentiableWithinAt

/-- **Periodicity.** `θ_M(τ + 2) = θ_M(τ)` for every integer matrix `M` and every `τ`, with no
hypothesis: each term changes by the factor `exp(2πi · xᵀMx) = 1` because `xᵀMx` is an integer. -/
theorem theta_add_two (M : Matrix ι ι ℤ) (τ : ℂ) : theta M (τ + 2) = theta M τ := by
  unfold theta
  congr 1
  ext x
  rw [show (π : ℂ) * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * (τ + 2) =
      π * I * ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * τ + ((x ⬝ᵥ M *ᵥ x : ℤ) : ℂ) * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The coefficients count lattice vectors.** If `M` is positive definite on `ℤⁿ`
(hypothesis `hM`) and `Im τ > 0`, then with `q = exp(πiτ)`
`θ_M(τ) = ∑_{k ≥ 0} r_M(k) qᵏ`, where `r_M(k) = #{x ∈ ℤⁿ : xᵀMx = k}`.
The absolutely convergent series is regrouped by the value `k = xᵀMx ≥ 0`; each group is finite
(`finite_setOf_le`) and each of its terms equals `qᵏ`. -/
theorem hasSum_qExpansion (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x)
    (τ : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun k : ℕ => (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k}.ncard : ℕ) : ℂ) *
      cexp (π * I * τ) ^ k) (theta M τ) := by
  have hs := (summable_norm_term M hM τ hτ).of_norm
  have h := hs.hasSum.tsum_fiberwise (fun x => (x ⬝ᵥ M *ᵥ x).toNat)
  have hf : ∀ k : ℕ, ∑' x : ↑((fun x : ι → ℤ => (x ⬝ᵥ M *ᵥ x).toNat) ⁻¹' {k}),
      cexp (π * I * ((x.1 ⬝ᵥ M *ᵥ x.1 : ℤ) : ℂ) * τ) =
      (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k}.ncard : ℕ) : ℂ) * cexp (π * I * τ) ^ k := by
    intro k
    have hset : (fun x : ι → ℤ => (x ⬝ᵥ M *ᵥ x).toNat) ⁻¹' {k} =
        {x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      have := quad_nonneg M hM x
      omega
    rw [hset]
    have hfin : {x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k}.Finite :=
      (finite_setOf_le M hM k).subset fun x hx => le_of_eq hx
    have hterm : ∀ x : ↑{x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k},
        cexp (π * I * ((x.1 ⬝ᵥ M *ᵥ x.1 : ℤ) : ℂ) * τ) = cexp (π * I * τ) ^ k := by
      intro x
      rw [x.2, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [tsum_congr hterm]
    have := hfin.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, nsmul_eq_mul]
  simp_rw [hf] at h
  exact h

/-- The nome `q = exp(πiτ)` has modulus `exp(-π Im τ)`. -/
theorem norm_exp_pi_I_mul (τ : ℂ) : ‖cexp (π * I * τ)‖ = rexp (-(π * τ.im)) := by
  simpa using norm_exp_real 1 τ

/-- The nome `q = exp(πiτ)` tends to `0` as `Im τ → ∞`, uniformly in `Re τ`
(the filter `comap im atTop`). -/
theorem tendsto_norm_exp_pi_I_mul :
    Tendsto (fun τ : ℂ => ‖cexp (π * I * τ)‖) (comap im atTop) (𝓝 0) := by
  simp only [norm_exp_pi_I_mul]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap.const_mul_atTop pi_pos)

/-- For `M` positive definite on `ℤⁿ` (hypothesis `hM`), the only lattice vector of norm `0` is
`x = 0`, so the constant term of the `q`-expansion is `r_M(0) = 1`. -/
theorem ncard_setOf_eq_zero (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    {x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 0}.ncard = 1 := by
  have h : {x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 0} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have := hM x hne
      omega
    · rintro rfl
      simp
  rw [h, Set.ncard_singleton]

/-- **The first coefficient.** If `M` is positive definite on `ℤⁿ` (hypothesis `hM`), then
`(θ_M(τ) - 1) / exp(πiτ) → #{x ∈ ℤⁿ : xᵀMx = 1}` as `Im τ → ∞`, uniformly in `Re τ`.

With `q = exp(πiτ)` and `r_M(0) = 1`, the difference is `∑_{k ≥ 2} r_M(k) q^{k-1}`. For
`Im τ ≥ 1` we have `|q| ≤ ρ = e^{-π}`, so it is bounded by `|q| ∑_{k ≥ 0} r_M(k+2) ρᵏ`; the last
series converges because the `q`-expansion converges absolutely at `τ = i`. -/
theorem tendsto_theta_sub_one_div (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    Tendsto (fun τ : ℂ => (theta M τ - 1) / cexp (π * I * τ)) (comap im atTop)
      (𝓝 (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 1}.ncard : ℕ) : ℂ)) := by
  set R : ℕ → ℝ := fun k => (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = k}.ncard : ℕ) : ℝ) with hR
  set ρ : ℝ := rexp (-π) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  -- absolute convergence of the `q`-expansion at `τ = i`, where `q = e^{-π}`
  have hsumR : Summable fun k => R k * ρ ^ k := by
    have h := (hasSum_qExpansion M hM I (by simp)).summable
    rw [← Complex.summable_ofReal]
    refine h.congr fun k => ?_
    have e : cexp (π * I * I) = (ρ : ℂ) := by
      rw [hρ, Complex.ofReal_exp]
      congr 1
      rw [mul_assoc, I_mul_I]
      push_cast
      ring
    rw [e]
    push_cast [hR]
    rfl
  have hsumC : Summable fun k => R (k + 2) * ρ ^ k := by
    have h := ((summable_nat_add_iff 2).mpr hsumR).div_const (ρ ^ 2)
    refine h.congr fun k => ?_
    rw [pow_add]
    field_simp
  set C := ∑' k, R (k + 2) * ρ ^ k
  have hbound : ∀ τ : ℂ, 1 ≤ τ.im →
      ‖(theta M τ - 1) / cexp (π * I * τ) -
        (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 1}.ncard : ℕ) : ℂ)‖ ≤ ‖cexp (π * I * τ)‖ * C := by
    intro τ hτ
    set q := cexp (π * I * τ) with hq
    have hq0 : q ≠ 0 := Complex.exp_ne_zero _
    have hqρ : ‖q‖ ≤ ρ := by
      rw [hq, norm_exp_pi_I_mul, hρ]
      apply Real.exp_le_exp.mpr
      nlinarith [pi_pos]
    have h := hasSum_qExpansion M hM τ (by linarith)
    have h2 := (hasSum_nat_add_iff' 2).mpr h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one, Nat.cast_zero, ncard_setOf_eq_zero M hM, Nat.cast_one] at h2
    have hb : ‖theta M τ - (1 + (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 1}.ncard : ℕ) : ℂ) * q)‖
        ≤ ‖q‖ ^ 2 * C := by
      refine h2.norm_le_of_bounded (hsumC.hasSum.mul_left (‖q‖ ^ 2)) fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
      have : ‖q‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hqρ k
      have hR0 : 0 ≤ R (k + 2) := Nat.cast_nonneg _
      simp only [hR] at hR0 ⊢
      push_cast at hR0 ⊢
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hR0 (sq_nonneg ‖q‖))]
    have e : (theta M τ - 1) / q - (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 1}.ncard : ℕ) : ℂ) =
        (theta M τ - (1 + (({x : ι → ℤ | x ⬝ᵥ M *ᵥ x = 1}.ncard : ℕ) : ℂ) * q)) / q := by
      field_simp
      ring
    rw [e, norm_div]
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [div_le_iff₀ hqn]
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun τ => ‖cexp (π * I * τ)‖ * C)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · exact (tendsto_comap.eventually_ge_atTop 1).mono hbound
  · simpa using tendsto_norm_exp_pi_I_mul.mul_const C

/-- **Limit at the cusp.** For `M` positive definite on `ℤⁿ` (hypothesis `hM`),
`θ_M(τ) → 1` as `Im τ → ∞`, uniformly in `Re τ`: `θ_M - 1 = q · ((θ_M - 1)/q)`, where `q → 0` and
the quotient converges (`tendsto_theta_sub_one_div`). -/
theorem tendsto_theta (M : Matrix ι ι ℤ) (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    Tendsto (theta M) (comap im atTop) (𝓝 1) := by
  have hq : Tendsto (fun τ : ℂ => cexp (π * I * τ)) (comap im atTop) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr tendsto_norm_exp_pi_I_mul
  have h := (hq.mul (tendsto_theta_sub_one_div M hM)).add_const 1
  rw [zero_mul, zero_add] at h
  refine h.congr fun τ => ?_
  rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  ring

/-- **The standard lattice.** For the identity form `xᵀx = x₁² + ⋯ + xₙ²` on `ℤⁿ` and `Im τ > 0`,
`θ_I(τ) = θ(τ)ⁿ`, where `θ(τ) = ∑_{m ∈ ℤ} exp(πi m² τ)` is Mathlib's `jacobiTheta`. Each term
factors as `∏ᵢ exp(πi xᵢ² τ)`, and the series factors by `hasSum_prod`. -/
theorem theta_one [DecidableEq ι] (τ : ℂ) (hτ : 0 < τ.im) :
    theta (1 : Matrix ι ι ℤ) τ = jacobiTheta τ ^ Fintype.card ι := by
  have hterm : ∀ x : ι → ℤ, cexp (π * I * ((x ⬝ᵥ (1 : Matrix ι ι ℤ) *ᵥ x : ℤ) : ℂ) * τ) =
      ∏ i, cexp (π * I * ((x i : ℤ) : ℂ) ^ 2 * τ) := by
    intro x
    rw [← Complex.exp_sum, one_mulVec]
    congr 1
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hs : ∀ _i : ι, Summable fun n : ℤ => ‖cexp (π * I * ((n : ℤ) : ℂ) ^ 2 * τ)‖ :=
    fun _ => ((summable_jacobiTheta₂_term_iff 0 τ).mpr hτ).norm.congr fun n => by
      simp [jacobiTheta₂_term]
  unfold theta
  simp_rw [hterm]
  rw [(hasSum_prod (f := fun _ n => cexp (π * I * ((n : ℤ) : ℂ) ^ 2 * τ)) hs).tsum_eq]
  simp [jacobiTheta, Finset.prod_const, Finset.card_univ]

/-- **Orthogonal sums.** For forms `M` on `ℤ^ι` and `N` on `ℤ^κ`, both positive definite (hypotheses
`hM`, `hN`, used for absolute convergence), and `Im τ > 0`, the orthogonal sum with block matrix
`(M 0; 0 N)` on `ℤ^(ι ⊕ κ)` has `θ_{M ⊕ N}(τ) = θ_M(τ) θ_N(τ)`. Indeed `(x, y)` has norm
`xᵀMx + yᵀNy`, so each term is a product, and absolutely convergent series multiply. -/
theorem theta_fromBlocks (M : Matrix ι ι ℤ) (N : Matrix κ κ ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (hN : ∀ y : κ → ℤ, y ≠ 0 → 0 < y ⬝ᵥ N *ᵥ y)
    (τ : ℂ) (hτ : 0 < τ.im) :
    theta (fromBlocks M 0 0 N) τ = theta M τ * theta N τ := by
  have hQ : ∀ (x : ι → ℤ) (y : κ → ℤ),
      Sum.elim x y ⬝ᵥ fromBlocks M 0 0 N *ᵥ Sum.elim x y = x ⬝ᵥ M *ᵥ x + y ⬝ᵥ N *ᵥ y := by
    intro x y
    rw [fromBlocks_mulVec]
    simp [sumElim_dotProduct_sumElim]
  unfold theta
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_term M hM τ hτ)
    (summable_norm_term N hN τ hτ), ← (Equiv.sumArrowEquivProdArrow ι κ ℤ).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  change cexp (π * I * ((Sum.elim p.1 p.2 ⬝ᵥ fromBlocks M 0 0 N *ᵥ Sum.elim p.1 p.2 : ℤ) : ℂ) * τ)
    = _
  rw [hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Translated lattices.** If `M` is positive definite on `ℤⁿ` (hypothesis `hM`), `b ∈ ℝⁿ` and
`Im τ > 0`, then `∑_{x ∈ ℤⁿ} |exp(πi τ (x+b)ᵀM(x+b))|` converges. The term has modulus
`exp(-π Im τ · (x+b)ᵀM(x+b))`; apply `summable_exp_neg_quad_add` with `a = π Im τ`. -/
theorem summable_norm_translate (M : Matrix ι ι ℤ)
    (hM : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (b : ι → ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun x : ι → ℤ =>
      ‖cexp (π * I * (((fun i => (x i : ℝ) + b i) ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun i => (x i : ℝ) + b i) : ℝ) : ℂ) * τ)‖ :=
  (summable_exp_neg_quad_add M hM (a := π * τ.im) (by positivity) b).congr fun _ =>
    (norm_exp_real _ τ).symm

end RicciFlow.Gauge.LatticeTheta
