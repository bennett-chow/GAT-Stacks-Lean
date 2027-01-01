/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartRicciDerivativeGrowth
import RicciFlow.Analysis.Matrix.QuadraticTrace
import Mathlib.Analysis.Matrix.Normed

/-! # The Euclidean growth estimate for the coordinate Ricci tensor

## Main result

* `towerRicciGrowth`: `TowerRicciGrowthStatement` (Hamilton, Amer. J. Math. 117 (1995),
  Lemma 2.4; Chow et al., The Ricci flow: techniques and applications I, Lemma 3.11), proved.

## Proof

Write `a = ‖∂^k G(z)‖`. `Ctrl f z a K t` says `‖∂^i f(z)‖ ≤ K` for `i < t` and
`‖∂^t f(z)‖ ≤ K (1 + a)`. This class is closed under fixed linear maps, sums, and bilinear
combinations of two controlled factors one of which has a bounded value at `z` (`Ctrl.bilin`):
in the Leibniz sum `1 + a` occurs at most once per term. Then, with constants depending only on
`(d, k, λ, B)`:
* `ginv_stage`: the entries of `G^{-1}` are controlled to order `k`, by induction from
  `∂ G^{ac} = -G^{ab} ∂G_{be} G^{ec}` (`gramInv_hasFDerivAt`, via `Ring.inverse` on matrices)
  and `|G^{ac}(z)| ≤ 1/λ` (`abs_gramInv_le`);
* `tau_stage`: the components `τ_{l,ι} = T_l(e_ι)` are controlled to order `t` when
  `l + t ≤ k`, by induction from the component tower identity `fderiv_tau`;
* `R_stage` (`k ≥ 1`): `R(e_b, e_e) = ∑ G^{ac} τ_{0,(a,b,e,c)}` is controlled to order `k`;
* `R_zero` (`k = 0`): `R(z)(v, w)` is the `G(z)`-trace of `T_0(z)(·, v, w, ·)`, so
  `‖R(z)‖ ≤ d max(B, 0) ‖G(z)‖` (`abs_trace_inv_mul_le_card_mul`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix

namespace RicciFlow.Analysis.Heat.TowerRicciGrowth

open RicciFlow.Analysis.Heat.ChartRicciGrowth

/-! ## Weighted control of the derivatives at a point -/

section Ctrl

variable {D F F' F'' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']

/-- The weight `1 + a` at orders `≥ t`, and `1` below. -/
def wt (a : ℝ) (t i : ℕ) : ℝ := if t ≤ i then 1 + a else 1

/-- `Ctrl f z a K t`: `‖D^i f(z)‖ ≤ K` for `i < t` and `‖D^t f(z)‖ ≤ K (1 + a)`. -/
def Ctrl (f : D → F) (z : D) (a K : ℝ) (t : ℕ) : Prop :=
  ∀ i ≤ t, ‖iteratedFDeriv ℝ i f z‖ ≤ K * wt a t i

theorem one_le_wt {a : ℝ} (ha : 0 ≤ a) (t i : ℕ) : 1 ≤ wt a t i := by
  unfold wt; split_ifs <;> linarith

theorem wt_mono {a : ℝ} (ha : 0 ≤ a) {t i j : ℕ} (hij : i ≤ j) : wt a t i ≤ wt a t j := by
  unfold wt; split_ifs <;> linarith

theorem wt_prod_le {a : ℝ} (ha : 0 ≤ a) {t n i : ℕ} (hi : i ≤ n) (hn : n ≤ t) :
    wt a t i * (if n - i = 0 then 1 else wt a t (n - i)) ≤ wt a t n := by
  unfold wt; split_ifs <;> first | nlinarith | (exfalso; omega)

theorem Ctrl.monoK {f : D → F} {z : D} {a K K' : ℝ} {t : ℕ} (ha : 0 ≤ a) (hKK : K ≤ K')
    (h : Ctrl f z a K t) : Ctrl f z a K' t := fun i hi =>
  (h i hi).trans (mul_le_mul_of_nonneg_right hKK (by linarith [one_le_wt ha t i]))

theorem Ctrl.mono {f : D → F} {z : D} {a K : ℝ} {t t' : ℕ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (htt : t' ≤ t) (h : Ctrl f z a K t) : Ctrl f z a K t' := by
  intro i hi
  refine (h i (hi.trans htt)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  unfold wt; split_ifs <;> linarith

theorem Ctrl.congr {f g : D → F} {z : D} {a K : ℝ} {t : ℕ} (hfg : f =ᶠ[𝓝 z] g)
    (h : Ctrl f z a K t) : Ctrl g z a K t := by
  intro i hi
  rw [← (hfg.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h i hi

theorem Ctrl.of_succ {f : D → F} {z : D} {a K : ℝ} {t : ℕ} (h : Ctrl f z a K (t + 1)) :
    Ctrl (fderiv ℝ f) z a K t := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  refine (h (i + 1) (by omega)).trans_eq ?_
  unfold wt; congr 1; split_ifs <;> first | rfl | (exfalso; omega)

theorem Ctrl.succ {f : D → F} {z : D} {a K K' : ℝ} {t : ℕ} (ha : 0 ≤ a)
    (h : Ctrl (fderiv ℝ f) z a K t) (h0 : ‖f z‖ ≤ K') : Ctrl f z a (max K K') (t + 1) := by
  intro i hi
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    have : wt a (t + 1) 0 = 1 := by unfold wt; simp
    rw [this, mul_one]
    exact h0.trans (le_max_right _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    refine (h i (by omega)).trans ?_
    have hw : wt a t i = wt a (t + 1) (i + 1) := by
      unfold wt; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hw]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [one_le_wt ha (t + 1) (i + 1)])

theorem Ctrl.clm {f : D → F} {z : D} {a K : ℝ} {t : ℕ} (L : F →L[ℝ] F')
    (hf : ContDiffAt ℝ ∞ f z) (h : Ctrl f z a K t) :
    Ctrl (fun y => L (f y)) z a (‖L‖ * K) t := by
  intro i hi
  refine (L.norm_iteratedFDeriv_comp_left (f := f) hf (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

theorem Ctrl.add {f g : D → F} {z : D} {a K K' : ℝ} {t : ℕ} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (h : Ctrl f z a K t) (h' : Ctrl g z a K' t) :
    Ctrl (fun y => f y + g y) z a (K + K') t := by
  intro i hi
  change ‖iteratedFDeriv ℝ i (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i hi) (h' i hi))

theorem Ctrl.neg {f : D → F} {z : D} {a K : ℝ} {t : ℕ} (h : Ctrl f z a K t) :
    Ctrl (fun y => -f y) z a K t := by
  intro i hi
  have : (fun y => -f y) = -f := rfl
  rw [this, iteratedFDeriv_neg_apply, norm_neg]
  exact h i hi

theorem Ctrl.sum {ι : Type*} (s : Finset ι) {f : ι → D → F} {z : D} {a : ℝ} {K : ι → ℝ}
    {t : ℕ} (hf : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) z) (h : ∀ j ∈ s, Ctrl (f j) z a (K j) t) :
    Ctrl (fun y => ∑ j ∈ s, f j y) z a (∑ j ∈ s, K j) t := by
  intro i hi
  rw [iteratedFDeriv_fun_sum_apply fun j hj => (hf j hj).of_le (by exact_mod_cast le_top),
    Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => h j hj i hi)

/-- A sum of `card s` controlled terms with a common constant. -/
theorem Ctrl.sum_const {ι : Type*} (s : Finset ι) {f : ι → D → F} {z : D} {a K : ℝ}
    {t : ℕ} (hf : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) z) (h : ∀ j ∈ s, Ctrl (f j) z a K t) :
    Ctrl (fun y => ∑ j ∈ s, f j y) z a (s.card * K) t := by
  have := Ctrl.sum s (K := fun _ => K) hf h
  simpa [Finset.sum_const, nsmul_eq_mul] using this

/-- **The Leibniz rule for controlled factors.** If the base value `g(z)` is bounded, a bilinear
combination of two controlled functions is controlled. -/
theorem Ctrl.bilin (L : F →L[ℝ] F' →L[ℝ] F'') {f : D → F} {g : D → F'} {W : Set D} {z : D}
    {a K K' : ℝ} {t : ℕ} (hW : IsOpen W) (hz : z ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (ha : 0 ≤ a) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hfc : Ctrl f z a K t) (hgc : Ctrl g z a K' t) (hg0 : ‖g z‖ ≤ K') :
    Ctrl (fun y => L (f y) (g y)) z a (‖L‖ * 2 ^ t * (K * K')) t := by
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen n hW hz]
  refine (L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hW.uniqueDiffOn hz
    (by exact_mod_cast le_top)).trans ?_
  have hgb : ∀ j ≤ t, ‖iteratedFDeriv ℝ j g z‖ ≤ K' * (if j = 0 then 1 else wt a t j) := by
    intro j hj
    split_ifs with h0
    · subst h0; rw [norm_iteratedFDeriv_zero, mul_one]; exact hg0
    · exact hgc j hj
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f W z‖ * ‖iteratedFDerivWithin ℝ (n - i) g W z‖ ≤
      (n.choose i : ℝ) * (K * K' * wt a t n) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW hz, iteratedFDerivWithin_of_isOpen (n - i) hW hz,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := hfc i (hin.trans hn)
    have h2 := hgb (n - i) ((Nat.sub_le n i).trans hn)
    have hw := wt_prod_le ha hin hn
    have hw1 : 0 ≤ wt a t i := by linarith [one_le_wt ha t i]
    calc ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) g z‖
        ≤ (K * wt a t i) * (K' * (if n - i = 0 then 1 else wt a t (n - i))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK hw1)
      _ = K * K' * (wt a t i * (if n - i = 0 then 1 else wt a t (n - i))) := by ring
      _ ≤ K * K' * wt a t n := mul_le_mul_of_nonneg_left hw (mul_nonneg hK hK')
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hchoose] at hsum
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hn
  have hw0 : 0 ≤ wt a t n := by linarith [one_le_wt ha t n]
  calc ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f W z‖ * ‖iteratedFDerivWithin ℝ (n - i) g W z‖
      ≤ ‖L‖ * (2 ^ n * (K * K' * wt a t n)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ ‖L‖ * (2 ^ t * (K * K' * wt a t n)) := by
        gcongr
    _ = ‖L‖ * 2 ^ t * (K * K') * wt a t n := by ring

/-- The Leibniz rule with the bounded base value on the first factor. -/
theorem Ctrl.bilin' (L : F →L[ℝ] F' →L[ℝ] F'') {f : D → F} {g : D → F'} {W : Set D} {z : D}
    {a K K' : ℝ} {t : ℕ} (hW : IsOpen W) (hz : z ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ContDiffOn ℝ ∞ g W) (ha : 0 ≤ a) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hfc : Ctrl f z a K t) (hgc : Ctrl g z a K' t) (hf0 : ‖f z‖ ≤ K) :
    Ctrl (fun y => L (f y) (g y)) z a (‖L‖ * 2 ^ t * (K * K')) t := by
  have h := Ctrl.bilin L.flip hW hz hg hf ha hK' hK hgc hfc hf0
  rw [ContinuousLinearMap.opNorm_flip, mul_comm K' K] at h
  exact h

theorem Ctrl.of_pos {f : D → F} {z : D} {a K : ℝ} {t : ℕ} (h : Ctrl f z a K t) (ht : 0 < t) :
    Ctrl (fderiv ℝ f) z a K (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simpa using h.of_succ

theorem Ctrl.zero_of {f : D → F} {z : D} {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h : ‖f z‖ ≤ K) : Ctrl f z a K 0 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  exact h.trans (le_mul_of_one_le_right hK (one_le_wt ha 0 0))

/-- A sum over a finite type of controlled terms with a common constant. -/
theorem Ctrl.sum_univ {ι : Type*} [Fintype ι] {f : ι → D → F} {z : D} {a K : ℝ}
    {t : ℕ} (hf : ∀ j, ContDiffAt ℝ ∞ (f j) z) (h : ∀ j, Ctrl (f j) z a K t) :
    Ctrl (fun y => ∑ j, f j y) z a (Fintype.card ι * K) t := by
  have := Ctrl.sum_const Finset.univ (f := f) (fun j _ => hf j) (fun j _ => h j)
  simpa [Finset.card_univ] using this

end Ctrl

/-! ## The derivative of the inverse Gram matrix -/

section GramInverse

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Gram matrix of a bilinear form in the standard basis. -/
def gm (G0 : E →L[ℝ] E →L[ℝ] ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a c => G0 (eb d a) (eb d c)

/-- `G1 ↦ (u ↦ G1 u (e_b) (e_c))`. -/
def evalBC (b c : Fin d) : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G1 => (G1.flip (eb d b)).flip (eb d c)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }

@[simp] theorem evalBC_apply (b c : Fin d) (G1 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    evalBC b c G1 u = G1 u (eb d b) (eb d c) := rfl

/-- `G1 ↦ (u ↦ G1 (e_b) u (e_c))`. -/
def evalM (b c : Fin d) : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G1 => (G1 (eb d b)).flip (eb d c)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }

@[simp] theorem evalM_apply (b c : Fin d) (G1 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    evalM b c G1 u = G1 (eb d b) u (eb d c) := rfl

/-- The Christoffel coefficient `u ↦ ½ (∂_u G(e_b, e_c) + ∂_{e_b} G(u, e_c) - ∂_{e_c} G(u, e_b))`
as a linear function of the `1`-jet `∂G`. -/
def christ (b c : Fin d) : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (evalBC b c + evalM b c - evalM c b)

theorem christ_apply (b c : Fin d) (G1 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    christ b c G1 u =
      1 / 2 * (G1 u (eb d b) (eb d c) + G1 (eb d b) u (eb d c) - G1 (eb d c) u (eb d b)) := by
  simp only [christ, smul_apply, add_apply, sub_apply, evalBC_apply, evalM_apply, smul_eq_mul]

open scoped Matrix.Norms.Operator in
/-- Smoothness and derivative of the entries of the inverse Gram matrix. -/
theorem gramInv_hasFDerivAt {G : E → (E →L[ℝ] E →L[ℝ] ℝ)} {y : E}
    (hG : ContDiffAt ℝ ∞ G y) (hdet : (gm (G y)).det ≠ 0) (a c : Fin d) :
    ContDiffAt ℝ ∞ (fun x => gramInv (G x) a c) y ∧
      HasFDerivAt (fun x => gramInv (G x) a c)
        (-∑ b, ∑ e, (gramInv (G y) a b * gramInv (G y) e c) • evalBC b e (fderiv ℝ G y)) y := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun G0 => gm G0
        map_add' := fun _ _ => by ext; simp [gm]
        map_smul' := fun _ _ => by ext; simp [gm] }
  let π : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A a c
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hu : IsUnit (L (G y)) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hfun : (fun x => gramInv (G x) a c) = fun x => π (Ring.inverse (L (G x))) := by
    funext x
    simp only [gramInv, Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have hinv : ((hu.unit⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) =
      gramInv (G y) := by
    rw [← Ring.inverse_unit, hu.unit_spec]
    simp only [gramInv, Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have hGd : HasFDerivAt G (fderiv ℝ G y) y :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  have h1 : ContDiffAt ℝ ∞ (Ring.inverse : Matrix (Fin d) (Fin d) ℝ → _) (L (G y)) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [hu.unit_spec] at this
  have hd1 := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at hd1
  have hd := π.hasFDerivAt.comp y (hd1.comp y (L.hasFDerivAt.comp y hGd))
  rw [hfun]
  have h2 := h1.comp y (L.contDiff.contDiffAt.comp y hG)
  refine ⟨π.contDiff.contDiffAt.comp y h2, hd.congr_fderiv ?_⟩
  ext v
  rw [hinv]
  change (-(gramInv (G y) * gm (fderiv ℝ G y v) * gramInv (G y))) a c = _
  simp only [neg_apply, sum_apply, smul_apply, evalBC_apply, smul_eq_mul, Matrix.neg_apply,
    Matrix.mul_apply, gm, Matrix.of_apply]
  rw [neg_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
  ring

end GramInverse

/-! ## Linear algebra in the standard basis -/

section LinAlg

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem norm_eb (a : Fin d) : ‖eb d a‖ = 1 := (eb d).orthonormal.1 a

theorem sum_smul_eb_apply (x : Fin d → ℝ) (b : Fin d) : (∑ a, x a • eb d a) b = x b := by
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

theorem eq_sum_smul_eb (v : E) : v = ∑ a, v a • eb d a :=
  ((eb d).sum_repr v).symm

theorem apply_sum_left (Q : E →L[ℝ] E →L[ℝ] ℝ) (x : Fin d → ℝ) (Y : E) :
    Q (∑ b, x b • eb d b) Y = ∑ b, x b * Q (eb d b) Y := by
  simp [map_sum, map_smul]

theorem bilin_expand (Q : E →L[ℝ] E →L[ℝ] ℝ) (x y : Fin d → ℝ) :
    Q (∑ a, x a • eb d a) (∑ c, y c • eb d c) =
      ∑ a, ∑ c, x a * y c * Q (eb d a) (eb d c) := by
  rw [apply_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem gm_det_ne_zero {lam : ℝ} (hlam : 0 < lam) {G0 : E →L[ℝ] E →L[ℝ] ℝ}
    (hlow : ∀ v, lam * ‖v‖ ^ 2 ≤ G0 v v) : (gm G0).det ≠ 0 := by
  have h := det_gram_ne_zero (eb d).toBasis G0 fun X hX => by
    have h1 := hlow X
    have h2 : 0 < ‖X‖ := norm_pos_iff.2 hX
    nlinarith [mul_pos hlam (pow_pos h2 2)]
  simpa [gm] using h

/-- The entries of the inverse Gram matrix of a form `≥ λ` are at most `1/λ`. -/
theorem abs_gramInv_le {lam : ℝ} (hlam : 0 < lam) {G0 : E →L[ℝ] E →L[ℝ] ℝ}
    (hlow : ∀ v, lam * ‖v‖ ^ 2 ≤ G0 v v) (a c : Fin d) : |gramInv G0 a c| ≤ 1 / lam := by
  have hdet := gm_det_ne_zero hlam hlow
  have hmul : gm G0 * gramInv G0 = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  set x : Fin d → ℝ := fun a => gramInv G0 a c with hx
  set X : E := ∑ a, x a • eb d a with hX
  have hrow : ∀ b, G0 (eb d b) X = if b = c then 1 else 0 := by
    intro b
    have h1 := congrFun (congrFun hmul b) c
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1, hX]
    simp only [map_sum, map_smul, smul_eq_mul, gm, Matrix.of_apply, hx]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hXX : G0 X X = x c := by
    conv_lhs => arg 1; rw [hX]
    rw [apply_sum_left]
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hXc : x c ≤ ‖X‖ := by
    have h1 := PiLp.norm_apply_le X c
    rw [hX, sum_smul_eb_apply, Real.norm_eq_abs] at h1
    rw [← hX] at h1
    exact (le_abs_self _).trans h1
  have hn : ‖X‖ ≤ 1 / lam := by
    have h1 := hlow X
    rw [hXX] at h1
    have h0 := norm_nonneg X
    rw [le_div_iff₀ hlam]
    nlinarith
  have h1 := PiLp.norm_apply_le X a
  rw [hX, sum_smul_eb_apply, Real.norm_eq_abs] at h1
  rw [← hX] at h1
  exact h1.trans hn

/-- Multilinear expansion in one slot. -/
theorem cmm_update_sum {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (m : Fin n → E) (r : Fin n) (x : Fin d → ℝ) :
    T (Function.update m r (∑ a, x a • eb d a)) =
      ∑ a, x a * T (Function.update m r (eb d a)) := by
  change T.toMultilinearMap.toLinearMap m r (∑ a, x a • eb d a) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- Multilinear expansion in the first slot. -/
theorem cmm_cons_expand {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ)
    (u : E) (m : Fin n → E) :
    T (Fin.cons u m) = ∑ b, u b * T (Fin.cons (eb d b) m) := by
  have h : ∀ w : E, (Fin.cons w m : Fin (n + 1) → E) = Function.update (Fin.cons 0 m) 0 w :=
    fun w => (Fin.update_cons_zero _ _ _).symm
  conv_lhs => rw [h u, eq_sum_smul_eb u]
  rw [cmm_update_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Fin.update_cons_zero]

/-- `δ_{be}(v, w) = v_b w_e`. -/
def delta (b e : Fin d) : E →L[ℝ] E →L[ℝ] ℝ :=
  (EuclideanSpace.proj b : E →L[ℝ] ℝ).smulRight (EuclideanSpace.proj e : E →L[ℝ] ℝ)

/-- A bilinear form is the sum of its components times the `δ_{be}`. -/
theorem bilin_eq_sum_delta (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    Q = ∑ b, ∑ e, Q (eb d b) (eb d e) • delta b e := by
  ext v w
  conv_lhs => rw [eq_sum_smul_eb v, eq_sum_smul_eb w]
  rw [bilin_expand]
  simp only [sum_apply, smul_apply, delta, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    PiLp.proj_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

theorem quad_eq (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ c, x a * M a c * x c := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem quad_gm (Q : E →L[ℝ] E →L[ℝ] ℝ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (gm Q *ᵥ x) = Q (∑ a, x a • eb d a) (∑ c, x c • eb d c) := by
  rw [bilin_expand, quad_eq]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
    simp only [gm, Matrix.of_apply]; ring

/-- Multilinear expansion of a `4`-form in its first and last slots. -/
theorem T4_expand (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (x : Fin d → ℝ)
    (v w : E) :
    T ![∑ a, x a • eb d a, v, w, ∑ c, x c • eb d c] =
      ∑ a, ∑ c, x a * x c * T ![eb d a, v, w, eb d c] := by
  have h3 : ∀ Y Z : E, (![Y, v, w, Z] : Fin 4 → E) = Function.update ![Y, v, w, 0] 3 Z := by
    intro Y Z; funext i; fin_cases i <;> rfl
  have h0 : ∀ Y Z : E, (![Y, v, w, Z] : Fin 4 → E) = Function.update ![0, v, w, Z] 0 Y := by
    intro Y Z; funext i; fin_cases i <;> rfl
  calc T ![∑ a, x a • eb d a, v, w, ∑ c, x c • eb d c]
      = ∑ c, x c * T ![∑ a, x a • eb d a, v, w, eb d c] := by
        rw [h3, cmm_update_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [← h3]
    _ = ∑ c, x c * ∑ a, x a * T ![eb d a, v, w, eb d c] := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [h0, cmm_update_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [← h0]
    _ = ∑ a, ∑ c, x a * x c * T ![eb d a, v, w, eb d c] := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem le_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (i : ι) (j : κ) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

end LinAlg

/-! ## The data of the statement -/

section SetupSec

variable {d k : ℕ} {lam B : ℝ}

/-- The data and hypotheses of `TowerRicciGrowthStatement`, for fixed `(d, k, λ, B)`. -/
structure Setup (d k : ℕ) (lam B : ℝ) where
  /-- the metric coefficients -/
  G : EuclideanSpace ℝ (Fin d) →
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  /-- the curvature tower -/
  T : (l : ℕ) → EuclideanSpace ℝ (Fin d) →
    ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ
  /-- the Ricci tensor -/
  R : EuclideanSpace ℝ (Fin d) →
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  /-- the open set -/
  V : Set (EuclideanSpace ℝ (Fin d))
  /-- the point -/
  z : EuclideanSpace ℝ (Fin d)
  hV : IsOpen V
  hz : z ∈ V
  hG : ContDiffOn ℝ ∞ G V
  hT : ∀ l, ContDiffOn ℝ ∞ (T l) V
  htow : ∀ l, ∀ y ∈ V, ∀ (u : EuclideanSpace ℝ (Fin d))
      (v : Fin (l + 4) → EuclideanSpace ℝ (Fin d)),
    fderiv ℝ (T l) y u v = T (l + 1) y (Fin.cons u v) +
      ∑ r, T l y (Function.update v r (christoffelVec (G y) (fderiv ℝ G y) u (v r)))
  hcon : ∀ y ∈ V, ∀ v w, R y v w =
    ∑ a, ∑ c, gramInv (G y) a c * T 0 y ![eb d a, v, w, eb d c]
  hsym : ∀ v w, G z v w = G z w v
  hlow : ∀ v, lam * ‖v‖ ^ 2 ≤ G z v v
  hGb : ∀ j < k, ‖iteratedFDeriv ℝ j G z‖ ≤ B
  hTb : ∀ l ≤ k, ∀ v : Fin (l + 4) → EuclideanSpace ℝ (Fin d),
    |T l z v| ≤ B * ∏ a, Real.sqrt (G z (v a) (v a))

namespace Setup

variable (S : Setup d k lam B)

/-- The free quantity `‖∂^k G(z)‖`. -/
def a : ℝ := ‖iteratedFDeriv ℝ k S.G S.z‖

/-- The entries of the inverse Gram matrix. -/
def ginv (a c : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gramInv (S.G y) a c

/-- The components of the tower in the standard basis. -/
def tau (l : ℕ) (ι : Fin (l + 4) → Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y => S.T l y fun i => eb d (ι i)

/-- The neighbourhood of `z` on which the Gram matrix is invertible. -/
def W : Set (EuclideanSpace ℝ (Fin d)) :=
  S.V ∩ (fun y => (gm (S.G y)).det) ⁻¹' {0}ᶜ

theorem a_nonneg : 0 ≤ S.a := norm_nonneg _

theorem isOpen_W : IsOpen S.W := by
  have hc : ContinuousOn (fun y => gm (S.G y)) S.V := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact (S.hG.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ((continuous_id.matrix_det).comp_continuousOn hc).isOpen_inter_preimage S.hV
    isOpen_compl_singleton

theorem W_subset : S.W ⊆ S.V := inter_subset_left

theorem z_mem_W (hlam : 0 < lam) : S.z ∈ S.W := ⟨S.hz, gm_det_ne_zero hlam S.hlow⟩

theorem W_mem_nhds (hlam : 0 < lam) : S.W ∈ 𝓝 S.z := S.isOpen_W.mem_nhds (S.z_mem_W hlam)

theorem ginv_contDiffOn (a c : Fin d) : ContDiffOn ℝ ∞ (S.ginv a c) S.W := fun _ hy =>
  (gramInv_hasFDerivAt (S.hG.contDiffAt (S.hV.mem_nhds hy.1)) hy.2 a c).1.contDiffWithinAt

theorem fderiv_ginv {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S.W) (a c : Fin d) :
    fderiv ℝ (S.ginv a c) y =
      -∑ b, ∑ e, (S.ginv a b y * S.ginv e c y) • evalBC b e (fderiv ℝ S.G y) :=
  (gramInv_hasFDerivAt (S.hG.contDiffAt (S.hV.mem_nhds hy.1)) hy.2 a c).2.fderiv

theorem norm_ginv_z_le (hlam : 0 < lam) (a c : Fin d) : ‖S.ginv a c S.z‖ ≤ 1 / lam := by
  rw [Real.norm_eq_abs]
  exact abs_gramInv_le hlam S.hlow a c

theorem dG_contDiffOn : ContDiffOn ℝ ∞ (fderiv ℝ S.G) S.V :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen S.hV).1 S.hG).2

theorem norm_G_le (hk : 0 < k) : ‖S.G S.z‖ ≤ B := by
  simpa using S.hGb 0 hk

theorem ctrl_G (hk : 0 < k) : Ctrl S.G S.z S.a (|B| + 1) k := by
  intro i hi
  have ha := S.a_nonneg
  rcases lt_or_eq_of_le hi with h | rfl
  · have hw : wt S.a k i = 1 := by unfold wt; simp; omega
    rw [hw, mul_one]
    have := S.hGb i h
    linarith [le_abs_self B]
  · have hw : wt S.a i i = 1 + S.a := by unfold wt; simp
    rw [hw]
    change S.a ≤ _
    nlinarith [abs_nonneg B]

theorem ctrl_dG (hk : 0 < k) : Ctrl (fderiv ℝ S.G) S.z S.a (|B| + 1) (k - 1) :=
  (S.ctrl_G hk).of_pos hk

/-- A fixed linear image of `∂G` is controlled up to order `k - 1`. -/
theorem ctrl_dG_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hk : 0 < k)
    (L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] F) :
    Ctrl (fun y => L (fderiv ℝ S.G y)) S.z S.a (‖L‖ * (|B| + 1)) (k - 1) :=
  (S.ctrl_dG hk).clm L (S.dG_contDiffOn.contDiffAt (S.hV.mem_nhds S.hz))

theorem dG_clm_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] F) :
    ContDiffOn ℝ ∞ (fun y => L (fderiv ℝ S.G y)) S.V :=
  L.contDiff.comp_contDiffOn S.dG_contDiffOn

theorem tau_contDiffOn (l : ℕ) (ι : Fin (l + 4) → Fin d) :
    ContDiffOn ℝ ∞ (S.tau l ι) S.V :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ
    fun i => eb d (ι i)).contDiff.comp_contDiffOn (S.hT l)

/-- **The tower identity in components**: `∂ τ_{l,ι} = ∑_b τ_{l+1,(b,ι)} e^b +
∑_{r,a,c} G^{ac} τ_{l,ι[r ↦ a]} Γ_{ι_r c}`, from `htow` by multilinearity. -/
theorem fderiv_tau {l : ℕ} (ι : Fin (l + 4) → Fin d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ S.V) :
    fderiv ℝ (S.tau l ι) y =
      ∑ b, S.tau (l + 1) (Fin.cons b ι) y • EuclideanSpace.proj b +
      ∑ r, ∑ a, ∑ c, (S.ginv a c y * S.tau l (Function.update ι r a) y) •
        christ (ι r) c (fderiv ℝ S.G y) := by
  set m : Fin (l + 4) → EuclideanSpace ℝ (Fin d) := fun i => eb d (ι i) with hm
  have hTd : HasFDerivAt (S.T l) (fderiv ℝ (S.T l) y) y :=
    (((S.hT l).contDiffAt (S.hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (S.tau l ι)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ
        m).comp (fderiv ℝ (S.T l) y)) y :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ m).hasFDerivAt.comp y hTd
  rw [hd.fderiv]
  ext u
  have hcons : ∀ b, (fun i => eb d ((Fin.cons b ι : Fin (l + 1 + 4) → Fin d) i)) =
      (Fin.cons (eb d b) m : Fin (l + 1 + 4) → EuclideanSpace ℝ (Fin d)) := by
    intro b
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  have hupd : ∀ r a, (fun i => eb d (Function.update ι r a i)) = Function.update m r (eb d a) := by
    intro r a
    funext i
    by_cases h : i = r
    · subst h; simp [hm]
    · simp [hm, Function.update_of_ne h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, add_apply,
    sum_apply, smul_apply, smul_eq_mul, christ_apply]
  rw [S.htow l y hy u m, cmm_cons_expand]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [tau, hcons b]
    simp [mul_comm]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [christoffelVec]
    simp_rw [← Finset.sum_smul]
    rw [cmm_update_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [tau, ginv, hupd r a, hm]
    ring

theorem tau_base (hk : 0 < k) (l : ℕ) (hl : l ≤ k) (ι : Fin (l + 4) → Fin d) :
    ‖S.tau l ι S.z‖ ≤ (|B| + 1) ^ (k + 5) := by
  have h := S.hTb l hl (fun i => eb d (ι i))
  have hG := S.norm_G_le hk
  set M := |B| + 1 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg B; linarith
  have hBM : B ≤ M := by have := le_abs_self B; linarith
  have hsq : ∀ i, Real.sqrt (S.G S.z (eb d (ι i)) (eb d (ι i))) ≤ M := fun i => by
    have h1 : S.G S.z (eb d (ι i)) (eb d (ι i)) ≤ B := by
      have h2 := (S.G S.z).le_opNorm₂ (eb d (ι i)) (eb d (ι i))
      rw [norm_eb, mul_one, mul_one, Real.norm_eq_abs] at h2
      exact (le_abs_self _).trans (h2.trans hG)
    calc Real.sqrt (S.G S.z (eb d (ι i)) (eb d (ι i))) ≤ Real.sqrt (M ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  have hprod : ∏ i, Real.sqrt (S.G S.z (eb d (ι i)) (eb d (ι i))) ≤ M ^ (l + 4) := by
    calc ∏ i, Real.sqrt (S.G S.z (eb d (ι i)) (eb d (ι i))) ≤ ∏ _i : Fin (l + 4), M :=
          Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) (fun i _ => hsq i)
      _ = M ^ (l + 4) := by simp
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  calc B * ∏ i, Real.sqrt (S.G S.z (eb d (ι i)) (eb d (ι i))) ≤ M * M ^ (l + 4) :=
        mul_le_mul hBM hprod (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) (by positivity)
    _ = M ^ (l + 5) := by ring
    _ ≤ M ^ (k + 5) := pow_le_pow_right₀ hM1 (by omega)

end Setup

/-- **Control of the inverse Gram matrix.** For `t ≤ k`, the entries of `G^{-1}` are
controlled to order `t`, uniformly over the data: by induction, from
`∂ G^{ac} = -G^{ab} ∂G_{be} G^{ec}` (`gramInv_hasFDerivAt`) and the Leibniz rule. -/
theorem ginv_stage (hlam : 0 < lam) (hk : 0 < k) : ∀ t ≤ k, ∃ K, 0 ≤ K ∧
    ∀ S : Setup d k lam B, ∀ a c, Ctrl (S.ginv a c) S.z S.a K t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1 / lam, by positivity, fun S a c => ?_⟩
    exact Ctrl.zero_of S.a_nonneg (by positivity) (S.norm_ginv_z_le hlam a c)
  | succ t ih =>
    intro ht
    obtain ⟨K, hK0, hK⟩ := ih (by omega)
    set Kh := max K (1 / lam) with hKh
    set Kf := max (‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ t * (Kh * Kh)) (Kh * Kh) with hKf
    set Kt : Fin d → Fin d → ℝ := fun b e =>
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ * 2 ^ t *
        (Kf * (‖evalBC b e‖ * (|B| + 1))) with hKt
    have hKh0 : 0 ≤ Kh := le_max_of_le_left hK0
    have hKf0 : 0 ≤ Kf := le_max_of_le_right (mul_nonneg hKh0 hKh0)
    have hKt0 : ∀ b e, 0 ≤ Kt b e := fun b e => by positivity
    refine ⟨max (∑ b, ∑ e, Kt b e) (1 / lam), le_max_of_le_right (by positivity),
      fun S a c => ?_⟩
    have ha := S.a_nonneg
    have hW := S.isOpen_W
    have hzW := S.z_mem_W hlam
    have hWn := S.W_mem_nhds hlam
    have hhc : ∀ a c, Ctrl (S.ginv a c) S.z S.a Kh t := fun a c =>
      (hK S a c).monoK ha (le_max_left _ _)
    have hh0 : ∀ a c, ‖S.ginv a c S.z‖ ≤ Kh := fun a c =>
      (S.norm_ginv_z_le hlam a c).trans (le_max_right _ _)
    have hhs := S.ginv_contDiffOn
    have hps : ∀ b e, ContDiffOn ℝ ∞ (fun y => S.ginv a b y * S.ginv e c y) S.W :=
      fun b e => (hhs a b).mul (hhs e c)
    have hds : ∀ b e, ContDiffOn ℝ ∞ (fun y => evalBC b e (fderiv ℝ S.G y)) S.W :=
      fun b e => (S.dG_clm_contDiffOn (evalBC b e)).mono S.W_subset
    have hprod : ∀ b e, Ctrl (fun y => S.ginv a b y * S.ginv e c y) S.z S.a Kf t := by
      intro b e
      have h := Ctrl.bilin (ContinuousLinearMap.mul ℝ ℝ) hW hzW (hhs a b) (hhs e c) ha hKh0
        hKh0 (hhc a b) (hhc e c) (hh0 e c)
      exact (h.monoK ha (le_max_left _ _)).congr (Eventually.of_forall fun y => by simp)
    have hp0 : ∀ b e, ‖S.ginv a b S.z * S.ginv e c S.z‖ ≤ Kf := fun b e => by
      rw [norm_mul]
      exact (mul_le_mul (hh0 a b) (hh0 e c) (norm_nonneg _) hKh0).trans (le_max_right _ _)
    have hdc : ∀ b e, Ctrl (fun y => evalBC b e (fderiv ℝ S.G y)) S.z S.a
        (‖evalBC b e‖ * (|B| + 1)) t := fun b e =>
      (S.ctrl_dG_clm hk (evalBC b e)).mono ha (by positivity) (by omega)
    have hterm : ∀ b e, Ctrl (fun y => (S.ginv a b y * S.ginv e c y) •
        evalBC b e (fderiv ℝ S.G y)) S.z S.a (Kt b e) t := by
      intro b e
      have h := Ctrl.bilin' (ContinuousLinearMap.lsmul ℝ ℝ) hW hzW (hps b e) (hds b e) ha hKf0
        (by positivity) (hprod b e) (hdc b e) (hp0 b e)
      exact h.congr (Eventually.of_forall fun y => by simp)
    have hsum : Ctrl (fun y => -∑ b, ∑ e, (S.ginv a b y * S.ginv e c y) •
        evalBC b e (fderiv ℝ S.G y)) S.z S.a (∑ b, ∑ e, Kt b e) t := by
      refine (Ctrl.sum Finset.univ (fun b _ => ?_) fun b _ =>
        Ctrl.sum Finset.univ (fun e _ => ?_) fun e _ => hterm b e).neg
      · exact ContDiffAt.sum fun e _ => ((hps b e).smul (hds b e)).contDiffAt hWn
      · exact ((hps b e).smul (hds b e)).contDiffAt hWn
    have hder : (fun y => -∑ b, ∑ e, (S.ginv a b y * S.ginv e c y) •
        evalBC b e (fderiv ℝ S.G y)) =ᶠ[𝓝 S.z] fderiv ℝ (S.ginv a c) := by
      filter_upwards [hWn] with y hy
      exact (S.fderiv_ginv hy a c).symm
    exact Ctrl.succ ha (hsum.congr hder) (S.norm_ginv_z_le hlam a c)

/-- **Control of the tower components.** For `t ≤ k` and `l + t ≤ k`, the components `τ_{l,ι}`
are controlled to order `t`, uniformly over the data: by induction on `t`, from the component
tower identity `fderiv_tau`, the Leibniz rule and `ginv_stage`. Only `∂^{t-1} Γ` can contain
`∂^k G`, and only when `t = k`, `l = 0`. -/
theorem tau_stage (hlam : 0 < lam) (hk : 0 < k) : ∀ t ≤ k, ∃ K, 0 ≤ K ∧
    ∀ S : Setup d k lam B, ∀ l, l + t ≤ k → ∀ ι : Fin (l + 4) → Fin d,
      Ctrl (S.tau l ι) S.z S.a K t := by
  obtain ⟨Kh, hKh0, hKh⟩ := ginv_stage (B := B) hlam hk k le_rfl
  set Kτ := (|B| + 1) ^ (k + 5) with hKτ
  have hKτ0 : 0 ≤ Kτ := by positivity
  set Kh' := max Kh (1 / lam) with hKh'
  have hKh'0 : 0 ≤ Kh' := le_max_of_le_left hKh0
  set Cπ := ∑ b : Fin d, ‖ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ with hCπ
  set Cχ := ∑ b : Fin d, ∑ c : Fin d, ‖christ b c‖ with hCχ
  have hCπ0 : 0 ≤ Cπ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCχ0 : 0 ≤ Cχ :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => norm_nonneg (christ b c)
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Kτ, hKτ0, fun S l hl ι =>
      Ctrl.zero_of S.a_nonneg hKτ0 (S.tau_base hk l (by omega) ι)⟩
  | succ t ih =>
    intro ht
    obtain ⟨K, hK0, hK⟩ := ih (by omega)
    set Kt := max K Kτ with hKt
    have hKt0 : 0 ≤ Kt := le_max_of_le_left hK0
    set Kf := max (‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ t * (Kh' * Kt)) (Kh' * Kt) with hKf
    have hKf0 : 0 ≤ Kf := le_max_of_le_right (mul_nonneg hKh'0 hKt0)
    set KB := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
      2 ^ t * (Kf * (Cχ * (|B| + 1))) with hKB
    have hKB0 : 0 ≤ KB := by positivity
    set KD := (d : ℝ) * (Cπ * Kt) + ((k : ℝ) + 4) * ((d : ℝ) * ((d : ℝ) * KB)) with hKD
    have hKD0 : 0 ≤ KD := by positivity
    refine ⟨max KD Kτ, le_max_of_le_right hKτ0, fun S l hl ι => ?_⟩
    have ha := S.a_nonneg
    have hW := S.isOpen_W
    have hzW := S.z_mem_W hlam
    have hWn := S.W_mem_nhds hlam
    have hτc : ∀ l', l' + t ≤ k → ∀ ι' : Fin (l' + 4) → Fin d,
        Ctrl (S.tau l' ι') S.z S.a Kt t := fun l' hl' ι' =>
      (hK S l' hl' ι').monoK ha (le_max_left _ _)
    have hτ0 : ∀ l', l' ≤ k → ∀ ι' : Fin (l' + 4) → Fin d, ‖S.tau l' ι' S.z‖ ≤ Kt :=
      fun l' hl' ι' => (S.tau_base hk l' hl' ι').trans (le_max_right _ _)
    have hτs : ∀ l' (ι' : Fin (l' + 4) → Fin d), ContDiffOn ℝ ∞ (S.tau l' ι') S.W :=
      fun l' ι' => (S.tau_contDiffOn l' ι').mono S.W_subset
    have hhc : ∀ a c, Ctrl (S.ginv a c) S.z S.a Kh' t := fun a c =>
      ((hKh S a c).mono ha hKh0 (by omega)).monoK ha (le_max_left _ _)
    have hh0 : ∀ a c, ‖S.ginv a c S.z‖ ≤ Kh' := fun a c =>
      (S.norm_ginv_z_le hlam a c).trans (le_max_right _ _)
    have hhs := S.ginv_contDiffOn
    -- the first sum
    have hAs : ∀ b, ContDiffOn ℝ ∞ (fun y => S.tau (l + 1) (Fin.cons b ι) y •
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) S.W :=
      fun b => (hτs _ _).smul contDiffOn_const
    have hA : Ctrl (fun y => ∑ b, S.tau (l + 1) (Fin.cons b ι) y •
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) S.z S.a
        ((d : ℝ) * (Cπ * Kt)) t := by
      have h := Ctrl.sum_univ (fun b => (hAs b).contDiffAt hWn) fun b =>
        ((((hτc (l + 1) (by omega) (Fin.cons b ι)).clm
          (ContinuousLinearMap.toSpanSingleton ℝ
            (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
          ((hτs _ _).contDiffAt hWn)).monoK ha
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun b : Fin d => ‖ContinuousLinearMap.toSpanSingleton ℝ
              (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ b)) hKt0)).congr
          (Eventually.of_forall fun _ => by simp))
      exact h.monoK ha (le_of_eq (by rw [Fintype.card_fin]))
    -- the second sum
    have hps : ∀ r a c, ContDiffOn ℝ ∞
        (fun y => S.ginv a c y * S.tau l (Function.update ι r a) y) S.W :=
      fun r a c => (hhs a c).mul (hτs l (Function.update ι r a))
    have hχs : ∀ r c, ContDiffOn ℝ ∞ (fun y => christ (ι r) c (fderiv ℝ S.G y)) S.W :=
      fun r c => (S.dG_clm_contDiffOn (christ (ι r) c)).mono S.W_subset
    have hBs : ∀ r a c, ContDiffOn ℝ ∞ (fun y => (S.ginv a c y *
        S.tau l (Function.update ι r a) y) • christ (ι r) c (fderiv ℝ S.G y)) S.W :=
      fun r a c => (hps r a c).smul (hχs r c)
    have hterm : ∀ r a c, Ctrl (fun y => (S.ginv a c y *
        S.tau l (Function.update ι r a) y) • christ (ι r) c (fderiv ℝ S.G y)) S.z S.a KB t := by
      intro r a c
      have hp : Ctrl (fun y => S.ginv a c y * S.tau l (Function.update ι r a) y)
          S.z S.a Kf t := by
        have h := Ctrl.bilin (ContinuousLinearMap.mul ℝ ℝ) hW hzW (hhs a c)
          (hτs l (Function.update ι r a)) ha hKh'0 hKt0 (hhc a c)
          (hτc l (by omega) (Function.update ι r a)) (hτ0 l (by omega) (Function.update ι r a))
        exact (h.monoK ha (le_max_left _ _)).congr (Eventually.of_forall fun _ => by simp)
      have hp0 : ‖S.ginv a c S.z * S.tau l (Function.update ι r a) S.z‖ ≤ Kf := by
        rw [norm_mul]
        exact (mul_le_mul (hh0 a c) (hτ0 l (by omega) (Function.update ι r a)) (norm_nonneg _)
          hKh'0).trans
          (le_max_right _ _)
      have hχ : Ctrl (fun y => christ (ι r) c (fderiv ℝ S.G y)) S.z S.a
          (Cχ * (|B| + 1)) t :=
        ((S.ctrl_dG_clm hk (christ (ι r) c)).mono ha (by positivity) (by omega)).monoK ha
          (mul_le_mul_of_nonneg_right
            (le_double_sum (fun b c => ‖christ b c‖) (fun b c => norm_nonneg (christ b c)) (ι r) c)
            (by positivity))
      have h := Ctrl.bilin' (ContinuousLinearMap.lsmul ℝ ℝ) hW hzW (hps r a c) (hχs r c) ha
        hKf0 (by positivity) hp hχ hp0
      exact h.congr (Eventually.of_forall fun _ => by simp)
    have hBsum : Ctrl (fun y => ∑ r, ∑ a, ∑ c, (S.ginv a c y *
        S.tau l (Function.update ι r a) y) • christ (ι r) c (fderiv ℝ S.G y)) S.z S.a
        (((k : ℝ) + 4) * ((d : ℝ) * ((d : ℝ) * KB))) t := by
      have h := Ctrl.sum_univ
        (fun r => ContDiffAt.sum fun a _ => ContDiffAt.sum fun c _ => (hBs r a c).contDiffAt hWn)
        fun r => Ctrl.sum_univ
          (fun a => ContDiffAt.sum fun c _ => (hBs r a c).contDiffAt hWn)
          fun a => Ctrl.sum_univ (fun c => (hBs r a c).contDiffAt hWn) fun c => hterm r a c
      refine h.monoK ha ?_
      simp only [Fintype.card_fin]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast
      have : (l : ℝ) ≤ k := by exact_mod_cast (by omega : l ≤ k)
      linarith
    have hsum := Ctrl.add
      (ContDiffAt.sum fun b _ => (hAs b).contDiffAt hWn)
      (ContDiffAt.sum fun r _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun c _ =>
        (hBs r a c).contDiffAt hWn) hA hBsum
    have hder : (fun y => ∑ b, S.tau (l + 1) (Fin.cons b ι) y •
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
        ∑ r, ∑ a, ∑ c, (S.ginv a c y * S.tau l (Function.update ι r a) y) •
          christ (ι r) c (fderiv ℝ S.G y)) =ᶠ[𝓝 S.z] fderiv ℝ (S.tau l ι) := by
      filter_upwards [S.hV.mem_nhds S.hz] with y hy
      exact (S.fderiv_tau ι hy).symm
    exact Ctrl.succ ha (hsum.congr hder) (S.tau_base hk l (by omega) ι)

namespace Setup

variable (S : Setup d k lam B)

/-- The components `R(e_b, e_e)` of the Ricci tensor. -/
def rc (b e : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ := fun y => S.R y (eb d b) (eb d e)

theorem rc_eq {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S.V) (b e : Fin d) :
    S.rc b e y = ∑ a, ∑ c, S.ginv a c y * S.tau 0 ![a, b, e, c] y := by
  simp only [rc, S.hcon y hy, tau, ginv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext i
  fin_cases i <;> rfl

end Setup

/-- **The growth estimate for `k ≥ 1`**: `‖∂^k R(z)‖ ≤ K (1 + ‖∂^k G(z)‖)`, uniformly, from
`R(e_b, e_e) = ∑ G^{ac} τ_{0,(a,b,e,c)}` (Leibniz, `ginv_stage`, `tau_stage`). -/
theorem R_stage (hlam : 0 < lam) (hk : 0 < k) : ∃ K, 0 ≤ K ∧
    ∀ S : Setup d k lam B, ‖iteratedFDeriv ℝ k S.R S.z‖ ≤ K * (1 + S.a) := by
  obtain ⟨Kh, hKh0, hKh⟩ := ginv_stage (B := B) hlam hk k le_rfl
  obtain ⟨Kk, hKk0, hKk⟩ := tau_stage (B := B) hlam hk k le_rfl
  set Kτ := (|B| + 1) ^ (k + 5) with hKτ
  have hKτ0 : 0 ≤ Kτ := by positivity
  set Kh' := max Kh (1 / lam) with hKh'
  have hKh'0 : 0 ≤ Kh' := le_max_of_le_left hKh0
  set Kt := max Kk Kτ with hKt
  have hKt0 : 0 ≤ Kt := le_max_of_le_left hKk0
  set KP := ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ k * (Kh' * Kt) with hKP
  have hKP0 : 0 ≤ KP := by positivity
  set Cδ := ∑ b : Fin d, ∑ e : Fin d,
    ‖ContinuousLinearMap.toSpanSingleton ℝ (delta (d := d) b e)‖ with hCδ
  have hCδ0 : 0 ≤ Cδ := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun e _ =>
    norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (delta (d := d) b e))
  refine ⟨(d : ℝ) * ((d : ℝ) * (Cδ * ((d : ℝ) * ((d : ℝ) * KP)))), by positivity,
    fun S => ?_⟩
  have ha := S.a_nonneg
  have hW := S.isOpen_W
  have hzW := S.z_mem_W hlam
  have hWn := S.W_mem_nhds hlam
  have hhs := S.ginv_contDiffOn
  have hτs : ∀ ι : Fin (0 + 4) → Fin d, ContDiffOn ℝ ∞ (S.tau 0 ι) S.W :=
    fun ι => (S.tau_contDiffOn 0 ι).mono S.W_subset
  have hps : ∀ b e a c, ContDiffOn ℝ ∞
      (fun y => S.ginv a c y * S.tau 0 ![a, b, e, c] y) S.W :=
    fun b e a c => (hhs a c).mul (hτs _)
  have hterm : ∀ b e a c, Ctrl (fun y => S.ginv a c y * S.tau 0 ![a, b, e, c] y)
      S.z S.a KP k := by
    intro b e a c
    have h := Ctrl.bilin (ContinuousLinearMap.mul ℝ ℝ) hW hzW (hhs a c) (hτs ![a, b, e, c]) ha
      hKh'0 hKt0 ((hKh S a c).monoK ha (le_max_left _ _))
      ((hKk S 0 (by omega) ![a, b, e, c]).monoK ha (le_max_left _ _))
      ((S.tau_base hk 0 (by omega) ![a, b, e, c]).trans (le_max_right _ _))
    exact h.congr (Eventually.of_forall fun _ => by simp)
  have hsum : ∀ b e, ContDiffAt ℝ ∞
      (fun y => ∑ a, ∑ c, S.ginv a c y * S.tau 0 ![a, b, e, c] y) S.z := fun b e =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun c _ => (hps b e a c).contDiffAt hWn
  have hrc_ev : ∀ b e, (fun y => ∑ a, ∑ c, S.ginv a c y * S.tau 0 ![a, b, e, c] y)
      =ᶠ[𝓝 S.z] S.rc b e := fun b e => by
    filter_upwards [S.hV.mem_nhds S.hz] with y hy
    exact (S.rc_eq hy b e).symm
  have hrcd : ∀ b e, ContDiffAt ℝ ∞ (S.rc b e) S.z := fun b e =>
    (hsum b e).congr_of_eventuallyEq (hrc_ev b e).symm
  have hrc : ∀ b e, Ctrl (S.rc b e) S.z S.a ((d : ℝ) * ((d : ℝ) * KP)) k := by
    intro b e
    have h := Ctrl.sum_univ (fun a => ContDiffAt.sum fun c _ => (hps b e a c).contDiffAt hWn)
      fun a => Ctrl.sum_univ (fun c => (hps b e a c).contDiffAt hWn) fun c => hterm b e a c
    exact (h.monoK ha (le_of_eq (by rw [Fintype.card_fin]))).congr (hrc_ev b e)
  have hRd : ∀ b e, ContDiffAt ℝ ∞
      (fun y => ContinuousLinearMap.toSpanSingleton ℝ (delta (d := d) b e) (S.rc b e y)) S.z :=
    fun b e => (ContinuousLinearMap.toSpanSingleton ℝ (delta b e)).contDiff.contDiffAt.comp
      S.z (hrcd b e)
  have hR : Ctrl S.R S.z S.a
      ((d : ℝ) * ((d : ℝ) * (Cδ * ((d : ℝ) * ((d : ℝ) * KP))))) k := by
    have h := Ctrl.sum_univ (fun b => ContDiffAt.sum fun e _ => hRd b e) fun b =>
      Ctrl.sum_univ (fun e => hRd b e) fun e =>
        ((hrc b e).clm (ContinuousLinearMap.toSpanSingleton ℝ (delta b e)) (hrcd b e)).monoK ha
          (mul_le_mul_of_nonneg_right (le_double_sum
            (fun b e => ‖ContinuousLinearMap.toSpanSingleton ℝ (delta (d := d) b e)‖)
            (fun b e => norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ
              (delta (d := d) b e))) b e) (by positivity))
    refine (h.monoK ha (le_of_eq (by rw [Fintype.card_fin]))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Setup.rc]
    exact (bilin_eq_sum_delta (S.R y)).symm
  have h := hR k le_rfl
  have hw : wt S.a k k = 1 + S.a := by unfold wt; simp
  rwa [hw] at h

/-- **The case `k = 0`**: `R(z)(v, w)` is the `G(z)`-trace of `T_0(z)(·, v, w, ·)`, bounded by
`d B |v|_G |w|_G` (`abs_trace_inv_mul_le_card_mul`). -/
theorem R_zero (hlam : 0 < lam) (S : Setup d 0 lam B) :
    ‖S.R S.z‖ ≤ d * max B 0 * ‖S.G S.z‖ := by
  set G0 := S.G S.z with hG0
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  set Gm := gm G0 with hGm
  set Qm : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a c => S.T 0 S.z ![eb d a, v, w, eb d c] with hQm
  set Bm : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (Qm + Qmᵀ) with hBm
  have hBe : ∀ a c, Bm a c = 1 / 2 * (Qm a c + Qm c a) := fun a c => by
    simp [hBm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
    ring
  set sv := Real.sqrt (G0 v v) with hsv
  set sw := Real.sqrt (G0 w w) with hsw
  have hsv0 : 0 ≤ sv := Real.sqrt_nonneg _
  have hsw0 : 0 ≤ sw := Real.sqrt_nonneg _
  set β := max B 0 * (sv * sw) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hGXX : ∀ X : EuclideanSpace ℝ (Fin d), 0 ≤ G0 X X := fun X =>
    (mul_nonneg hlam.le (sq_nonneg _)).trans (S.hlow X)
  have hGt : Gmᵀ = Gm := by
    ext a c
    simp only [Matrix.transpose_apply, hGm, gm, Matrix.of_apply]
    exact S.hsym _ _
  have hGh : Gm.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hGt]
  have hBh : Bm.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a c
    rw [Matrix.transpose_apply, hBe, hBe, add_comm]
  have hpd : Gm.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hGh, fun x hx => ?_⟩
    rw [quad_gm]
    have hX : (∑ a, x a • eb d a) ≠ 0 := by
      intro hX
      apply hx
      funext b
      have := congrArg (fun Y : EuclideanSpace ℝ (Fin d) => Y b) hX
      simp only [sum_smul_eb_apply] at this
      simpa using this
    have h1 := S.hlow (∑ a, x a • eb d a)
    have h2 : 0 < ‖∑ a, x a • eb d a‖ := norm_pos_iff.2 hX
    nlinarith [mul_pos hlam (pow_pos h2 2)]
  have hTq : ∀ x : Fin d → ℝ, |star x ⬝ᵥ (Bm *ᵥ x)| ≤
      β * G0 (∑ a, x a • eb d a) (∑ c, x c • eb d c) := by
    intro x
    set X := ∑ a, x a • eb d a with hX
    have hq : star x ⬝ᵥ (Bm *ᵥ x) = S.T 0 S.z ![X, v, w, X] := by
      rw [hX, T4_expand, quad_eq]
      have hs : ∑ a, ∑ c, x a * x c * Qm c a = ∑ a, ∑ c, x a * x c * Qm a c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      calc ∑ a, ∑ c, x a * Bm a c * x c
          = 1 / 2 * (∑ a, ∑ c, x a * x c * Qm a c) + 1 / 2 * (∑ a, ∑ c, x a * x c * Qm c a) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hBe]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a, ∑ c, x a * x c * Qm a c := by rw [hs]; ring
        _ = _ := by simp only [hQm, Matrix.of_apply]
    rw [hq]
    have h := S.hTb 0 le_rfl ![X, v, w, X]
    have hp : ∏ a : Fin (0 + 4), Real.sqrt (G0 (![X, v, w, X] a) (![X, v, w, X] a)) =
        Real.sqrt (G0 X X) * sv * sw * Real.sqrt (G0 X X) := by
      rw [Fin.prod_univ_four]; rfl
    rw [hp] at h
    have hXX : Real.sqrt (G0 X X) * Real.sqrt (G0 X X) = G0 X X :=
      Real.mul_self_sqrt (hGXX X)
    refine h.trans ?_
    have hm : 0 ≤ G0 X X * (sv * sw) := mul_nonneg (hGXX X) (mul_nonneg hsv0 hsw0)
    calc B * (Real.sqrt (G0 X X) * sv * sw * Real.sqrt (G0 X X))
        = B * ((Real.sqrt (G0 X X) * Real.sqrt (G0 X X)) * (sv * sw)) := by ring
      _ = B * (G0 X X * (sv * sw)) := by rw [hXX]
      _ ≤ max B 0 * (G0 X X * (sv * sw)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hm
      _ = β * G0 X X := by rw [hβ]; ring
  have hpsd : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (β • Gm + σ • Bm).PosSemidef := by
    intro σ hσ
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, hGh.eq, hBh.eq, star_trivial, star_trivial]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, quad_gm]
      have h := hTq x
      rcases hσ with rfl | rfl
      · have := (abs_le.1 h).1; linarith
      · have := (abs_le.1 h).2; linarith
  have htr := RicciFlow.Analysis.Matrix.abs_trace_inv_mul_le_card_mul hpd
    (by simpa [sub_eq_add_neg] using hpsd (-1) (Or.inr rfl))
    (by simpa using hpsd 1 (Or.inl rfl))
  have hR : S.R S.z v w = Matrix.trace (Gm⁻¹ * Bm) := by
    rw [S.hcon S.z S.hz v w]
    have hHs : ∀ a c, Gm⁻¹ c a = Gm⁻¹ a c := fun a c => by
      have := congrFun (congrFun (Matrix.transpose_nonsing_inv Gm) a) c
      rw [hGt, Matrix.transpose_apply] at this
      exact this
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hBe]
    have hs : ∑ a, ∑ c, Gm⁻¹ a c * Qm c a = ∑ a, ∑ c, Gm⁻¹ a c * Qm a c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [hHs]
    calc ∑ a, ∑ c, gramInv (S.G S.z) a c * S.T 0 S.z ![eb d a, v, w, eb d c]
        = ∑ a, ∑ c, Gm⁻¹ a c * Qm a c := rfl
      _ = 1 / 2 * (∑ a, ∑ c, Gm⁻¹ a c * Qm c a) + 1 / 2 * (∑ a, ∑ c, Gm⁻¹ a c * Qm a c) := by
          rw [hs]; ring
      _ = ∑ a, ∑ c, Gm⁻¹ a c * (1 / 2 * (Qm c a + Qm a c)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have hvw : sv * sw ≤ ‖G0‖ * ‖v‖ * ‖w‖ := by
    have hv := (G0).le_opNorm₂ v v
    have hw := (G0).le_opNorm₂ w w
    rw [Real.norm_eq_abs] at hv hw
    have hv' := (le_abs_self _).trans hv
    have hw' := (le_abs_self _).trans hw
    rw [hsv, hsw, ← Real.sqrt_mul (hGXX v)]
    calc Real.sqrt (G0 v v * G0 w w) ≤ Real.sqrt ((‖G0‖ * ‖v‖ * ‖w‖) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have := mul_le_mul hv' hw' (hGXX w) (by positivity)
            nlinarith)
      _ = ‖G0‖ * ‖v‖ * ‖w‖ := Real.sqrt_sq (by positivity)
  rw [Real.norm_eq_abs, hR]
  refine htr.trans ?_
  simp only [Fintype.card_fin]
  calc (d : ℝ) * β = d * max B 0 * (sv * sw) := by rw [hβ]; ring
    _ ≤ d * max B 0 * (‖G0‖ * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hvw (by positivity)
    _ = d * max B 0 * ‖G0‖ * ‖v‖ * ‖w‖ := by ring

end SetupSec

/-- **The Euclidean growth estimate** (`TowerRicciGrowthStatement`; Hamilton 1995, Lemma 2.4). -/
theorem towerRicciGrowth : TowerRicciGrowthStatement := by
  intro d k lam B hlam
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨d * max B 0, by positivity, ?_⟩
    intro G T R V z hV hz hG hT htow hcon hsym hlow hGb hTb
    have h := R_zero hlam ⟨G, T, R, V, z, hV, hz, hG, hT, htow, hcon, hsym, hlow, hGb, hTb⟩
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    refine h.trans ?_
    have : (0 : ℝ) ≤ d * max B 0 := by positivity
    nlinarith [norm_nonneg (G z)]
  · obtain ⟨K, hK0, hK⟩ := R_stage (d := d) (B := B) hlam hk
    exact ⟨K, hK0, fun G T R V z hV hz hG hT htow hcon hsym hlow hGb hTb =>
      hK ⟨G, T, R, V, z, hV, hz, hG, hT, htow, hcon, hsym, hlow, hGb, hTb⟩⟩

end RicciFlow.Analysis.Heat.TowerRicciGrowth
