/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section16
public import Mathlib.Analysis.PSeries

/-!
# Forward and backward sums on a stopped interval (Section 16, Lemma `lem:two-sums`)

This file proves `GenericTypeI.LemTwoSumsStatement` (`paper/generic-type-i.tex`, Section 16,
lines 20095--20183, Lemma `lem:two-sums`), unconditionally and with standard Lean axioms only.

## Proof structure
1. **Weight propagation (`twoSums_weight_forward`, `twoSums_weight_backward`):**
   for `W(s) = γ e^{λs} + B e^{s - F_*}` with `γ > 0`, `B ≥ 0`, and `0 ≤ λ ≤ 1`,
   `e^{λ(s - u)} W(u) ≤ W(s)` for `u ≤ s` and `e^{s - u} W(u) ≤ W(s)` for `u ≥ s`.
2. **Forward and backward block telescoping (`twoSums_forward_telescope`,
   `twoSums_backward_telescope`):**
   exact induction expressing `v m - flow (t m - t 0) (v 0)` as a forward sum over `j < m` and
   `a m - e^{t m - t N} a N` as a backward sum over `m ≤ j < N`.
3. **Weighted absorption (`lem_two_sums_telescoping`):**
   letting `N_* = max_{0 ≤ m ≤ N} (‖v m‖ + |a m|) / W(t m)`, the disjointness of `[0, m)` and
   `[m, N)` yields `N_* ≤ M_J + Cblk (N_* + 1) σ_J`; for `σ_J ≤ σ₀ := 1 / (2 Cblk)`, absorption
   gives `N_* ≤ 3 M_J` and the difference bound `4 Cblk M_J σ_J W(t m)`.
4. **Iterated limit (`lem_two_sums_iterated_limit`):**
   superlinear stretched-exponential decay `x^p exp(A x - c x^α) → 0` for `α = 2m > 1` gives
   both summability of the early-tail series and vanishing of the `γ ↓ 0` late-block bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace GenericTypeI

/-! ## Part 1: Weight propagation and discrete telescoping -/

/-- Positivity of the scale `d(s) = γ e^{λ s}` for `γ > 0`. -/
lemma sec16ScaleFun_pos {gam lam s : ℝ} (hgam : 0 < gam) :
    0 < sec16ScaleFun gam lam s := by
  unfold sec16ScaleFun
  positivity

/-- Positivity of the combined weight `W(s) = d(s) + B e^{s - F_*}`. -/
lemma twoSums_weight_pos {gam lam B Fstar s : ℝ} (hgam : 0 < gam) (hB : 0 ≤ B) :
    0 < sec16ScaleFun gam lam s + B * Real.exp (s - Fstar) := by
  have hd : 0 < sec16ScaleFun gam lam s := sec16ScaleFun_pos hgam
  have h2 : 0 ≤ B * Real.exp (s - Fstar) := mul_nonneg hB (Real.exp_pos _).le
  linarith

/-- Forward weight inequality (`paper/generic-type-i.tex`, line 20160):
for `u ≤ s` and `λ ≤ 1`, `e^{λ (s - u)} W(u) ≤ W(s)`. -/
lemma twoSums_weight_forward {gam lam B Fstar u s : ℝ}
    (_hgam : 0 < gam) (hB : 0 ≤ B) (hlam1 : lam ≤ 1) (hus : u ≤ s) :
    Real.exp (lam * (s - u)) * (sec16ScaleFun gam lam u + B * Real.exp (u - Fstar)) ≤
      sec16ScaleFun gam lam s + B * Real.exp (s - Fstar) := by
  unfold sec16ScaleFun
  rw [mul_add]
  have h1 : Real.exp (lam * (s - u)) * (gam * Real.exp (lam * u)) =
      gam * Real.exp (lam * s) := by
    rw [← mul_assoc, mul_comm (Real.exp (lam * (s - u))) gam, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 : Real.exp (lam * (s - u)) * (B * Real.exp (u - Fstar)) ≤
      B * Real.exp (s - Fstar) := by
    rw [← mul_assoc, mul_comm (Real.exp (lam * (s - u))) B, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- Backward weight inequality (`paper/generic-type-i.tex`, line 20160):
for `u ≥ s` and `λ ≤ 1`, `e^{s - u} W(u) ≤ W(s)`. -/
lemma twoSums_weight_backward {gam lam B Fstar u s : ℝ}
    (hgam : 0 < gam) (_hB : 0 ≤ B) (hlam1 : lam ≤ 1) (hsu : s ≤ u) :
    Real.exp (s - u) * (sec16ScaleFun gam lam u + B * Real.exp (u - Fstar)) ≤
      sec16ScaleFun gam lam s + B * Real.exp (s - Fstar) := by
  unfold sec16ScaleFun
  rw [mul_add]
  have h1 : Real.exp (s - u) * (gam * Real.exp (lam * u)) ≤
      gam * Real.exp (lam * s) := by
    rw [← mul_assoc, mul_comm (Real.exp (s - u)) gam, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hgam.le
    apply Real.exp_le_exp.mpr
    nlinarith
  have h2 : Real.exp (s - u) * (B * Real.exp (u - Fstar)) =
      B * Real.exp (s - Fstar) := by
    rw [← mul_assoc, mul_comm (Real.exp (s - u)) B, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

/-- Monotonicity of a partition on `0 ≤ i ≤ j ≤ N`. -/
lemma twoSums_partition_mono {N : ℕ} {t : ℕ → ℝ}
    (hstep : ∀ j : ℕ, j < N → t j ≤ t (j + 1)) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → t i ≤ t j := by
  intro i j hij hjN
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      exact (ih hik (Nat.le_of_succ_le hjN)).trans (hstep k (Nat.lt_of_succ_le hjN))
    · exact le_rfl

/-- Forward telescoping identity for the tensor row `v`. -/
lemma twoSums_forward_telescope {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (flow : ℝ → 𝓗 →L[ℝ] 𝓗)
    (hflow0 : flow 0 = ContinuousLinearMap.id ℝ 𝓗)
    (hsemi : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → ∀ x : 𝓗,
      flow r₁ (flow r₂ x) = flow (r₁ + r₂) x)
    {N : ℕ} {t : ℕ → ℝ} (hstep : ∀ j : ℕ, j < N → t j ≤ t (j + 1))
    (v Zv : ℕ → 𝓗)
    (hv : ∀ j : ℕ, j < N → v (j + 1) = flow (t (j + 1) - t j) (v j) + Zv j) :
    ∀ m : ℕ, m ≤ N →
      v m - flow (t m - t 0) (v 0) =
        ∑ j ∈ Finset.range m, flow (t m - t (j + 1)) (Zv j) := by
  intro m hm
  induction m with
  | zero =>
    simp [hflow0]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hm
    have hk_le : k ≤ N := Nat.le_of_lt hkN
    have hdt : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (hstep k hkN)
    have htk0 : 0 ≤ t k - t 0 :=
      sub_nonneg.mpr (twoSums_partition_mono hstep 0 k (Nat.zero_le k) hk_le)
    have hrec := hv k hkN
    have hih := ih hk_le
    have hvk : v k = flow (t k - t 0) (v 0) +
        ∑ j ∈ Finset.range k, flow (t k - t (j + 1)) (Zv j) :=
      eq_add_of_sub_eq' (by simpa [add_comm] using hih)
    rw [hrec, hvk, map_add, map_sum, hsemi _ _ hdt htk0 (v 0)]
    have hsum_t : (t (k + 1) - t k) + (t k - t 0) = t (k + 1) - t 0 := by ring
    rw [hsum_t, Finset.sum_range_succ, sub_self, hflow0, ContinuousLinearMap.id_apply]
    have hsum_eq :
        ∑ j ∈ Finset.range k,
          flow (t (k + 1) - t k) (flow (t k - t (j + 1)) (Zv j)) =
        ∑ j ∈ Finset.range k, flow (t (k + 1) - t (j + 1)) (Zv j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have htkj : 0 ≤ t k - t (j + 1) :=
        sub_nonneg.mpr (twoSums_partition_mono hstep (j + 1) k hj1 hk_le)
      rw [hsemi _ _ hdt htkj (Zv j)]
      congr 1
      ring
    rw [hsum_eq]
    abel

/-- Backward telescoping identity for the scalar row `a`. -/
lemma twoSums_backward_telescope {N : ℕ} (t a Za : ℕ → ℝ)
    (ha : ∀ j : ℕ, j < N → a (j + 1) = Real.exp (t (j + 1) - t j) * a j + Za j) :
    ∀ m : ℕ, m ≤ N →
      Real.exp (t m - t N) * a N - a m =
        ∑ j ∈ Finset.Ico m N, Real.exp (t m - t (j + 1)) * Za j := by
  intro m hm
  have hterm : ∀ j ∈ Finset.Ico m N,
      Real.exp (t m - t (j + 1)) * Za j =
        Real.exp (t m - t (j + 1)) * a (j + 1) - Real.exp (t m - t j) * a j := by
    intro j hj
    have hjN : j < N := (Finset.mem_Ico.mp hj).2
    have hstep := ha j hjN
    have hexp : Real.exp (t m - t (j + 1)) * Real.exp (t (j + 1) - t j) =
        Real.exp (t m - t j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (t m - t (j + 1)) * Za j
          = Real.exp (t m - t (j + 1)) * (a (j + 1) - Real.exp (t (j + 1) - t j) * a j) := by
            rw [hstep]; ring
      _ = Real.exp (t m - t (j + 1)) * a (j + 1) -
            (Real.exp (t m - t (j + 1)) * Real.exp (t (j + 1) - t j)) * a j := by ring
      _ = Real.exp (t m - t (j + 1)) * a (j + 1) - Real.exp (t m - t j) * a j := by
            rw [hexp]
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ → ℝ := fun j => Real.exp (t m - t j) * a j
  have htel : ∀ k : ℕ, m ≤ k →
      ∑ j ∈ Finset.Ico m k, (f (j + 1) - f j) = f k - f m := by
    intro k hk
    induction k with
    | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hk
      subst hm0
      simp
    | succ r ih =>
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · have hmr : m ≤ r := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hmr, ih hmr]
        ring
      · simp
  have hres := htel N hm
  simpa [f] using hres.symm

/-- Part 1 of `lem:two-sums`: weighted telescoping and absorption on `[J, F_*]`. -/
theorem lem_two_sums_telescoping (Cblk : ℝ) (hCblk : 0 < Cblk) :
    ∃ σ0 C : ℝ, 0 < σ0 ∧ 0 < C ∧
      ∀ (𝓗 : Type) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
        (gam lam : ℝ) (flow : ℝ → 𝓗 →L[ℝ] 𝓗)
        (N : ℕ) (t : ℕ → ℝ) (v Zv : ℕ → 𝓗) (a Za b eps : ℕ → ℝ),
        0 < gam → 0 ≤ lam → lam ≤ 1 →
        flow 0 = ContinuousLinearMap.id ℝ 𝓗 →
        (∀ r : ℝ, 0 ≤ r → ‖flow r‖ ≤ Real.exp (lam * r)) →
        (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → ∀ x : 𝓗,
          flow r₁ (flow r₂ x) = flow (r₁ + r₂) x) →
        (∀ j : ℕ, j < N → t j ≤ t (j + 1)) →
        (∀ j : ℕ, j < N → 0 ≤ b j ∧ 0 ≤ eps j) →
        (∀ j : ℕ, j < N →
          v (j + 1) = flow (t (j + 1) - t j) (v j) + Zv j ∧
          a (j + 1) = Real.exp (t (j + 1) - t j) * a j + Za j ∧
          ‖Zv j‖ + |Za j| ≤ Cblk * b j * (‖v j‖ + |a j|) + Cblk * eps j) →
        let σJ := ∑ j ∈ Finset.range N, (b j + eps j / sec16ScaleFun gam lam (t j))
        let W : ℝ → ℝ := fun s =>
          sec16ScaleFun gam lam s + |a N| * Real.exp (s - t N)
        let MJ := 1 + ‖v 0‖ / sec16ScaleFun gam lam (t 0)
        σJ ≤ σ0 →
          (∀ m : ℕ, m ≤ N →
            ‖v m‖ + |a m| ≤ C * MJ * W (t m)) ∧
          (∀ m : ℕ, m ≤ N →
            ‖v m - flow (t m - t 0) (v 0)‖ +
              |a m - Real.exp (t m - t N) * a N| ≤ C * MJ * σJ * W (t m)) := by
  refine ⟨1 / (2 * Cblk), max 3 (4 * Cblk), by positivity, by positivity, ?_⟩
  intro 𝓗 _ _ gam lam flow N t v Zv a Za b eps hgam hlam0 hlam1 hflow0 hflow_bd hsemi
    hstep hbe hrec σJ W MJ hσ
  have hWpos : ∀ s : ℝ, 0 < W s := fun s => twoSums_weight_pos hgam (abs_nonneg (a N))
  have hd_le_W : ∀ s : ℝ, sec16ScaleFun gam lam s ≤ W s := fun s => by
    change sec16ScaleFun gam lam s ≤
      sec16ScaleFun gam lam s + |a N| * Real.exp (s - t N)
    linarith [mul_nonneg (abs_nonneg (a N)) (Real.exp_pos (s - t N)).le]
  have hMJ_ge_one : 1 ≤ MJ := by
    change 1 ≤ 1 + ‖v 0‖ / sec16ScaleFun gam lam (t 0)
    have hq : 0 ≤ ‖v 0‖ / sec16ScaleFun gam lam (t 0) :=
      div_nonneg (norm_nonneg _) (sec16ScaleFun_pos hgam).le
    linarith
  have hσ_nonneg : 0 ≤ σJ := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    exact add_nonneg (hbe j hjN).1
      (div_nonneg (hbe j hjN).2 (sec16ScaleFun_pos hgam).le)
  let qval : ℕ → ℝ := fun m => (‖v m‖ + |a m|) / W (t m)
  have hS_ne : (Finset.range (N + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let Nstar : ℝ := (Finset.range (N + 1)).sup' hS_ne qval
  have hNstar_ge : ∀ m : ℕ, m ≤ N → qval m ≤ Nstar := fun m hm =>
    Finset.le_sup' qval (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hNstar_nonneg : 0 ≤ Nstar := by
    have h0 : 0 ≤ qval 0 :=
      div_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) (hWpos (t 0)).le
    exact h0.trans (hNstar_ge 0 (Nat.zero_le N))
  have hNstar_mul : ∀ j : ℕ, j ≤ N → ‖v j‖ + |a j| ≤ Nstar * W (t j) := fun j hj =>
    (div_le_iff₀ (hWpos (t j))).mp (hNstar_ge j hj)
  have hZ_bd : ∀ j : ℕ, j < N →
      ‖Zv j‖ + |Za j| ≤
        Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j) := by
    intro j hjN
    have h1 := (hrec j hjN).2.2
    have h2 : ‖v j‖ + |a j| ≤ Nstar * W (t j) := hNstar_mul j (Nat.le_of_lt hjN)
    have hdj : 0 < sec16ScaleFun gam lam (t j) := sec16ScaleFun_pos hgam
    have h3 : eps j = (eps j / sec16ScaleFun gam lam (t j)) * sec16ScaleFun gam lam (t j) := by
      field_simp [ne_of_gt hdj]
    have h4 : eps j ≤ (eps j / sec16ScaleFun gam lam (t j)) * W (t j) := by
      calc
        eps j = (eps j / sec16ScaleFun gam lam (t j)) * sec16ScaleFun gam lam (t j) := h3
        _ ≤ (eps j / sec16ScaleFun gam lam (t j)) * W (t j) :=
            mul_le_mul_of_nonneg_left (hd_le_W (t j)) (div_nonneg (hbe j hjN).2 hdj.le)
    have h5 : Cblk * b j * (‖v j‖ + |a j|) ≤
        Cblk * b j * (Nstar * W (t j)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hCblk.le (hbe j hjN).1)
    have h6 : Cblk * eps j ≤
        Cblk * ((eps j / sec16ScaleFun gam lam (t j)) * W (t j)) :=
      mul_le_mul_of_nonneg_left h4 hCblk.le
    have h7 : Cblk * b j * (Nstar * W (t j)) +
        Cblk * ((eps j / sec16ScaleFun gam lam (t j)) * W (t j)) ≤
        Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j) := by
      have hW0 : 0 ≤ W (t j) := (hWpos (t j)).le
      have hb0 : 0 ≤ b j := (hbe j hjN).1
      have he0 : 0 ≤ eps j / sec16ScaleFun gam lam (t j) :=
        div_nonneg (hbe j hjN).2 hdj.le
      nlinarith [mul_nonneg hb0 hW0, mul_nonneg (mul_nonneg hNstar_nonneg he0) hW0]
    linarith
  have hdiff_bd : ∀ m : ℕ, m ≤ N →
      ‖v m - flow (t m - t 0) (v 0)‖ + |a m - Real.exp (t m - t N) * a N| ≤
        Cblk * (Nstar + 1) * σJ * W (t m) := by
    intro m hm
    have hv_tel := twoSums_forward_telescope flow hflow0 hsemi hstep v Zv
      (fun j hj => (hrec j hj).1) m hm
    have ha_tel := twoSums_backward_telescope t a Za
      (fun j hj => (hrec j hj).2.1) m hm
    have hv_est : ‖v m - flow (t m - t 0) (v 0)‖ ≤
        ∑ j ∈ Finset.range m,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m) := by
      rw [hv_tel]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjm : j < m := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjm hm
      have hdt : 0 ≤ t m - t (j + 1) :=
        sub_nonneg.mpr (twoSums_partition_mono hstep (j + 1) m (Nat.succ_le_of_lt hjm) hm)
      have htjm : t j ≤ t m := twoSums_partition_mono hstep j m (Nat.le_of_lt hjm) hm
      have hstepj : t j ≤ t (j + 1) := hstep j hjN
      have hnorm : ‖flow (t m - t (j + 1)) (Zv j)‖ ≤
          Real.exp (lam * (t m - t j)) * ‖Zv j‖ := by
        calc
          ‖flow (t m - t (j + 1)) (Zv j)‖
              ≤ ‖flow (t m - t (j + 1))‖ * ‖Zv j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Real.exp (lam * (t m - t (j + 1))) * ‖Zv j‖ :=
              mul_le_mul_of_nonneg_right (hflow_bd _ hdt) (norm_nonneg _)
          _ ≤ Real.exp (lam * (t m - t j)) * ‖Zv j‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              apply Real.exp_le_exp.mpr
              nlinarith
      have hZle : ‖Zv j‖ ≤
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j) :=
        le_trans (le_add_of_nonneg_right (abs_nonneg (Za j))) (hZ_bd j hjN)
      have hwf := twoSums_weight_forward (B := |a N|) (Fstar := t N)
        hgam (abs_nonneg _) hlam1 htjm
      have hcoef : 0 ≤ Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) :=
        mul_nonneg (mul_nonneg hCblk.le (by linarith))
          (add_nonneg (hbe j hjN).1 (div_nonneg (hbe j hjN).2 (sec16ScaleFun_pos hgam).le))
      calc
        ‖flow (t m - t (j + 1)) (Zv j)‖
            ≤ Real.exp (lam * (t m - t j)) *
                (Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j)) :=
              hnorm.trans (mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le)
        _ = Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) *
              (Real.exp (lam * (t m - t j)) * W (t j)) := by ring
        _ ≤ Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m) :=
              mul_le_mul_of_nonneg_left hwf hcoef
    have ha_est : |a m - Real.exp (t m - t N) * a N| ≤
        ∑ j ∈ Finset.Ico m N,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m) := by
      rw [abs_sub_comm, ha_tel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hjN : j < N := (Finset.mem_Ico.mp hj).2
      have htmj : t m ≤ t j := twoSums_partition_mono hstep m j hmj (Nat.le_of_lt hjN)
      have hstepj : t j ≤ t (j + 1) := hstep j hjN
      have habs : |Real.exp (t m - t (j + 1)) * Za j| ≤
          Real.exp (t m - t j) * |Za j| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        linarith
      have hZle : |Za j| ≤
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j) :=
        le_trans (le_add_of_nonneg_left (norm_nonneg (Zv j))) (hZ_bd j hjN)
      have hwb := twoSums_weight_backward (B := |a N|) (Fstar := t N)
        hgam (abs_nonneg _) hlam1 htmj
      have hcoef : 0 ≤ Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) :=
        mul_nonneg (mul_nonneg hCblk.le (by linarith))
          (add_nonneg (hbe j hjN).1 (div_nonneg (hbe j hjN).2 (sec16ScaleFun_pos hgam).le))
      calc
        |Real.exp (t m - t (j + 1)) * Za j|
            ≤ Real.exp (t m - t j) *
                (Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t j)) :=
              habs.trans (mul_le_mul_of_nonneg_left hZle (Real.exp_pos _).le)
        _ = Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) *
              (Real.exp (t m - t j) * W (t j)) := by ring
        _ ≤ Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m) :=
              mul_le_mul_of_nonneg_left hwb hcoef
    have hsplit :
        (∑ j ∈ Finset.range m,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m)) +
        (∑ j ∈ Finset.Ico m N,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m)) =
        ∑ j ∈ Finset.range N,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm
    have hfactor :
        (∑ j ∈ Finset.range N,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m)) =
        Cblk * (Nstar + 1) * σJ * W (t m) := by
      change (∑ j ∈ Finset.range N,
          Cblk * (Nstar + 1) * (b j + eps j / sec16ScaleFun gam lam (t j)) * W (t m)) =
        Cblk * (Nstar + 1) *
          (∑ j ∈ Finset.range N, (b j + eps j / sec16ScaleFun gam lam (t j))) * W (t m)
      rw [Finset.mul_sum, Finset.sum_mul]
    linarith
  have hhom_bd : ∀ m : ℕ, m ≤ N →
      ‖flow (t m - t 0) (v 0)‖ + |Real.exp (t m - t N) * a N| ≤ MJ * W (t m) := by
    intro m hm
    have ht0m : 0 ≤ t m - t 0 :=
      sub_nonneg.mpr (twoSums_partition_mono hstep 0 m (Nat.zero_le m) hm)
    have hfv : ‖flow (t m - t 0) (v 0)‖ ≤
        (‖v 0‖ / sec16ScaleFun gam lam (t 0)) * W (t m) := by
      have h1 : ‖flow (t m - t 0) (v 0)‖ ≤
          Real.exp (lam * (t m - t 0)) * ‖v 0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hflow_bd _ ht0m) (norm_nonneg _))
      have hd0 : 0 < sec16ScaleFun gam lam (t 0) := sec16ScaleFun_pos hgam
      have h2 : Real.exp (lam * (t m - t 0)) * sec16ScaleFun gam lam (t 0) =
          sec16ScaleFun gam lam (t m) := by
        unfold sec16ScaleFun
        rw [← mul_assoc, mul_comm (Real.exp (lam * (t m - t 0))) gam, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have h3 : Real.exp (lam * (t m - t 0)) * ‖v 0‖ =
          (‖v 0‖ / sec16ScaleFun gam lam (t 0)) * sec16ScaleFun gam lam (t m) := by
        rw [← h2]
        field_simp [ne_of_gt hd0]
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hd_le_W (t m))
        (div_nonneg (norm_nonneg _) hd0.le))
    have hfa : |Real.exp (t m - t N) * a N| ≤ W (t m) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      change |a N| * Real.exp (t m - t N) ≤
        sec16ScaleFun gam lam (t m) + |a N| * Real.exp (t m - t N)
      linarith [sec16ScaleFun_pos (gam := gam) (lam := lam) (s := t m) hgam]
    change ‖flow (t m - t 0) (v 0)‖ + |Real.exp (t m - t N) * a N| ≤
      (1 + ‖v 0‖ / sec16ScaleFun gam lam (t 0)) * W (t m)
    linarith
  have hNstar_step : Nstar ≤ MJ + Cblk * (Nstar + 1) * σJ := by
    refine Finset.sup'_le hS_ne qval fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    change (‖v m‖ + |a m|) / W (t m) ≤ MJ + Cblk * (Nstar + 1) * σJ
    rw [div_le_iff₀ (hWpos (t m))]
    have hv_tri : ‖v m‖ ≤ ‖v m - flow (t m - t 0) (v 0)‖ + ‖flow (t m - t 0) (v 0)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (v m - flow (t m - t 0) (v 0)) (flow (t m - t 0) (v 0))
    have ha_tri : |a m| ≤ |a m - Real.exp (t m - t N) * a N| + |Real.exp (t m - t N) * a N| := by
      simpa [sub_add_cancel] using
        abs_add_le (a m - Real.exp (t m - t N) * a N) (Real.exp (t m - t N) * a N)
    linarith [hdiff_bd m hmN, hhom_bd m hmN]
  have hCσ : Cblk * σJ ≤ 1 / 2 := by
    have h1 : Cblk * σJ ≤ Cblk * (1 / (2 * Cblk)) :=
      mul_le_mul_of_nonneg_left hσ hCblk.le
    have h2 : Cblk * (1 / (2 * Cblk)) = 1 / 2 := by
      field_simp [ne_of_gt hCblk]
    linarith
  have hNstar_le : Nstar ≤ 3 * MJ := by
    have h1 : Cblk * (Nstar + 1) * σJ = (Cblk * σJ) * (Nstar + 1) := by ring
    have h2 : (Cblk * σJ) * (Nstar + 1) ≤ (1 / 2) * (Nstar + 1) :=
      mul_le_mul_of_nonneg_right hCσ (by linarith)
    linarith
  constructor
  · intro m hm
    have h1 : ‖v m‖ + |a m| ≤ Nstar * W (t m) := hNstar_mul m hm
    have h2 : Nstar ≤ max 3 (4 * Cblk) * MJ := by
      have h3 : (3 : ℝ) ≤ max 3 (4 * Cblk) := le_max_left _ _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (hWpos (t m)).le)
  · intro m hm
    have h1 := hdiff_bd m hm
    have h2 : Cblk * (Nstar + 1) ≤ max 3 (4 * Cblk) * MJ := by
      have h4 : 4 * Cblk ≤ max 3 (4 * Cblk) := le_max_right _ _
      nlinarith
    have h3 : Cblk * (Nstar + 1) * σJ ≤ max 3 (4 * Cblk) * MJ * σJ :=
      mul_le_mul_of_nonneg_right h2 hσ_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (hWpos (t m)).le)

/-! ## Part 2: Superlinear stretched-exponential decay and the iterated limit -/

/-- Superlinear stretched-exponential decay: for `c > 0` and `α > 1`,
`x^p exp(A x - c x^α) → 0` as `x → +∞`. -/
lemma tendsto_rpow_mul_exp_sub_rpow_atTop (p A c α : ℝ) (hc : 0 < c) (hα : 1 < α) :
    Tendsto (fun x : ℝ => x ^ p * Real.exp (A * x - c * x ^ α)) atTop (𝓝 0) := by
  have hα1 : 0 < α - 1 := by linarith
  have hlin : ∀ᶠ x : ℝ in atTop, A * x - c * x ^ α ≤ -x := by
    have hrpow : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop atTop :=
      tendsto_rpow_atTop hα1
    have h1 : ∀ᶠ x : ℝ in atTop, (|A| + 1) / c ≤ x ^ (α - 1) :=
      hrpow.eventually (eventually_ge_atTop _)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hsplit : x ^ α = x * x ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hxpos, Real.rpow_one]
    have hcx : (|A| + 1) * x ≤ c * x ^ α := by
      rw [hsplit]
      have hmul : |A| + 1 ≤ c * x ^ (α - 1) := by
        simpa [mul_comm] using (div_le_iff₀ hc).mp hx
      have hmul' : (|A| + 1) * x ≤ (c * x ^ (α - 1)) * x :=
        mul_le_mul_of_nonneg_right hmul hxpos.le
      linarith
    have hAx : A * x ≤ |A| * x := mul_le_mul_of_nonneg_right (le_abs_self A) hxpos.le
    linarith
  let k : ℕ := Nat.ceil (max p 0)
  have hpk : p ≤ (k : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hdom : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    exact mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.exp_pos _).le
  · filter_upwards [hlin, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hrpow_le : x ^ p ≤ x ^ k := by
      rw [← Real.rpow_natCast x k]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hpk
    have hexp_le : Real.exp (A * x - c * x ^ α) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr hx
    exact mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le (pow_nonneg hxpos.le k)

/-- Summability of the stretched-exponential early-tail series `n^q exp(A n - c n^α)` on `ℕ`. -/
lemma summable_stretched_exp_nat (q A c α : ℝ) (hc : 0 < c) (hα : 1 < α) :
    Summable (fun n : ℕ => (n : ℝ) ^ q * Real.exp (A * (n : ℝ) - c * (n : ℝ) ^ α)) := by
  have hdecay : Tendsto (fun x : ℝ =>
      x ^ q * Real.exp ((A + 1 / 2) * x - c * x ^ α)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_sub_rpow_atTop q (A + 1 / 2) c α hc hα
  have hsmall : ∀ᶠ x : ℝ in atTop,
      x ^ q * Real.exp ((A + 1 / 2) * x - c * x ^ α) ≤ 1 :=
    hdecay.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hgeom : Summable (fun n : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsmall_nat := tendsto_natCast_atTop_atTop.eventually hsmall
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hsmall_nat
  rw [← summable_nat_add_iff N0]
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff N0).mpr hgeom)
  · intro n
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n + N0)) q) (Real.exp_pos _).le
  · intro n
    have hn := hN0 (n + N0) (Nat.le_add_left N0 n)
    have hexp_split :
        Real.exp (A * ((n + N0 : ℕ) : ℝ) - c * ((n + N0 : ℕ) : ℝ) ^ α) =
          Real.exp ((A + 1 / 2) * ((n + N0 : ℕ) : ℝ) - c * ((n + N0 : ℕ) : ℝ) ^ α) *
            Real.exp (-(1 / 2 : ℝ) * ((n + N0 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_pow : Real.exp (-(1 / 2 : ℝ) * ((n + N0 : ℕ) : ℝ)) =
        (Real.exp (-(1 / 2 : ℝ))) ^ (n + N0) := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [hexp_split, hexp_pow, ← mul_assoc]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hn (pow_nonneg (Real.exp_pos _).le (n + N0))

/-- Part 2 of `lem:two-sums`: the iterated limit `lim_{J→∞} limsup_{γ↓0} sup σ_J = 0`. -/
theorem lem_two_sums_iterated_limit
    (P m E lam a0 Kratio c q Ctail : ℝ) (Kmult : ℕ) (δ : ℝ → ℝ)
    (hP : 1 < P) (hm : 1 / 2 < m) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1)
    (ha0 : 0 < a0) (ha0E : a0 * E < 1) (hKratio : 0 < Kratio) (hc : 0 < c)
    (hq : 0 ≤ q) (hCtail : 0 ≤ Ctail)
    (hδ : Tendsto (fun γ : ℝ => (a0 * Real.log (1 / γ)) ^ 2 * δ γ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J0 : ℝ, 1 ≤ J0 ∧ ∀ J : ℝ, J0 ≤ J →
      ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
        let S := a0 * Real.log (1 / γ)
        let F := Kratio * S
        ∀ (N : ℕ) (t b eps : ℕ → ℝ),
          t 0 = J → t N ≤ F →
          (∀ j : ℕ, j < N → t j ≤ t (j + 1)) →
          (∀ n : ℕ, ((Finset.range N).filter (fun j =>
            (n : ℝ) ≤ t j ∧ t j < (n : ℝ) + 1)).card ≤ Kmult) →
          (∀ j : ℕ, j < N → t j < S →
            b j + eps j / sec16ScaleFun γ lam (t j) ≤
              Ctail * ((t j) ^ (-P) +
                (1 + t j) ^ q * Real.exp ((E - lam) * t j - c * (t j) ^ (2 * m)))) →
          (∑ j ∈ (Finset.range N).filter (fun j => S ≤ t j),
            (b j + eps j / sec16ScaleFun γ lam (t j))) ≤
            Ctail * (γ * Real.exp (E * S) + F * S * δ γ +
              F * S ^ q * Real.exp (-c * S ^ (2 * m)) / γ) →
          (∑ j ∈ Finset.range N, (b j + eps j / sec16ScaleFun γ lam (t j))) < ε := by
  -- Step 1: Build the summable integer-bin majorant `g n` for the early blocks.
  let Cbin : ℝ := (3 : ℝ) ^ q * Real.exp |E - lam|
  let g : ℕ → ℝ := fun n =>
    (Kmult : ℝ) * Ctail * ((n : ℝ) ^ (-P) +
      Cbin * ((n : ℝ) ^ q * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))))
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n => by
    have h1 : 0 ≤ (n : ℝ) ^ (-P) := Real.rpow_nonneg (Nat.cast_nonneg n) (-P)
    have h2 : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg (Nat.cast_nonneg n) q
    have hCbin : 0 ≤ Cbin := by positivity
    positivity
  have hg_sum : Summable g := by
    have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-P)) := by
      have h := Real.summable_nat_rpow_inv.mpr hP
      refine h.congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have he_sum : Summable (fun n : ℕ =>
        (n : ℝ) ^ q * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))) :=
      summable_stretched_exp_nat q (E - lam) c (2 * m) hc (by linarith)
    exact (hp_sum.add (he_sum.mul_left Cbin)).mul_left ((Kmult : ℝ) * Ctail)
  -- Choose `M0 ≥ 1` so that the tail `∑' n, g (n + M0) < ε / 2`.
  have htail_lim : Tendsto (fun M : ℕ => ∑' n : ℕ, g (n + M)) atTop (𝓝 0) := by
    have hpart : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, g k) atTop (𝓝 (∑' k : ℕ, g k)) :=
      hg_sum.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun M : ℕ => (∑' k : ℕ, g k) - ∑ k ∈ Finset.range M, g k)
        atTop (𝓝 ((∑' k : ℕ, g k) - ∑' k : ℕ, g k)) :=
      tendsto_const_nhds.sub hpart
    rw [sub_self] at hsub
    refine hsub.congr fun M => ?_
    have heq := hg_sum.sum_add_tsum_nat_add M
    linarith
  have htail_ev : ∀ᶠ M : ℕ in atTop, ∑' n : ℕ, g (n + M) < ε / 2 :=
    htail_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨M0, hM0_ge, hM0_lt⟩ : ∃ M0 : ℕ, 1 ≤ M0 ∧ ∑' n : ℕ, g (n + M0) < ε / 2 := by
    have hboth := htail_ev.and (eventually_ge_atTop 1)
    obtain ⟨M0, hlt, h1⟩ := hboth.exists
    exact ⟨M0, h1, hlt⟩
  -- Step 2: Show the `γ ↓ 0` late-block upper bound tends to `0`.
  have hS_atTop : Tendsto (fun γ : ℝ => a0 * Real.log (1 / γ)) (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun γ : ℝ => 1 / γ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp hinv).const_mul_atTop ha0
  have hterm1 : Tendsto (fun γ : ℝ => γ * Real.exp (E * (a0 * Real.log (1 / γ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hexp_pos : 0 < 1 - a0 * E := by linarith
    have hrpow : Tendsto (fun γ : ℝ => γ ^ (1 - a0 * E)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (1 - a0 * E)) 0 :=
        Real.continuousAt_rpow_const 0 (1 - a0 * E) (Or.inr hexp_pos.le)
      have h0 : (0 : ℝ) ^ (1 - a0 * E) = 0 := Real.zero_rpow (ne_of_gt hexp_pos)
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have h1 : E * (a0 * Real.log (1 / γ)) = -(a0 * E) * Real.log γ := by
      rw [one_div, Real.log_inv]
      ring
    calc
      γ ^ (1 - a0 * E) = γ ^ ((1 : ℝ) + -(a0 * E)) := by rw [sub_eq_add_neg]
      _ = γ ^ (1 : ℝ) * γ ^ (-(a0 * E)) := Real.rpow_add hγ _ _
      _ = γ * Real.exp (Real.log γ * (-(a0 * E))) := by
            rw [Real.rpow_one, Real.rpow_def_of_pos hγ]
      _ = γ * Real.exp (E * (a0 * Real.log (1 / γ))) := by
            rw [h1, mul_comm (Real.log γ)]
  have hterm2 : Tendsto (fun γ : ℝ =>
      Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) * δ γ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hδ.const_mul Kratio
    rw [mul_zero] at h
    refine h.congr fun γ => ?_
    ring
  have hterm3 : Tendsto (fun γ : ℝ =>
      Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) ^ q *
        Real.exp (-c * (a0 * Real.log (1 / γ)) ^ (2 * m)) / γ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbase :=
      (tendsto_rpow_mul_exp_sub_rpow_atTop (q + 1) (1 / a0) c (2 * m) hc (by linarith)).comp
        hS_atTop
    have hmul := hbase.const_mul Kratio
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    have hSpos : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), 0 < a0 * Real.log (1 / γ) :=
      hS_atTop.eventually (eventually_gt_atTop 0)
    filter_upwards [self_mem_nhdsWithin, hSpos] with γ (hγ : 0 < γ) hS
    dsimp only [Function.comp_apply]
    set S := a0 * Real.log (1 / γ)
    have hinv_eq : 1 / γ = Real.exp ((1 / a0) * S) := by
      have harg : (1 / a0) * S = Real.log (1 / γ) := by
        dsimp [S]
        field_simp [ne_of_gt ha0]
      rw [harg, Real.exp_log (by positivity)]
    have hSpow : S ^ (q + 1) = S * S ^ q := by
      rw [Real.rpow_add hS, Real.rpow_one, mul_comm]
    have hexp_eq : Real.exp ((1 / a0) * S - c * S ^ (2 * m)) =
        Real.exp ((1 / a0) * S) * Real.exp (-c * S ^ (2 * m)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hSpow, hexp_eq, ← hinv_eq]
    field_simp [ne_of_gt hγ]
  have hlate_lim : Tendsto (fun γ : ℝ =>
      Ctail * (γ * Real.exp (E * (a0 * Real.log (1 / γ))) +
        Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) * δ γ +
        Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) ^ q *
          Real.exp (-c * (a0 * Real.log (1 / γ)) ^ (2 * m)) / γ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((hterm1.add hterm2).add hterm3).const_mul Ctail
    simpa using h
  have hlate_ev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      Ctail * (γ * Real.exp (E * (a0 * Real.log (1 / γ))) +
        Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) * δ γ +
        Kratio * (a0 * Real.log (1 / γ)) * (a0 * Real.log (1 / γ)) ^ q *
          Real.exp (-c * (a0 * Real.log (1 / γ)) ^ (2 * m)) / γ) < ε / 2 :=
    hlate_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))
  -- Step 3: Put early and late bounds together for any `J ≥ M0`.
  refine ⟨(M0 : ℝ), by exact_mod_cast hM0_ge, fun J hJ => ?_⟩
  filter_upwards [hlate_ev] with γ hγ_late
  intro S F N t b eps ht0 htN hstep hmult hearly hlate
  let term : ℕ → ℝ := fun j => b j + eps j / sec16ScaleFun γ lam (t j)
  let earlySet : Finset ℕ := (Finset.range N).filter (fun j => t j < S)
  let lateSet : Finset ℕ := (Finset.range N).filter (fun j => S ≤ t j)
  have hsplit : ∑ j ∈ Finset.range N, term j =
      (∑ j ∈ lateSet, term j) + (∑ j ∈ earlySet, term j) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => S ≤ t j) term).symm
    simpa only [lateSet, earlySet, not_le] using h
  have hlate_lt : ∑ j ∈ lateSet, term j < ε / 2 :=
    lt_of_le_of_lt hlate hγ_late
  -- Bound `∑ j ∈ earlySet, term j` by integer bins `n ∈ [M0, Kmax)`.
  let Kmax : ℕ := Nat.floor (max F J) + 1
  have hmaps : ∀ j ∈ earlySet, Nat.floor (t j) ∈ Finset.Ico M0 Kmax := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hJt : J ≤ t j := by
      rw [← ht0]
      exact twoSums_partition_mono hstep 0 j (Nat.zero_le j) (Nat.le_of_lt hjN)
    have htF : t j ≤ F :=
      (twoSums_partition_mono hstep j N (Nat.le_of_lt hjN) le_rfl).trans htN
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · exact Nat.le_floor (hJ.trans hJt)
    · exact Nat.lt_succ_of_le (Nat.floor_mono (htF.trans (le_max_left F J)))
  have hearly_eq : ∑ j ∈ earlySet, term j =
      ∑ n ∈ Finset.Ico M0 Kmax,
        ∑ j ∈ earlySet.filter (fun j => Nat.floor (t j) = n), term j :=
    (Finset.sum_fiberwise_of_maps_to hmaps term).symm
  have hbin_le : ∀ n ∈ Finset.Ico M0 Kmax,
      (∑ j ∈ earlySet.filter (fun j => Nat.floor (t j) = n), term j) ≤ g n := by
    intro n hn
    have hn1 : 1 ≤ n := hM0_ge.trans (Finset.mem_Ico.mp hn).1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    let bin : Finset ℕ := earlySet.filter (fun j => Nat.floor (t j) = n)
    have hbin_sub : bin ⊆ (Finset.range N).filter (fun j =>
        (n : ℝ) ≤ t j ∧ t j < (n : ℝ) + 1) := by
      intro j hj
      have hj_early := (Finset.mem_filter.mp hj).1
      have hj_fl : Nat.floor (t j) = n := (Finset.mem_filter.mp hj).2
      have hj_rng := (Finset.mem_filter.mp hj_early).1
      have hjN : j < N := Finset.mem_range.mp hj_rng
      have ht_nonneg : 0 ≤ t j := by
        have h1 : (1 : ℝ) ≤ J := (by exact_mod_cast hM0_ge : (1 : ℝ) ≤ (M0 : ℝ)).trans hJ
        have h2 : J ≤ t j := by
          rw [← ht0]
          exact twoSums_partition_mono hstep 0 j (Nat.zero_le j) (Nat.le_of_lt hjN)
        linarith
      refine Finset.mem_filter.mpr ⟨hj_rng, ?_, ?_⟩
      · rw [← hj_fl]
        exact Nat.floor_le ht_nonneg
      · rw [← hj_fl]
        exact Nat.lt_floor_add_one (t j)
    have hcard : bin.card ≤ Kmult := (Finset.card_le_card hbin_sub).trans (hmult n)
    let bound : ℝ := Ctail * ((n : ℝ) ^ (-P) +
      Cbin * ((n : ℝ) ^ q * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))))
    have hbound_nonneg : 0 ≤ bound := by
      have h1 : 0 ≤ (n : ℝ) ^ (-P) := Real.rpow_nonneg (Nat.cast_nonneg n) (-P)
      have h2 : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg (Nat.cast_nonneg n) q
      have hCbin : 0 ≤ Cbin := by positivity
      positivity
    have hterm_le : ∀ j ∈ bin, term j ≤ bound := by
      intro j hj
      have hj_early := (Finset.mem_filter.mp hj).1
      have hj_sub := Finset.mem_filter.mp (hbin_sub hj)
      have hjN : j < N := Finset.mem_range.mp hj_sub.1
      have htjS : t j < S := (Finset.mem_filter.mp hj_early).2
      have hnt : (n : ℝ) ≤ t j := hj_sub.2.1
      have htn1 : t j < (n : ℝ) + 1 := hj_sub.2.2
      have h1 := hearly j hjN htjS
      have hp_le : (t j) ^ (-P) ≤ (n : ℝ) ^ (-P) :=
        Real.rpow_le_rpow_of_nonpos hnpos hnt (by linarith)
      have h1t_le : (1 + t j) ^ q ≤ (3 : ℝ) ^ q * (n : ℝ) ^ q := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hnpos.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hq
      have hrpow_m : (n : ℝ) ^ (2 * m) ≤ (t j) ^ (2 * m) :=
        Real.rpow_le_rpow hnpos.le hnt (by linarith)
      have hlin_u : (E - lam) * t j ≤ (E - lam) * (n : ℝ) + |E - lam| := by
        have hdiff : 0 ≤ t j - (n : ℝ) := by linarith
        have hdiff1 : t j - (n : ℝ) ≤ 1 := by linarith
        have hprod : (E - lam) * (t j - (n : ℝ)) ≤ |E - lam| * 1 := by
          calc
            (E - lam) * (t j - (n : ℝ)) ≤ |E - lam| * (t j - (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hdiff
            _ ≤ |E - lam| * 1 := mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
        linarith
      have hexp_le : Real.exp ((E - lam) * t j - c * (t j) ^ (2 * m)) ≤
          Real.exp |E - lam| * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hprod_le :
          (1 + t j) ^ q * Real.exp ((E - lam) * t j - c * (t j) ^ (2 * m)) ≤
            Cbin * ((n : ℝ) ^ q * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))) := by
        have hmul := mul_le_mul h1t_le hexp_le (Real.exp_pos _).le (by positivity)
        have hrew : ((3 : ℝ) ^ q * (n : ℝ) ^ q) *
            (Real.exp |E - lam| * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))) =
            Cbin * ((n : ℝ) ^ q * Real.exp ((E - lam) * (n : ℝ) - c * (n : ℝ) ^ (2 * m))) := by
          dsimp [Cbin]
          ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hp_le hprod_le) hCtail)
    calc
      ∑ j ∈ bin, term j ≤ ∑ _j ∈ bin, bound := Finset.sum_le_sum hterm_le
      _ = (bin.card : ℝ) * bound := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Kmult : ℝ) * bound :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hbound_nonneg
      _ = g n := by
          dsimp [g, bound]
          ring
  have hearly_le_tail : ∑ j ∈ earlySet, term j ≤ ∑' n : ℕ, g (n + M0) := by
    rw [hearly_eq]
    refine (Finset.sum_le_sum hbin_le).trans ?_
    have hshift : ∑ n ∈ Finset.Ico M0 Kmax, g n =
        ∑ k ∈ Finset.range (Kmax - M0), g (k + M0) := by
      rcases le_or_gt M0 Kmax with hle | hgt
      · have h1 := Finset.sum_Ico_eq_sum_range g M0 Kmax
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_comm]
      · simp [Finset.Ico_eq_empty_of_le (le_of_lt hgt), Nat.sub_eq_zero_of_le (le_of_lt hgt)]
    rw [hshift]
    have hsum_shift : Summable (fun k : ℕ => g (k + M0)) :=
      (summable_nat_add_iff M0).mpr hg_sum
    exact hsum_shift.sum_le_tsum (Finset.range (Kmax - M0)) (fun k _ => hg_nonneg (k + M0))
  have hearly_lt : ∑ j ∈ earlySet, term j < ε / 2 :=
    lt_of_le_of_lt hearly_le_tail hM0_lt
  linarith

/-- Unconditional proof of Lemma `lem:two-sums` (`paper/generic-type-i.tex`, Section 16,
lines 20122--20144). -/
theorem lem_two_sums : LemTwoSumsStatement :=
  ⟨lem_two_sums_telescoping, lem_two_sums_iterated_limit⟩

end GenericTypeI
