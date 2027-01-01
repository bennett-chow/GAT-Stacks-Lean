module

public import GenericTypeI.Statements.Section12

/-!
# Proofs of Section 12: packing clocks, weighted packing, and the 1D counterexample

This file proves the statements in `GenericTypeI.Statements.Section12`, which formalize
`paper/generic-type-i.tex`, lines 13060--13178.  The high-dimensional packing lemma is deduced
from the weighted packing estimate.  The one-dimensional lemma follows the manuscript's
contradiction argument.  The final construction exhibits a bounded continuous strictly
increasing function whose dense `G_delta` set of "bad" points has no prescribed limit with
bounded secant slopes.

All helper declarations are private; the public API consists of the five theorems required by
the packet.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set MeasureTheory
open scoped Topology ENNReal



private lemma coord_le_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x i

private lemma norm_le_sqrt_mul {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin k)) (h : ∀ i, |x i| ≤ c) :
    ‖x‖ ≤ Real.sqrt (k : ℝ) * c := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin k, ‖x i‖ ^ 2 ≤ (k : ℝ) * c ^ 2 := by
    have hstep : ∑ i : Fin k, ‖x i‖ ^ 2 ≤ ∑ _i : Fin k, c ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      have hi : |x i| ≤ c := h i
      have hx : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    simpa using hstep
  have hsqrt : Real.sqrt (∑ i : Fin k, ‖x i‖ ^ 2) ≤
      Real.sqrt ((k : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsum
  have heq : Real.sqrt ((k : ℝ) * c ^ 2) = Real.sqrt (k : ℝ) * c := by
    rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hc]
  exact hsqrt.trans_eq heq

private lemma abs_sub_lt_one_of_natFloor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Nat.floor a = Nat.floor b) : |a - b| < 1 := by
  have ha1 : (Nat.floor a : ℝ) ≤ a := Nat.floor_le ha
  have ha2 : a < (Nat.floor a : ℝ) + 1 := Nat.lt_floor_add_one a
  have hb1 : (Nat.floor b : ℝ) ≤ b := Nat.floor_le hb
  have hb2 : b < (Nat.floor b : ℝ) + 1 := Nat.lt_floor_add_one b
  rw [h] at ha1 ha2
  rw [abs_lt]
  constructor <;> linarith

private lemma box_count_le (M : ℝ) (hM : 0 ≤ M) (B t : ℕ) (ht : 1 ≤ t) :
    Nat.floor (2 * M * (t : ℝ) ^ B) + 1 ≤ (Nat.ceil (2 * M) + 1) * t ^ B := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpow : (1 : ℝ) ≤ (t : ℝ) ^ B := by
    induction B with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith [ih, ht1]
  have h2M : 2 * M ≤ (Nat.ceil (2 * M) : ℝ) := Nat.le_ceil _
  have hle : 2 * M * (t : ℝ) ^ B ≤ (Nat.ceil (2 * M) : ℝ) * (t : ℝ) ^ B :=
    mul_le_mul_of_nonneg_right h2M (by positivity)
  have hfloor : (Nat.floor (2 * M * (t : ℝ) ^ B) : ℝ) ≤
      (Nat.ceil (2 * M) : ℝ) * (t : ℝ) ^ B :=
    (Nat.floor_le (by positivity)).trans hle
  have hR : ((Nat.floor (2 * M * (t : ℝ) ^ B) + 1 : ℕ) : ℝ) ≤
      (((Nat.ceil (2 * M) + 1) * t ^ B : ℕ) : ℝ) := by
    push_cast
    have hcnonneg : (0 : ℝ) ≤ (Nat.ceil (2 * M) : ℝ) := by positivity
    nlinarith [hfloor, htpow, hcnonneg]
  exact_mod_cast hR

private lemma prod_box_count_lt {q L k : ℕ} (B : Fin q → ℕ) (M : Fin q → ℝ)
    (hM : ∀ i, 0 ≤ M i) (t : ℕ) (ht : 1 ≤ t)
    (hBsum : (∑ i, B i) < L * k)
    (htC : (∏ i, (Nat.ceil (2 * M i) + 1)) < t) :
    (∏ i, (Nat.floor (2 * M i * (t : ℝ) ^ (B i)) + 1)) < (t ^ L) ^ k := by
  have hle : ∀ i, Nat.floor (2 * M i * (t : ℝ) ^ (B i)) + 1 ≤
      (Nat.ceil (2 * M i) + 1) * t ^ (B i) :=
    fun i => box_count_le (M i) (hM i) (B i) t ht
  have hprod : (∏ i, (Nat.floor (2 * M i * (t : ℝ) ^ (B i)) + 1)) ≤
      (∏ i, (Nat.ceil (2 * M i) + 1)) * t ^ (∑ i, B i) := by
    calc (∏ i, (Nat.floor (2 * M i * (t : ℝ) ^ (B i)) + 1))
        ≤ ∏ i, ((Nat.ceil (2 * M i) + 1) * t ^ (B i)) :=
          Finset.prod_le_prod (fun i _ => hle i)
      _ = (∏ i, (Nat.ceil (2 * M i) + 1)) * t ^ (∑ i, B i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hstep : (∏ i, (Nat.ceil (2 * M i) + 1)) * t ^ (∑ i, B i) <
      t * t ^ (∑ i, B i) :=
    Nat.mul_lt_mul_of_pos_right htC (pow_pos htpos _)
  have hpow : t * t ^ (∑ i, B i) = t ^ ((∑ i, B i) + 1) := by
    rw [pow_succ']
  have hsum_succ : (∑ i, B i) + 1 ≤ L * k := by omega
  have hle_pow : t ^ ((∑ i, B i) + 1) ≤ t ^ (L * k) :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt htpos) hsum_succ
  have hfinal : t ^ (L * k) = (t ^ L) ^ k := by rw [pow_mul]
  calc (∏ i, (Nat.floor (2 * M i * (t : ℝ) ^ (B i)) + 1))
      ≤ (∏ i, (Nat.ceil (2 * M i) + 1)) * t ^ (∑ i, B i) := hprod
    _ < t ^ ((∑ i, B i) + 1) := by rwa [hpow] at hstep
    _ ≤ t ^ (L * k) := hle_pow
    _ = (t ^ L) ^ k := hfinal




private lemma exists_close_pair_w {k q m : ℕ}
    (F : EuclideanSpace ℝ (Fin k) → (Fin q → ℝ))
    (M : Fin q → ℝ) (hM : ∀ i, 0 ≤ M i)
    (w : Fin q → ℝ) (hw : ∀ i, 0 < w i)
    (X : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k))
    (hX : ∀ a i, |F (X a) i| ≤ M i)
    (hcard : (∏ i, (Nat.floor (2 * M i / w i) + 1)) < m ^ k) :
    ∃ a b : Fin k → Fin m, a ≠ b ∧
      ∀ i, |F (X b) i - F (X a) i| < w i := by
  classical
  let N : Fin q → ℕ := fun i => Nat.floor (2 * M i / w i) + 1
  let idx : (Fin k → Fin m) → ((i : Fin q) → Fin (N i)) := fun a i =>
    ⟨Nat.floor ((F (X a) i + M i) / w i), by
      have hle : (F (X a) i + M i) / w i ≤ 2 * M i / w i := by
        apply div_le_div_of_nonneg_right ?_ (le_of_lt (hw i))
        have := (abs_le.mp (hX a i)).2
        linarith
      have hmono : Nat.floor ((F (X a) i + M i) / w i) ≤
          Nat.floor (2 * M i / w i) := Nat.floor_mono hle
      exact Nat.lt_succ_of_le hmono⟩
  have hcard' : Fintype.card ((i : Fin q) → Fin (N i)) <
      Fintype.card (Fin k → Fin m) := by
    simpa [N, Fintype.card_pi, Fintype.card_fun, Nat.card_eq_fintype_card] using hcard
  obtain ⟨a, b, hab, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard'
  refine ⟨a, b, hab, ?_⟩
  intro i
  have hfloor : Nat.floor ((F (X a) i + M i) / w i) =
      Nat.floor ((F (X b) i + M i) / w i) :=
    congrArg Fin.val (congrFun hbox i)
  have ha_nonneg : 0 ≤ (F (X a) i + M i) / w i := by
    have := (abs_le.mp (hX a i)).1
    have hMi := hM i
    exact div_nonneg (by linarith) (le_of_lt (hw i))
  have hb_nonneg : 0 ≤ (F (X b) i + M i) / w i := by
    have := (abs_le.mp (hX b i)).1
    have hMi := hM i
    exact div_nonneg (by linarith) (le_of_lt (hw i))
  have habs : |((F (X b) i + M i) / w i) - ((F (X a) i + M i) / w i)| < 1 := by
    rw [abs_sub_comm]
    exact abs_sub_lt_one_of_natFloor_eq ha_nonneg hb_nonneg hfloor
  have hEq : ((F (X b) i + M i) / w i) - ((F (X a) i + M i) / w i) =
      (F (X b) i - F (X a) i) / w i := by ring
  rw [hEq, abs_div, abs_of_pos (hw i)] at habs
  rw [div_lt_iff₀ (hw i)] at habs
  simpa using habs





private lemma box_count_le_w (M : ℝ) (hM : 0 ≤ M) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    ((Nat.floor (2 * M / w) + 1 : ℕ) : ℝ) ≤ (Nat.ceil (2 * M + 1) : ℝ) * (1 / w) := by
  have hfloor : (Nat.floor (2 * M / w) : ℝ) ≤ 2 * M / w :=
    Nat.floor_le (by positivity)
  have hN : ((Nat.floor (2 * M / w) + 1 : ℕ) : ℝ) = (Nat.floor (2 * M / w) : ℝ) + 1 := by
    simp
  rw [hN]
  have hstep : 2 * M / w + 1 ≤ (2 * M + 1) / w := by
    rw [div_add' _ _ _ (ne_of_gt hw), div_le_div_iff_of_pos_right hw]
    linarith
  have hceil : 2 * M + 1 ≤ (Nat.ceil (2 * M + 1) : ℝ) := Nat.le_ceil _
  have hpos : 0 < 1 / w := by positivity
  calc (Nat.floor (2 * M / w) : ℝ) + 1 ≤ 2 * M / w + 1 := by linarith
    _ ≤ (2 * M + 1) / w := hstep
    _ ≤ (Nat.ceil (2 * M + 1) : ℝ) / w := by
        exact div_le_div_of_nonneg_right hceil (le_of_lt hw)
    _ = (Nat.ceil (2 * M + 1) : ℝ) * (1 / w) := by ring

private lemma box_prod_bound {q : ℕ} (M : Fin q → ℝ) (hM : ∀ i, 0 ≤ M i)
    (w : Fin q → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1) :
    (∏ i, ((Nat.floor (2 * M i / w i) + 1 : ℕ) : ℝ)) ≤
      (∏ i, (Nat.ceil (2 * M i + 1) : ℝ)) * (∏ i, (1 / w i)) := by
  calc (∏ i, ((Nat.floor (2 * M i / w i) + 1 : ℕ) : ℝ))
      ≤ ∏ i, ((Nat.ceil (2 * M i + 1) : ℝ) * (1 / w i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Nat.cast_nonneg _
        · intro i _
          exact box_count_le_w (M i) (hM i) (w i) (hw i) (hw1 i)
    _ = (∏ i, (Nat.ceil (2 * M i + 1) : ℝ)) * (∏ i, (1 / w i)) := by
        rw [Finset.prod_mul_distrib]




private lemma width_reciprocal {r : ℝ} (hr : 0 < r) {m n : ℕ} (hm : 0 < m) {d : ℝ} :
    1 / ((r / (2 * (m : ℝ))) ^ d / (n + 1 : ℝ)) =
      (n + 1 : ℝ) * (2 * (m : ℝ) / r) ^ d := by
  have hmpos : (0:ℝ) < 2 * (m:ℝ) := by positivity
  rw [one_div, inv_div]
  rw [Real.div_rpow (le_of_lt hr) (le_of_lt hmpos)]
  rw [Real.div_rpow (le_of_lt hmpos) (le_of_lt hr)]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hr d), ne_of_gt (Real.rpow_pos_of_pos hmpos d)]

private lemma exists_large_m {k q : ℕ} (M : Fin q → ℝ) (hM : ∀ i, 0 ≤ M i)
    {d : Fin q → ℝ} (hd : ∀ i, 0 < d i) (hsum : (∑ i, d i) < (k : ℝ))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧
      (∀ i, (r / (2 * (m : ℝ))) ^ (d i) / (n + 1 : ℝ) ≤ 1) ∧
      (∏ i, ((Nat.floor (2 * M i /
        ((r / (2 * (m : ℝ))) ^ (d i) / (n + 1 : ℝ))) + 1 : ℕ) : ℝ)) < (m : ℝ) ^ k := by
  classical
  let C : ℝ := ∏ i, (Nat.ceil (2 * M i + 1) : ℝ)
  let K0 : ℝ := (n + 1 : ℝ) ^ q * (2 / r) ^ (∑ i, d i)
  let K : ℝ := C * K0
  have hgap : 0 < (k : ℝ) - ∑ i, d i := by linarith
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ ((k : ℝ) - ∑ i, d i)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hevK : ∀ᶠ m : ℕ in atTop, K < (m : ℝ) ^ ((k : ℝ) - ∑ i, d i) := by
    obtain ⟨m0, hm0⟩ := (tendsto_atTop_atTop.mp htend) (K + 1)
    exact eventually_atTop.2 ⟨m0, fun m hm => lt_of_lt_of_le (by linarith) (hm0 m hm)⟩
  have hev : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ r / (2 * (m : ℝ)) ≤ 1 ∧
      K < (m : ℝ) ^ ((k : ℝ) - ∑ i, d i) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (Nat.ceil (r / 2) + 1), hevK]
      with m hm2 hmr hK
    refine ⟨hm2, ?_, hK⟩
    have hrle : r / 2 ≤ (Nat.ceil (r / 2) : ℝ) := Nat.le_ceil _
    have hmr' : (Nat.ceil (r / 2) + 1 : ℕ) ≤ m := hmr
    have hmr'' : (Nat.ceil (r / 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmr'
    have hmpos : (0:ℝ) < m := by positivity
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (m:ℝ))]
    nlinarith
  obtain ⟨m, hm⟩ := eventually_atTop.mp hev
  have hm2 : 2 ≤ m := (hm m le_rfl).1
  have hmr : r / (2 * (m : ℝ)) ≤ 1 := (hm m le_rfl).2.1
  have hK : K < (m : ℝ) ^ ((k : ℝ) - ∑ i, d i) := (hm m le_rfl).2.2
  refine ⟨m, hm2, ?_, ?_⟩
  · intro i
    have hbase_nonneg : 0 ≤ r / (2 * (m : ℝ)) := by positivity
    have hpow_le : (r / (2 * (m : ℝ))) ^ (d i) ≤ 1 :=
      Real.rpow_le_one hbase_nonneg hmr (le_of_lt (hd i))
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact div_le_one_of_le₀ (le_trans hpow_le hn1) (by positivity)
  · let w : Fin q → ℝ := fun i => (r / (2 * (m : ℝ))) ^ (d i) / (n + 1 : ℝ)
    have hw : ∀ i, 0 < w i := by
      intro i
      exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
    have hw1 : ∀ i, w i ≤ 1 := by
      intro i
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact div_le_one_of_le₀
        (le_trans (Real.rpow_le_one (by positivity) hmr (le_of_lt (hd i))) hn1)
        (by positivity)
    have hbound := box_prod_bound M hM w hw hw1
    have hw_eq : ∀ i, 1 / w i = (n + 1 : ℝ) * (2 * (m : ℝ) / r) ^ (d i) := by
      intro i
      exact width_reciprocal hr (by positivity) (d := d i)
    have hprod1 : (∏ i, (1 / w i)) =
        (n + 1 : ℝ) ^ q * (2 * (m : ℝ) / r) ^ (∑ i, d i) := by
      simp_rw [hw_eq]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_sum_of_pos (by positivity : (0:ℝ) < 2 * (m : ℝ) / r) d Finset.univ]
    have hprod_eq : (∏ i, (1 / w i)) = K0 * (m : ℝ) ^ (∑ i, d i) := by
      rw [hprod1]
      have hbase : 2 * (m : ℝ) / r = (2 / r) * (m : ℝ) := by ring
      rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
      dsimp [K0]
      ring
    have hRhs : (∏ i, (Nat.ceil (2 * M i + 1) : ℝ)) * (∏ i, (1 / w i)) < (m : ℝ) ^ k := by
      rw [hprod_eq]
      have hmpos : (0:ℝ) < (m : ℝ) := by positivity
      have hpowpos : 0 < (m : ℝ) ^ (∑ i, d i) := Real.rpow_pos_of_pos hmpos _
      calc (∏ i, (Nat.ceil (2 * M i + 1) : ℝ)) * (K0 * (m : ℝ) ^ (∑ i, d i))
          = K * (m : ℝ) ^ (∑ i, d i) := by
            dsimp [K]
            ring
        _ < (m : ℝ) ^ ((k : ℝ) - ∑ i, d i) * (m : ℝ) ^ (∑ i, d i) := by
            exact mul_lt_mul_of_pos_right hK hpowpos
        _ = (m : ℝ) ^ k := by
            rw [← Real.rpow_add hmpos]
            rw [show (k : ℝ) - ∑ i, d i + ∑ i, d i = (k : ℝ) by ring, Real.rpow_natCast]
    exact lt_of_le_of_lt hbound hRhs




private lemma exists_coordinate_bound {k q : ℕ} {D : Set (EuclideanSpace ℝ (Fin k))}
    {F : EuclideanSpace ℝ (Fin k) → (Fin q → ℝ)}
    (hF : ∀ i, Bornology.IsBounded ((fun z => F z i) '' D)) :
    ∃ M : Fin q → ℝ, (∀ i, 0 ≤ M i) ∧ ∀ z ∈ D, ∀ i, |F z i| ≤ M i := by
  choose ρ hρ using fun i =>
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hF i)
  refine ⟨fun i => max (ρ i) 0, fun i => le_max_right _ _, ?_⟩
  intro z hz i
  have hz' : F z i ∈ Metric.closedBall (0 : ℝ) (ρ i) := hρ i ⟨z, hz, rfl⟩
  have hle : |F z i| ≤ ρ i := by
    simpa [Real.dist_eq] using hz'
  exact hle.trans (le_max_left _ _)

private lemma grid_center_norm {k : ℕ} (p : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (hm : 0 < m) (a : Fin k → Fin m) :
    ‖WithLp.toLp 2 (fun i : Fin k =>
      p i + ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ))) - p‖ ≤
      Real.sqrt (k : ℝ) * (r / 2) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  refine norm_le_sqrt_mul (by positivity) _ ?_
  intro i
  have ha0 : 0 ≤ (a i : ℝ) := Nat.cast_nonneg _
  have ham : (a i : ℝ) ≤ (m : ℝ) - 1 := by
    have hle : (a i : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt (a i).isLt
    have hm1 : (1 : ℕ) ≤ m := Nat.one_le_of_lt hm
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle
  have hcenter : |(a i : ℝ) - ((m : ℝ) - 1) / 2| ≤ ((m : ℝ) - 1) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hrle : 0 ≤ r / (m : ℝ) := div_nonneg hr (le_of_lt hmpos)
  have hcoord : |p i + ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)) - p i| ≤ r / 2 := by
    have hEq : p i + ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)) - p i =
        ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)) := by ring
    rw [hEq, abs_mul, abs_of_nonneg hrle]
    have hstep : ((m : ℝ) - 1) / 2 * (r / (m : ℝ)) ≤ r / 2 := by
      have h2m : (0:ℝ) < 2 * (m : ℝ) := by positivity
      have hEq2 : ((m : ℝ) - 1) / 2 * (r / (m : ℝ)) = ((m : ℝ) - 1) * r / (2 * (m : ℝ)) := by
        ring
      rw [hEq2, div_le_iff₀ h2m]
      nlinarith [hr, hmpos]
    exact (mul_le_mul_of_nonneg_right hcenter hrle).trans hstep
  simpa using hcoord

private lemma grid_center_sep {k : ℕ} (p : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (hm : 0 < m) {a b : Fin k → Fin m} (hab : a ≠ b) :
    r / (m : ℝ) ≤ ‖WithLp.toLp 2 (fun i : Fin k =>
      p i + ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ))) -
      WithLp.toLp 2 (fun i : Fin k =>
      p i + ((b i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)))‖ := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra h
    apply hab
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  have hcoord : |(a i : ℝ) - (b i : ℝ)| * (r / (m : ℝ)) ≤
      ‖WithLp.toLp 2 (fun j : Fin k =>
        p j + ((a j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ))) -
        WithLp.toLp 2 (fun j : Fin k =>
        p j + ((b j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)))‖ := by
    have hEq : ((WithLp.toLp 2 (fun j : Fin k =>
        p j + ((a j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)))) -
        (WithLp.toLp 2 (fun j : Fin k =>
        p j + ((b j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ))))) i =
        ((a i : ℝ) - (b i : ℝ)) * (r / (m : ℝ)) := by
      simp
      ring
    have hcoord := PiLp.norm_apply_le (p := 2)
      (x := (WithLp.toLp 2 (fun j : Fin k =>
        p j + ((a j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)))) -
        (WithLp.toLp 2 (fun j : Fin k =>
        p j + ((b j : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ))))) i
    simpa [Real.norm_eq_abs, hEq, abs_of_nonneg hr] using hcoord
  have hdiff : (1 : ℝ) ≤ |(a i : ℝ) - (b i : ℝ)| := by
    have hne : (a i : ℕ) ≠ (b i : ℕ) := fun h => hi (Fin.ext h)
    have hlt : (a i : ℕ) < b i ∨ b i < a i := Nat.lt_or_gt_of_ne hne
    rcases hlt with hlt | hlt
    · have : (1 : ℝ) ≤ (b i : ℝ) - (a i : ℝ) := by
        have : (a i : ℕ) + 1 ≤ b i := Nat.succ_le_of_lt hlt
        have : ((a i : ℕ) : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_neg]
      · linarith
      · have : ((a i : ℕ) : ℝ) < b i := by exact_mod_cast hlt
        linarith
    · have : (1 : ℝ) ≤ (a i : ℝ) - (b i : ℝ) := by
        have : (b i : ℕ) + 1 ≤ a i := Nat.succ_le_of_lt hlt
        have : ((b i : ℕ) : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_pos]
      · linarith
      · have : ((b i : ℕ) : ℝ) < a i := by exact_mod_cast hlt
        linarith
  have hrle : 0 ≤ r / (m : ℝ) := div_nonneg hr (le_of_lt hmpos)
  simpa using (mul_le_mul_of_nonneg_right hdiff hrle).trans hcoord




private lemma exists_stage {k q : ℕ} (hk : 1 ≤ k)
    {d : Fin q → ℝ} (hd : ∀ i, 0 < d i) (hsum : (∑ i, d i) < (k : ℝ))
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V)
    {D : Set (EuclideanSpace ℝ (Fin k))} (hdense : V ⊆ closure D)
    {F : EuclideanSpace ℝ (Fin k) → (Fin q → ℝ)}
    (hF : ∀ i, Bornology.IsBounded ((fun z => F z i) '' D))
    {p : EuclideanSpace ℝ (Fin k)} (hp : p ∈ V) (n : ℕ) :
    ∃ x y : EuclideanSpace ℝ (Fin k), x ∈ D ∧ y ∈ D ∧
      ‖x - p‖ ≤ 1 / (n + 1 : ℝ) ∧ ‖y - p‖ ≤ 1 / (n + 1 : ℝ) ∧
      0 < ‖y - x‖ ∧ ∀ i, |F y i - F x i| ≤ (1 / (n + 1 : ℝ)) * ‖y - x‖ ^ (d i) := by
  classical
  obtain ⟨ε, hε, hεV⟩ := (Metric.isOpen_iff.mp hV) p hp
  let R : ℝ := min ε (1 / (n + 1 : ℝ))
  have hRpos : 0 < R := lt_min hε (by positivity)
  have hRle : R ≤ 1 / (n + 1 : ℝ) := min_le_right _ _
  let r : ℝ := R / (2 * Real.sqrt (k : ℝ))
  have hkpos : (0 : ℝ) < Real.sqrt (k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hrpos : 0 < r := div_pos hRpos (by positivity)
  have hRr : 2 * Real.sqrt (k : ℝ) * r = R := by
    dsimp [r]
    field_simp [ne_of_gt hkpos]
  obtain ⟨M, hM, hMbound⟩ := exists_coordinate_bound hF
  obtain ⟨m, hm2, hw1raw, hcardR⟩ := exists_large_m M hM hd hsum hrpos n
  let w : Fin q → ℝ := fun i => (r / (2 * (m : ℝ))) ^ (d i) / (n + 1 : ℝ)
  have hw : ∀ i, 0 < w i := by
    intro i
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
  have hw1 : ∀ i, w i ≤ 1 := by
    simpa [w] using hw1raw
  have hcardNat : (∏ i, (Nat.floor (2 * M i / ((r / (2 * (m : ℝ))) ^ (d i) /
      (n + 1 : ℝ))) + 1)) < m ^ k := by
    exact_mod_cast hcardR
  have hcard : (∏ i, (Nat.floor (2 * M i / w i) + 1)) < m ^ k := by
    simpa [w] using hcardNat
  let c : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) := fun a =>
    WithLp.toLp 2 (fun i : Fin k =>
      p i + ((a i : ℝ) - ((m : ℝ) - 1) / 2) * (r / (m : ℝ)))
  have hc_norm : ∀ a, ‖c a - p‖ ≤ Real.sqrt (k : ℝ) * (r / 2) := by
    intro a
    exact grid_center_norm p (le_of_lt hrpos) (by omega) a
  have hc_sep : ∀ a b, a ≠ b → r / (m : ℝ) ≤ ‖c a - c b‖ := by
    intro a b hab
    exact grid_center_sep p (le_of_lt hrpos) (by omega) hab
  have hcV : ∀ a, c a ∈ V := by
    intro a
    apply hεV
    rw [Metric.mem_ball]
    have hnorm : ‖c a - p‖ ≤ R / 4 := by
      calc ‖c a - p‖ ≤ Real.sqrt (k : ℝ) * (r / 2) := hc_norm a
        _ = R / 4 := by
            dsimp [r]
            field_simp [ne_of_gt hkpos]
            ring
    have hdist : dist (c a) p ≤ R / 4 := by simpa [dist_eq_norm] using hnorm
    have : R / 4 < ε := by nlinarith [hRpos, hε, min_le_left ε (1 / (n + 1 : ℝ))]
    linarith
  have hchoice : ∀ a, ∃ z : EuclideanSpace ℝ (Fin k), z ∈ D ∧ dist z (c a) < r / (4 * (m : ℝ)) := by
    intro a
    have hca : c a ∈ closure D := hdense (hcV a)
    rw [Metric.mem_closure_iff] at hca
    have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h4m : (0:ℝ) < 4 * (m:ℝ) := by nlinarith [hmpos]
    obtain ⟨z, hzD, hz⟩ := hca _ (div_pos hrpos h4m)
    exact ⟨z, hzD, by simpa [dist_comm] using hz⟩
  let X : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) := fun a => Classical.choose (hchoice a)
  have hXD : ∀ a, X a ∈ D := fun a => (Classical.choose_spec (hchoice a)).1
  have hXclose : ∀ a, dist (X a) (c a) < r / (4 * (m : ℝ)) :=
    fun a => (Classical.choose_spec (hchoice a)).2
  have hXbound : ∀ a i, |F (X a) i| ≤ M i := fun a i => hMbound (X a) (hXD a) i
  obtain ⟨a, b, hab, hclose⟩ :=
    exists_close_pair_w F M hM w hw X hXbound hcard
  have hXp : ∀ a, ‖X a - p‖ ≤ R := by
    intro a
    have h1 : ‖X a - c a‖ < r / (4 * (m : ℝ)) := by
      simpa [dist_eq_norm] using hXclose a
    have h2 : ‖c a - p‖ ≤ R / 4 := by
      calc ‖c a - p‖ ≤ Real.sqrt (k : ℝ) * (r / 2) := hc_norm a
        _ = R / 4 := by
            dsimp [r]
            field_simp [ne_of_gt hkpos]
            ring
    have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hrle : r / (4 * (m : ℝ)) ≤ R / 4 := by
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hbound : R / (2 * Real.sqrt (k : ℝ)) ≤ R / 2 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt (k : ℝ))]
        nlinarith [hRpos, hsqrt1]
      have hbound2 : R / 2 ≤ (R / 4) * (4 * (m : ℝ)) := by nlinarith [hRpos, hm1]
      calc r / (4 * (m : ℝ)) = R / (2 * Real.sqrt (k : ℝ)) / (4 * (m : ℝ)) := by rfl
        _ ≤ R / 4 := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * (m:ℝ))]
            calc R / (2 * Real.sqrt (k : ℝ)) ≤ R / 2 := hbound
              _ ≤ (R / 4) * (4 * (m : ℝ)) := hbound2
    calc ‖X a - p‖ ≤ ‖X a - c a‖ + ‖c a - p‖ := by
          rw [show X a - p = (X a - c a) + (c a - p) by abel]
          exact norm_add_le _ _
      _ ≤ r / (4 * (m : ℝ)) + R / 4 := by linarith
      _ ≤ R / 4 + R / 4 := by linarith
      _ ≤ R := by linarith
  have hXsep : r / (2 * (m : ℝ)) ≤ ‖X b - X a‖ := by
    have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsep : r / (m : ℝ) ≤ ‖c a - c b‖ := hc_sep a b hab
    have h1 : ‖X a - c a‖ < r / (4 * (m : ℝ)) := by
      simpa [dist_eq_norm] using hXclose a
    have h2 : ‖X b - c b‖ < r / (4 * (m : ℝ)) := by
      simpa [dist_eq_norm] using hXclose b
    have htri : ‖c a - c b‖ ≤ ‖c a - X a‖ + ‖X a - X b‖ + ‖X b - c b‖ := by
      have heq : c a - c b = (c a - X a) + (X a - X b) + (X b - c b) := by abel
      rw [heq]
      calc ‖(c a - X a) + (X a - X b) + (X b - c b)‖
          ≤ ‖(c a - X a) + (X a - X b)‖ + ‖X b - c b‖ := norm_add_le _ _
        _ ≤ (‖c a - X a‖ + ‖X a - X b‖) + ‖X b - c b‖ := by
            gcongr
            exact norm_add_le _ _
        _ = ‖c a - X a‖ + ‖X a - X b‖ + ‖X b - c b‖ := by ring
    have h1' : ‖c a - X a‖ < r / (4 * (m : ℝ)) := by
      rw [norm_sub_rev]
      exact h1
    have hfour : r / (m : ℝ) = 4 * (r / (4 * (m : ℝ))) := by
      field_simp [ne_of_gt hmpos]
    have htarget : r / (2 * (m : ℝ)) = 2 * (r / (4 * (m : ℝ))) := by
      field_simp [ne_of_gt hmpos]
      norm_num
    have hmain : r / (2 * (m : ℝ)) ≤ ‖X a - X b‖ := by
      rw [htarget]
      linarith [hsep, htri, h1', h2, hfour]
    rw [norm_sub_rev] at hmain
    exact hmain
  refine ⟨X a, X b, hXD a, hXD b, ?_, ?_, ?_, ?_⟩
  · exact (hXp a).trans hRle
  · exact (hXp b).trans hRle
  · have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact lt_of_lt_of_le (by positivity : 0 < r / (2 * (m : ℝ))) hXsep
  · intro i
    have hΔ : |F (X b) i - F (X a) i| < w i := hclose i
    have hpow : (r / (2 * (m : ℝ))) ^ (d i) ≤ ‖X b - X a‖ ^ (d i) :=
      Real.rpow_le_rpow (by positivity) hXsep (le_of_lt (hd i))
    have hw_eq : w i = (1 / (n + 1 : ℝ)) * (r / (2 * (m : ℝ))) ^ (d i) := by
      dsimp [w]
      ring
    calc |F (X b) i - F (X a) i| ≤ w i := le_of_lt hΔ
      _ = (1 / (n + 1 : ℝ)) * (r / (2 * (m : ℝ))) ^ (d i) := hw_eq
      _ ≤ (1 / (n + 1 : ℝ)) * ‖X b - X a‖ ^ (d i) := by gcongr




theorem weighted_packing : WeightedPackingStatement := by
  intro k q hk _hq d hd hsum V hV D _hDV hdense F hF p hp
  have hstage : ∀ n : ℕ, ∃ x y : EuclideanSpace ℝ (Fin k),
      x ∈ D ∧ y ∈ D ∧
      ‖x - p‖ ≤ 1 / (n + 1 : ℝ) ∧ ‖y - p‖ ≤ 1 / (n + 1 : ℝ) ∧
      0 < ‖y - x‖ ∧ ∀ i, |F y i - F x i| ≤ (1 / (n + 1 : ℝ)) * ‖y - x‖ ^ (d i) :=
    fun n => exists_stage hk hd hsum hV hdense hF hp n
  choose x y hxD hyD hxp hyp hγ hratio using hstage
  have hxtend : Tendsto x atTop (𝓝 p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) hxp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hytend : Tendsto y atTop (𝓝 p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) hyp tendsto_one_div_add_atTop_nhds_zero_nat)
  let u : ℕ → EuclideanSpace ℝ (Fin k) := fun n => (‖y n - x n‖)⁻¹ • (y n - x n)
  have hu_mem : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    intro n
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    have hγne : ‖y n - x n‖ ≠ 0 := ne_of_gt (hγ n)
    have hnorm : ‖(‖y n - x n‖)⁻¹ • (y n - x n)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hγne]
    simpa [u] using hnorm
  obtain ⟨e, he_mem, φ, hφ, hφtend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).tendsto_subseq hu_mem
  have he : ‖e‖ = 1 := by
    have := he_mem
    rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at this
  refine ⟨x ∘ φ, y ∘ φ, e, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hxD (φ n), hyD (φ n)⟩
  · exact hxtend.comp hφ.tendsto_atTop
  · exact hytend.comp hφ.tendsto_atTop
  · intro n
    exact hγ (φ n)
  · intro i
    have hbound : ∀ n, |F (y n) i - F (x n) i| / ‖y n - x n‖ ^ (d i) ≤ 1 / (n + 1 : ℝ) := by
      intro n
      have hγpos : 0 < ‖y n - x n‖ ^ (d i) := Real.rpow_pos_of_pos (hγ n) _
      rw [div_le_iff₀ hγpos]
      simpa [mul_comm] using hratio n i
    have hnonneg : ∀ n, 0 ≤ |F (y n) i - F (x n) i| / ‖y n - x n‖ ^ (d i) := by
      intro n
      positivity
    have hlim : Tendsto (fun n => |F (y n) i - F (x n) i| / ‖y n - x n‖ ^ (d i))
        atTop (𝓝 0) :=
      squeeze_zero hnonneg hbound tendsto_one_div_add_atTop_nhds_zero_nat
    exact hlim.comp hφ.tendsto_atTop
  · have hcomp : Tendsto (u ∘ φ) atTop (𝓝 e) := hφtend
    convert hcomp using 1
    funext n
    rfl




private lemma coord_bounded_of_bounded {k q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin k))}
    {F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h : Bornology.IsBounded (F '' D)) :
    ∀ i, Bornology.IsBounded ((fun z => F z i) '' D) := by
  intro i
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin q))).mp h
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' := hR ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall] at hz' ⊢
  calc dist (F z i) 0 = |F z i| := by simp
    _ ≤ ‖F z‖ := coord_le_norm (F z) i
    _ = dist (F z) 0 := by simp [dist_eq_norm]
    _ ≤ R := hz'

theorem lem_packing_clocks_high_dim : LemPackingClocksHighDimStatement := by
  intro k q hq hqk V hV D hDV hdense F hF p hp
  have hk : 1 ≤ k := by omega
  let F' : EuclideanSpace ℝ (Fin k) → (Fin q → ℝ) := fun z => (F z).ofLp
  have hF' : ∀ i, Bornology.IsBounded ((fun z => F' z i) '' D) := by
    intro i
    simpa [F'] using coord_bounded_of_bounded (k := k) (q := q) (D := D) (F := F) hF i
  have hsum : (∑ r : Fin q, (1 : ℝ)) < (k : ℝ) := by
    simpa using (by exact_mod_cast hqk : (q : ℝ) < (k : ℝ))
  obtain ⟨x, y, e, he, hxy, hx, hy, hpos, hratio, htend⟩ :=
    weighted_packing k q hk hq (fun _ : Fin q => (1 : ℝ)) (fun _ => by norm_num) hsum
      V hV D hDV hdense F' hF' p hp
  refine ⟨x, y, e, he, hxy, hx, hy, hpos, ?_, htend⟩
  let γ : ℕ → ℝ := fun j => ‖y j - x j‖
  have hcoord : ∀ i : Fin q, Tendsto
      (fun j => |F (y j) i - F (x j) i| / γ j) atTop (𝓝 0) := by
    intro i
    have := hratio i
    simpa [F', γ, Real.rpow_one] using this
  have hnorm_eq : ∀ j, ‖F (y j) - F (x j)‖ / γ j =
      Real.sqrt (∑ i : Fin q, (|F (y j) i - F (x j) i| / γ j) ^ 2) := by
    intro j
    have hγpos : 0 < γ j := hpos j
    have hcoordnorm : ∀ i : Fin q,
        ‖(F (y j) - F (x j)).ofLp i‖ = |F (y j) i - F (x j) i| := by
      intro i
      simp [Real.norm_eq_abs]
    have hsum_eq : (∑ i : Fin q, |F (y j) i - F (x j) i| ^ 2) / (γ j) ^ 2 =
        ∑ i : Fin q, (|F (y j) i - F (x j) i| / γ j) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow]
    calc ‖F (y j) - F (x j)‖ / γ j
        = Real.sqrt (∑ i : Fin q, ‖(F (y j) - F (x j)).ofLp i‖ ^ 2) / γ j := by
          rw [PiLp.norm_eq_of_L2]
      _ = Real.sqrt (∑ i : Fin q, |F (y j) i - F (x j) i| ^ 2) / γ j := by
          simp
      _ = Real.sqrt ((∑ i : Fin q, |F (y j) i - F (x j) i| ^ 2) / (γ j) ^ 2) := by
          rw [Real.sqrt_div (by positivity) ((γ j) ^ 2), Real.sqrt_sq (le_of_lt hγpos)]
      _ = Real.sqrt (∑ i : Fin q, (|F (y j) i - F (x j) i| / γ j) ^ 2) := by
          rw [hsum_eq]
  have hsq_tend : Tendsto (fun j => ∑ i : Fin q,
      (|F (y j) i - F (x j) i| / γ j) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin q))
      (fun i _ => (hcoord i).pow 2)
    simpa using h
  have hsqrt_tend : Tendsto (fun j => Real.sqrt (∑ i : Fin q,
      (|F (y j) i - F (x j) i| / γ j) ^ 2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  convert hsqrt_tend using 1
  funext j
  simpa [γ] using hnorm_eq j




private lemma one_dim_delta {D : Set ℝ} {F : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hno : ¬ ∃ C : ℝ, ∃ x y : ℕ → ℝ,
      (∀ i, x i ∈ D ∩ Set.Ioo a b) ∧
      (∀ i, y i ∈ D ∩ Set.Ioo a b) ∧
      (∀ i, 0 < |y i - x i|) ∧
      Tendsto (fun i => |y i - x i|) atTop (𝓝 0) ∧
      (∀ i, |F (y i) - F (x i)| ≤ C * |y i - x i|)) :
    ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ D ∩ Set.Ioo a b, ∀ y ∈ D ∩ Set.Ioo a b, x ≠ y → |x - y| < δ →
        ((n + 1 : ℝ) * |x - y| < |F x - F y|) := by
  intro n
  by_contra h
  have hfail : ∀ δ : ℝ, 0 < δ → ∃ x ∈ D ∩ Set.Ioo a b, ∃ y ∈ D ∩ Set.Ioo a b,
      x ≠ y ∧ |x - y| < δ ∧ |F x - F y| ≤ ((n + 1 : ℝ) * |x - y|) := by
    intro δ hδ
    by_contra hcon
    apply h
    refine ⟨δ, hδ, ?_⟩
    intro x hx y hy hxy hdist
    by_contra hslope
    exact hcon ⟨x, hx, y, hy, hxy, hdist, le_of_not_gt hslope⟩
  have hpair : ∀ m : ℕ, ∃ x y : ℝ, x ∈ D ∩ Set.Ioo a b ∧ y ∈ D ∩ Set.Ioo a b ∧
      x ≠ y ∧ |x - y| < 1 / (m + 1 : ℝ) ∧
      |F x - F y| ≤ ((n + 1 : ℝ) * |x - y|) := by
    intro m
    obtain ⟨x, hx, y, hy, hxy, hdist, hslope⟩ := hfail (1 / (m + 1 : ℝ)) (by positivity)
    exact ⟨x, y, hx, hy, hxy, hdist, hslope⟩
  choose x y hx hy hxy hdist hslope using hpair
  have hpos : ∀ m, 0 < |y m - x m| := by
    intro m
    rw [abs_pos]
    exact sub_ne_zero.mpr (Ne.symm (hxy m))
  have hdist' : ∀ m, |y m - x m| < 1 / (m + 1 : ℝ) := by
    intro m
    simpa [abs_sub_comm] using hdist m
  have htend : Tendsto (fun m => |y m - x m|) atTop (𝓝 0) := by
    exact squeeze_zero (fun m => abs_nonneg _) (fun m => le_of_lt (hdist' m))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hslope' : ∀ m, |F (y m) - F (x m)| ≤ ((n + 1 : ℝ) * |y m - x m|) := by
    intro m
    simpa [abs_sub_comm, abs_sub_comm (F (y m)) (F (x m))] using hslope m
  exact hno ⟨(n + 1 : ℝ), x, y, hx, hy, hpos, htend, hslope'⟩




private lemma one_dim_choose_interval {a b : ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ d - c < δ := by
  let η : ℝ := min ((b - a) / 4) (δ / 4)
  have hηpos : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ (b - a) / 4 := min_le_left _ _
  have hηδ : η ≤ δ / 4 := min_le_right _ _
  refine ⟨(a + b) / 2 - η, (a + b) / 2 + η, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

private lemma dense_inter_Ioo {V D : Set ℝ} (hdense : V ⊆ closure D)
    {a b c d : ℝ} (hJsub : Set.Ioo c d ⊆ Set.Ioo a b) (hIab : Set.Ioo a b ⊆ V)
    (_hcd : c < d) : Set.Ioo c d ⊆ closure (D ∩ Set.Ioo c d) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hzV : z ∈ V := hIab (hJsub hz)
  have hzD : z ∈ closure D := hdense hzV
  rw [Metric.mem_closure_iff] at hzD
  have hzc : 0 < z - c := by linarith [hz.1]
  have hdz : 0 < d - z := by linarith [hz.2]
  set η : ℝ := min ε (min (z - c) (d - z)) / 2 with hηdef
  have hηpos : 0 < η := by
    apply div_pos
    · exact lt_min hε (lt_min hzc hdz)
    · norm_num
  obtain ⟨w, hwD, hwdist⟩ := hzD η hηpos
  have hwz : |w - z| < η := by simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hwdist
  refine ⟨w, ⟨hwD, ?_⟩, ?_⟩
  · rw [Set.mem_Ioo]
    have hη_le_c : η ≤ (z - c) / 2 := by
      dsimp [η]
      nlinarith [min_le_left ε (min (z - c) (d - z)), min_le_right ε (min (z - c) (d - z)),
        min_le_left (z - c) (d - z)]
    have hη_le_d : η ≤ (d - z) / 2 := by
      dsimp [η]
      nlinarith [min_le_left ε (min (z - c) (d - z)), min_le_right ε (min (z - c) (d - z)),
        min_le_right (z - c) (d - z)]
    have hwz' : -(z - c) < w - z := by
      rw [abs_lt] at hwz
      linarith [hwz.1]
    have hwz'' : w - z < d - z := by
      rw [abs_lt] at hwz
      linarith [hwz.2]
    constructor <;> linarith
  · have : |w - z| < ε := by
      have hη_le_eps : η ≤ ε / 2 := by
        dsimp [η]
        nlinarith [min_le_left ε (min (z - c) (d - z))]
      linarith [hwz, hη_le_eps]
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using this




private lemma exists_inverse_extension {D J : Set ℝ} {F : ℝ → ℝ} {δ : ℝ}
    (hJ : ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ)
    (hprop : ∀ x ∈ D ∩ J, ∀ y ∈ D ∩ J, x ≠ y → |x - y| < δ → |x - y| < |F x - F y|) :
    ∃ G : ℝ → ℝ, LipschitzWith 1 G ∧ ∀ x ∈ D ∩ J, G (F x) = x := by
  classical
  have hinj : Set.InjOn F (D ∩ J) := by
    intro x hx y hy hxy
    by_contra hne
    have hdist : |x - y| < δ := hJ x hx.2 y hy.2
    have hslope : |x - y| < |F x - F y| := hprop x hx y hy hne hdist
    rw [hxy] at hslope
    have hslope0 : |x - y| < 0 := by simpa using hslope
    exact (abs_nonneg (x - y)).not_gt hslope0
  let S : Set ℝ := F '' (D ∩ J)
  let g : ℝ → ℝ := fun u => if hu : u ∈ S then Classical.choose hu else 0
  have hg_mem : ∀ u ∈ S, g u ∈ D ∩ J := by
    intro u hu
    let hex : ∃ x : ℝ, x ∈ D ∩ J ∧ F x = u := hu
    have hg_eq : g u = Classical.choose hex := by
      dsimp [g]
      exact dite_eq_left (show u ∈ S from hex)
    rw [hg_eq]
    exact (Classical.choose_spec hex).1
  have hg_F : ∀ u ∈ S, F (g u) = u := by
    intro u hu
    let hex : ∃ x : ℝ, x ∈ D ∩ J ∧ F x = u := hu
    have hg_eq : g u = Classical.choose hex := by
      dsimp [g]
      exact dite_eq_left (show u ∈ S from hex)
    rw [hg_eq]
    exact (Classical.choose_spec hex).2
  have hg_lip : LipschitzOnWith 1 g S := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    by_cases huv : u = v
    · simp [huv]
    · have hgu : g u ∈ D ∩ J := hg_mem u hu
      have hgv : g v ∈ D ∩ J := hg_mem v hv
      have hne : g u ≠ g v := by
        intro h
        apply huv
        rw [← hg_F u hu, ← hg_F v hv, h]
      have hdist : |g u - g v| < δ := hJ (g u) hgu.2 (g v) hgv.2
      have hslope : |g u - g v| < |F (g u) - F (g v)| := hprop (g u) hgu (g v) hgv hne hdist
      rw [hg_F u hu, hg_F v hv] at hslope
      exact le_of_lt hslope
  obtain ⟨G, hGlip, hGeq⟩ := hg_lip.extend_real
  refine ⟨G, hGlip, ?_⟩
  intro x hx
  have hFx : F x ∈ S := ⟨x, hx, rfl⟩
  have hGFx : G (F x) = g (F x) := (hGeq hFx).symm
  have hginj : g (F x) = x := by
    apply hinj (hg_mem (F x) hFx) hx
    exact hg_F (F x) hFx
  rw [hGFx, hginj]




private lemma volume_image_le_of_local_lipschitz {G : ℝ → ℝ} {K : Set ℝ} {A B : ℝ}
    (hAB : A ≤ B) (hKsub : K ⊆ Set.Icc A B) (hKne : K.Nonempty)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hGloc : ∀ n : ℕ, ∀ u ∈ K, ∀ v ∈ K, |u - v| < δ n →
      |G u - G v| ≤ (1 / (n + 1 : ℝ)) * |u - v|)
    (n : ℕ) :
    volume (G '' K) ≤ ENNReal.ofReal (8 * (B - A) / (n + 1 : ℝ)) := by
  classical
  by_cases hL : B - A = 0
  · have hBA : B = A := by linarith
    have hKsing : K ⊆ ({A} : Set ℝ) := by
      intro x hx
      have hx' := hKsub hx
      rw [Set.mem_Icc] at hx'
      rw [Set.mem_singleton_iff]
      linarith [hx'.1, hx'.2, hBA]
    have hGKsing : G '' K ⊆ ({G A} : Set ℝ) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_singleton_iff]
      rw [hKsing hx]
    calc volume (G '' K) ≤ volume ({G A} : Set ℝ) := measure_mono hGKsing
      _ = 0 := by simp
      _ ≤ ENNReal.ofReal (8 * (B - A) / (n + 1 : ℝ)) := by simp [hL]
  · have hLpos : 0 < B - A := lt_of_le_of_ne (by linarith) (Ne.symm hL)
    have hδn : 0 < δ n := hδpos n
    let N : ℕ := Nat.ceil (2 * (B - A) / δ n) + 1
    have hNpos : 0 < N := Nat.succ_pos _
    have hNposR : (0:ℝ) < N := by exact_mod_cast hNpos
    let h : ℝ := (B - A) / N
    have hhpos : 0 < h := div_pos hLpos hNposR
    have hNge : (2 * (B - A) / δ n) < (N : ℝ) := by
      have hle : 2 * (B - A) / δ n ≤ (Nat.ceil (2 * (B - A) / δ n) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (2 * (B - A) / δ n) : ℝ) < (Nat.ceil (2 * (B - A) / δ n) + 1 : ℕ) := by
        exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 * (B - A) / δ n))
      linarith
    have hhlt : h < δ n / 2 := by
      rw [div_lt_iff₀ hNposR]
      have := (div_lt_iff₀ hδn).mp hNge
      linarith
    have hNh : (N : ℝ) * h = B - A := by
      dsimp [h]
      field_simp [ne_of_gt hNposR]
    let p : ℕ → ℝ := fun i => A + (i : ℝ) * h
    have hgrid : Set.Icc A B ⊆ ⋃ i ∈ Finset.range (N + 1), Metric.closedBall (p i) h := by
      intro x hx
      have hx0 : 0 ≤ x - A := by linarith [hx.1]
      let i : ℕ := min (Nat.floor ((x - A) / h)) N
      have hiN : i ≤ N := min_le_right _ _
      have hi_range : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)
      have hxle : (x - A) / h ≤ (N : ℝ) := by
        rw [div_le_iff₀ hhpos]
        nlinarith [hx.2, hNh]
      have hfloorN : Nat.floor ((x - A) / h) ≤ N := Nat.floor_le_of_le hxle
      have hi_eq : i = Nat.floor ((x - A) / h) := min_eq_left hfloorN
      have hge : (i : ℝ) ≤ (x - A) / h := by
        rw [hi_eq]
        exact Nat.floor_le (by positivity)
      have hlt : (x - A) / h < (i : ℝ) + 1 := by
        rw [hi_eq]
        exact Nat.lt_floor_add_one _
      have hge' : (i : ℝ) * h ≤ x - A := by
        rwa [le_div_iff₀ hhpos] at hge
      have hlt' : x - A < ((i : ℝ) + 1) * h := by
        rwa [div_lt_iff₀ hhpos] at hlt
      have hdist : |x - p i| ≤ h := by
        rw [abs_le]
        dsimp [p]
        constructor <;> nlinarith
      exact Set.mem_iUnion₂.mpr ⟨i, hi_range, by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hdist⟩
    let x0 : ℝ := Classical.choose hKne
    have hx0K : x0 ∈ K := Classical.choose_spec hKne
    let q : ℕ → ℝ := fun i =>
      if hq : (K ∩ Metric.closedBall (p i) h).Nonempty then Classical.choose hq else x0
    have hqK : ∀ i, q i ∈ K := by
      intro i
      by_cases hq : (K ∩ Metric.closedBall (p i) h).Nonempty
      · dsimp [q]
        rw [dite_eq_left hq]
        exact (Classical.choose_spec hq).1
      · dsimp [q]
        rw [dite_eq_right hq]
        exact hx0K
    have hqclose : ∀ i, (K ∩ Metric.closedBall (p i) h).Nonempty →
        q i ∈ Metric.closedBall (p i) h := by
      intro i hq
      dsimp [q]
      rw [dite_eq_left hq]
      exact (Classical.choose_spec hq).2
    have hcoverK : K ⊆ ⋃ i ∈ Finset.range (N + 1), Metric.closedBall (q i) (2 * h) := by
      intro x hxK
      have hxIcc : x ∈ Set.Icc A B := hKsub hxK
      obtain ⟨i, hi_range, hxi⟩ := Set.mem_iUnion₂.mp (hgrid hxIcc)
      have hne : (K ∩ Metric.closedBall (p i) h).Nonempty := ⟨x, hxK, hxi⟩
      have hqball : q i ∈ Metric.closedBall (p i) h := hqclose i hne
      rw [Metric.mem_closedBall, Real.dist_eq] at hxi hqball
      have hdist : |x - q i| ≤ 2 * h := by
        calc |x - q i| ≤ |x - p i| + |p i - q i| := abs_sub_le _ _ _
          _ = |x - p i| + |q i - p i| := by rw [abs_sub_comm (p i) (q i)]
          _ ≤ h + h := by linarith
          _ = 2 * h := by ring
      exact Set.mem_iUnion₂.mpr ⟨i, hi_range, by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hdist⟩
    have hcoverG : G '' K ⊆ ⋃ i ∈ Finset.range (N + 1),
        G '' (K ∩ Metric.closedBall (q i) (2 * h)) := by
      rintro z ⟨x, hxK, rfl⟩
      obtain ⟨i, hi_range, hxi⟩ := Set.mem_iUnion₂.mp (hcoverK hxK)
      exact Set.mem_iUnion₂.mpr ⟨i, hi_range, ⟨x, ⟨hxK, hxi⟩, rfl⟩⟩
    have hpiece : ∀ i, G '' (K ∩ Metric.closedBall (q i) (2 * h)) ⊆
        Set.Icc (G (q i) - 2 * h / (n + 1 : ℝ)) (G (q i) + 2 * h / (n + 1 : ℝ)) := by
      intro i z hz
      rcases hz with ⟨x, ⟨hxK, hxball⟩, rfl⟩
      have hdist : |x - q i| ≤ 2 * h := by
        have := hxball
        rw [Metric.mem_closedBall, Real.dist_eq] at this
        exact this
      have hlt : |x - q i| < δ n := by linarith [hdist, hhlt]
      have hloc := hGloc n x hxK (q i) (hqK i) hlt
      have hbound : |G x - G (q i)| ≤ 2 * h / (n + 1 : ℝ) := by
        calc |G x - G (q i)| ≤ (1 / (n + 1 : ℝ)) * |x - q i| := hloc
          _ ≤ (1 / (n + 1 : ℝ)) * (2 * h) := by gcongr
          _ = 2 * h / (n + 1 : ℝ) := by ring
      rw [Set.mem_Icc]
      constructor <;> linarith [abs_le.mp hbound]
    have hvolpiece : ∀ i, volume (G '' (K ∩ Metric.closedBall (q i) (2 * h))) ≤
        ENNReal.ofReal (4 * h / (n + 1 : ℝ)) := by
      intro i
      calc volume (G '' (K ∩ Metric.closedBall (q i) (2 * h)))
          ≤ volume (Set.Icc (G (q i) - 2 * h / (n + 1 : ℝ))
              (G (q i) + 2 * h / (n + 1 : ℝ))) := measure_mono (hpiece i)
        _ = ENNReal.ofReal (4 * h / (n + 1 : ℝ)) := by
            rw [Real.volume_Icc]
            congr 1
            ring
    calc volume (G '' K)
        ≤ volume (⋃ i ∈ Finset.range (N + 1),
            G '' (K ∩ Metric.closedBall (q i) (2 * h))) := measure_mono hcoverG
      _ ≤ ∑ i ∈ Finset.range (N + 1),
            volume (G '' (K ∩ Metric.closedBall (q i) (2 * h))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range (N + 1), ENNReal.ofReal (4 * h / (n + 1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          exact hvolpiece i
      _ = ENNReal.ofReal ((N + 1) * (4 * h / (n + 1 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [show ((N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N + 1 : ℕ) : ℝ) by
            rw [ENNReal.ofReal_natCast]]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ ENNReal.ofReal (8 * (B - A) / (n + 1 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hNh' : (N : ℝ) * h = B - A := hNh
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
          have hcoef : 0 ≤ 4 * h / (n + 1 : ℝ) := by positivity
          have hcalc : (N + 1) * (4 * h / (n + 1 : ℝ)) ≤
              8 * (B - A) / (n + 1 : ℝ) := by
            have hNh2 : (N + 1) * h ≤ 2 * (B - A) := by
              nlinarith [hNh', hN1, hLpos]
            have hnp : (0:ℝ) < (n + 1 : ℝ) := by positivity
            have hleft : (N + 1) * (4 * h / (n + 1 : ℝ)) =
                4 * ((N + 1) * h) / (n + 1 : ℝ) := by ring
            rw [hleft]
            rw [div_le_div_iff_of_pos_right hnp]
            nlinarith [hNh2]
          exact hcalc




theorem lem_packing_clocks_one_dim : LemPackingClocksOneDimStatement := by
  intro V hV D hDV hdense F hF a b hab hIab
  by_contra hno
  have hdelta := one_dim_delta hab hno
  choose δ hδpos hδprop using hdelta
  obtain ⟨c, d, hac, hcd, hdb, hJlen⟩ := one_dim_choose_interval hab (hδpos 0)
  have hJsub : Set.Ioo c d ⊆ Set.Ioo a b := by
    intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hJdense : Set.Ioo c d ⊆ closure (D ∩ Set.Ioo c d) :=
    dense_inter_Ioo hdense hJsub hIab hcd
  have hJdist : ∀ x ∈ Set.Ioo c d, ∀ y ∈ Set.Ioo c d, |x - y| < δ 0 := by
    intro x hx y hy
    have habs : |x - y| < d - c := by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact habs.trans hJlen
  have hprop1 : ∀ x ∈ D ∩ Set.Ioo c d, ∀ y ∈ D ∩ Set.Ioo c d, x ≠ y →
      |x - y| < |F x - F y| := by
    intro x hx y hy hxy
    have hdist : |x - y| < δ 0 := hJdist x hx.2 y hy.2
    have := hδprop 0 x ⟨hx.1, hJsub hx.2⟩ y ⟨hy.1, hJsub hy.2⟩ hxy hdist
    simpa using this
  obtain ⟨G, hGlip, hGF⟩ := exists_inverse_extension (δ := δ 0) hJdist
    (fun x hx y hy hxy _ => hprop1 x hx y hy hxy)
  let S : Set ℝ := F '' (D ∩ Set.Ioo c d)
  let K : Set ℝ := closure S
  have hSbounded : Bornology.IsBounded S :=
    hF.subset (Set.image_mono Set.inter_subset_left)
  have hKcompact : IsCompact K := hSbounded.isCompact_closure
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hGcontinuous : Continuous G := hGlip.continuous
  have hGKcompact : IsCompact (G '' K) := hKcompact.image hGcontinuous
  have hGKclosed : IsClosed (G '' K) := hGKcompact.isClosed
  have hJK : Set.Ioo c d ⊆ G '' K := by
    intro z hz
    have hzcl : z ∈ closure (D ∩ Set.Ioo c d) := hJdense hz
    rw [Metric.mem_closure_iff] at hzcl
    choose x hx hxdist using fun m : ℕ => hzcl (1 / (m + 1 : ℝ)) (by positivity)
    have hxmem : ∀ m, x m ∈ D ∩ Set.Ioo c d := hx
    have hxtend : Tendsto x atTop (𝓝 z) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hle : ∀ m, ‖x m - z‖ ≤ 1 / (m + 1 : ℝ) := by
        intro m
        simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using le_of_lt (hxdist m)
      exact squeeze_zero (fun m => norm_nonneg _) hle tendsto_one_div_add_atTop_nhds_zero_nat
    have hxG : ∀ m, x m ∈ G '' K := by
      intro m
      refine ⟨F (x m), ?_, ?_⟩
      · exact subset_closure ⟨x m, hxmem m, rfl⟩
      · exact hGF (x m) (hxmem m)
    have : z ∈ closure (G '' K) := mem_closure_of_tendsto hxtend (Eventually.of_forall hxG)
    rwa [hGKclosed.closure_eq] at this
  have hGloc : ∀ n : ℕ, ∀ u ∈ K, ∀ v ∈ K, |u - v| < δ n →
      |G u - G v| ≤ (1 / (n + 1 : ℝ)) * |u - v| := by
    intro n u huK v hvK huv
    apply le_of_forall_pos_le_add
    intro ε hε
    have hgap : 0 < δ n - |u - v| := by linarith [hδpos n]
    let η : ℝ := min (ε / 4) ((δ n - |u - v|) / 4)
    have hηpos : 0 < η := lt_min (by positivity) (by positivity)
    have hηε : η ≤ ε / 4 := min_le_left _ _
    have hηgap : η ≤ (δ n - |u - v|) / 4 := min_le_right _ _
    have huS : u ∈ closure S := huK
    have hvS : v ∈ closure S := hvK
    rw [Metric.mem_closure_iff] at huS hvS
    obtain ⟨s, hsS, hsu⟩ := huS η hηpos
    obtain ⟨t, htS, htv⟩ := hvS η hηpos
    have hsu' : |s - u| < η := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hsu
    have htv' : |v - t| < η := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using htv
    obtain ⟨x, hx, rfl⟩ := hsS
    obtain ⟨y, hy, rfl⟩ := htS
    have hst : |F x - F y| < δ n := by
      have htri : |F x - F y| ≤ |F x - u| + |u - v| + |v - F y| := by
        calc |F x - F y| ≤ |F x - u| + |u - F y| := abs_sub_le _ _ _
          _ ≤ |F x - u| + (|u - v| + |v - F y|) := by
              gcongr
              exact abs_sub_le _ _ _
          _ = |F x - u| + |u - v| + |v - F y| := by ring
      have hη2 : 2 * η ≤ (δ n - |u - v|) / 2 := by linarith
      linarith
    have hle : |x - y| ≤ (1 / (n + 1 : ℝ)) * |F x - F y| := by
      by_cases hxy : x = y
      · rw [hxy]
        simp
      · have hxy_lt : |x - y| < δ n := by
          have hprop0 := hδprop 0 x ⟨hx.1, hJsub hx.2⟩ y ⟨hy.1, hJsub hy.2⟩ hxy
            (hJdist x hx.2 y hy.2)
          have : |x - y| < |F x - F y| := by simpa using hprop0
          linarith
        have hprop := hδprop n x ⟨hx.1, hJsub hx.2⟩ y ⟨hy.1, hJsub hy.2⟩ hxy hxy_lt
        have hcoef : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [show (1 / (n + 1 : ℝ)) * |F x - F y| = |F x - F y| / (n + 1 : ℝ) by ring]
        rw [le_div_iff₀ hcoef]
        simpa [mul_comm] using le_of_lt hprop
    have hGFx : G (F x) = x := hGF x hx
    have hGFy : G (F y) = y := hGF y hy
    have hGs : |G u - G (F x)| < η := by
      have := hGlip.dist_le_mul u (F x)
      have hdist : dist u (F x) = |u - F x| := by simp [Real.dist_eq]
      calc |G u - G (F x)| = dist (G u) (G (F x)) := by simp [Real.dist_eq]
        _ ≤ 1 * dist u (F x) := this
        _ = |u - F x| := by rw [one_mul, hdist]
        _ = |F x - u| := abs_sub_comm _ _
        _ < η := hsu'
    have hGt : |G (F y) - G v| < η := by
      have := hGlip.dist_le_mul (F y) v
      calc |G (F y) - G v| = dist (G (F y)) (G v) := by simp [Real.dist_eq]
        _ ≤ 1 * dist (F y) v := this
        _ = |F y - v| := by simp [Real.dist_eq]
        _ = |v - F y| := abs_sub_comm _ _
        _ < η := htv'
    have htri : |G u - G v| ≤ |G u - G (F x)| + |G (F x) - G (F y)| + |G (F y) - G v| := by
      calc |G u - G v| ≤ |G u - G (F x)| + |G (F x) - G v| := abs_sub_le _ _ _
        _ ≤ |G u - G (F x)| + (|G (F x) - G (F y)| + |G (F y) - G v|) := by
            gcongr
            exact abs_sub_le _ _ _
        _ = |G u - G (F x)| + |G (F x) - G (F y)| + |G (F y) - G v| := by ring
    have hmid : |G (F x) - G (F y)| = |x - y| := by rw [hGFx, hGFy]
    have hxy_le : |x - y| ≤ (1 / (n + 1 : ℝ)) * (|u - v| + 2 * η) := by
      have hFu : |F x - F y| ≤ |u - v| + 2 * η := by
        have htri2 : |F x - F y| ≤ |F x - u| + |u - v| + |v - F y| := by
          calc |F x - F y| ≤ |F x - u| + |u - F y| := abs_sub_le _ _ _
            _ ≤ |F x - u| + (|u - v| + |v - F y|) := by
                gcongr
                exact abs_sub_le _ _ _
            _ = |F x - u| + |u - v| + |v - F y| := by ring
        linarith
      calc |x - y| ≤ (1 / (n + 1 : ℝ)) * |F x - F y| := hle
        _ ≤ (1 / (n + 1 : ℝ)) * (|u - v| + 2 * η) := by
            gcongr
    have hcoef1 : (1 / (n + 1 : ℝ)) ≤ 1 := by
      rw [div_le_one]
      · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      · positivity
    calc |G u - G v| ≤ |G u - G (F x)| + |G (F x) - G (F y)| + |G (F y) - G v| := htri
      _ ≤ η + (1 / (n + 1 : ℝ)) * (|u - v| + 2 * η) + η := by
          rw [hmid]
          nlinarith [le_of_lt hGs, hxy_le, le_of_lt hGt]
      _ ≤ (1 / (n + 1 : ℝ)) * |u - v| + ε := by
          have hsmall : 2 * η + (1 / (n + 1 : ℝ)) * (2 * η) ≤ ε := by
            nlinarith [hηε, hcoef1, hηpos, hε]
          nlinarith
  have hJne : (Set.Ioo c d).Nonempty := ⟨(c + d) / 2, by constructor <;> linarith⟩
  obtain ⟨z, hzJ⟩ := hJne
  have hzcl : z ∈ closure (D ∩ Set.Ioo c d) := hJdense hzJ
  rw [Metric.mem_closure_iff] at hzcl
  obtain ⟨w, hw, _⟩ := hzcl 1 (by norm_num)
  have hSne : S.Nonempty := ⟨F w, ⟨w, hw, rfl⟩⟩
  have hKne : K.Nonempty := hSne.mono subset_closure
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hSbounded
  have hRnonneg : 0 ≤ R := by
    obtain ⟨s, hsS⟩ := hSne
    have hs := hR hsS
    rw [Metric.mem_closedBall] at hs
    exact le_trans dist_nonneg hs
  have hKsub : K ⊆ Set.Icc (-R) R := by
    intro z hz
    have hz' : z ∈ closure (Metric.closedBall (0 : ℝ) R) := closure_mono hR hz
    rw [IsClosed.closure_eq Metric.isClosed_closedBall, Real.closedBall_eq_Icc] at hz'
    simpa using hz'
  have hvolGK : ∀ n : ℕ, volume (G '' K) ≤ ENNReal.ofReal (16 * R / (n + 1 : ℝ)) := by
    intro n
    have h := volume_image_le_of_local_lipschitz (G := G) (K := K) (A := -R) (B := R)
      (by linarith) hKsub hKne δ hδpos hGloc n
    have hL : R - (-R) = 2 * R := by ring
    rw [hL] at h
    convert h using 1
    ring_nf
  have hJvol : volume (Set.Ioo c d) ≤ volume (G '' K) := measure_mono hJK
  have hineq : ∀ n : ℕ, d - c ≤ 16 * R / (n + 1 : ℝ) := by
    intro n
    have h1 : ENNReal.ofReal (d - c) ≤ ENNReal.ofReal (16 * R / (n + 1 : ℝ)) := by
      calc ENNReal.ofReal (d - c) = volume (Set.Ioo c d) := by rw [Real.volume_Ioo]
        _ ≤ volume (G '' K) := hJvol
        _ ≤ ENNReal.ofReal (16 * R / (n + 1 : ℝ)) := hvolGK n
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 16 * R / (n + 1 : ℝ) < d - c := by
    have hd : 0 < d - c := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (16 * R / (d - c))
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (N:ℝ) + 1)]
    have h1 : 16 * R / (d - c) < (N:ℝ) := hN
    have h2 : 16 * R < (N:ℝ) * (d - c) := by
      rwa [div_lt_iff₀ hd] at h1
    nlinarith
  exact (not_lt_of_ge (hineq n)) hn





private def ratSeq (n : ℕ) : ℚ := Denumerable.ofNat ℚ n

private lemma ratSeq_surjective : Function.Surjective ratSeq := by
  intro r
  exact ⟨@Encodable.encode ℚ Rat.instDenumerable.toEncodable r, by
    exact @Denumerable.ofNat_encode ℚ Rat.instDenumerable r⟩

private def rad (j n : ℕ) : ℝ := (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n / 8

private lemma rad_pos (j n : ℕ) : 0 < rad j n := by
  dsimp [rad]
  positivity

private lemma rad_succ_le (j n : ℕ) : rad (j + 1) n ≤ rad j n := by
  dsimp [rad]
  rw [pow_succ]
  have h : (0:ℝ) < (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n / 8 := by positivity
  nlinarith

private def Uset (j : ℕ) : Set ℝ :=
  Set.Ioo 0 1 ∩ ⋃ n : ℕ, Set.Ioo ((ratSeq n : ℝ) - rad j n) ((ratSeq n : ℝ) + rad j n)

private lemma Uset_open (j : ℕ) : IsOpen (Uset j) := by
  apply isOpen_Ioo.inter
  exact isOpen_iUnion (fun n => isOpen_Ioo)

private lemma Uset_subset_Ioo (j : ℕ) : Uset j ⊆ Set.Ioo 0 1 := fun _ h => h.1

private lemma Uset_nested : ∀ j, Uset (j + 1) ⊆ Uset j := by
  intro j z hz
  refine ⟨hz.1, ?_⟩
  rcases Set.mem_iUnion.mp hz.2 with ⟨n, hn⟩
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [Set.mem_Ioo] at hn ⊢
  have hle := rad_succ_le j n
  constructor <;> linarith

private lemma Uset_dense_in_Ioo (j : ℕ) : Set.Ioo 0 1 ⊆ closure (Uset j) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have hε2 : 0 < ε / 2 := by positivity
  have hlt : max 0 (z - ε / 2) < min 1 (z + ε / 2) := by
    apply max_lt
    · exact lt_min (by norm_num) (by linarith)
    · exact lt_min (by linarith) (by linarith)
  obtain ⟨q, hq⟩ := exists_rat_btwn hlt
  have hq0 : (0:ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hq1 : (q:ℝ) < 1 := lt_of_lt_of_le hq.2 (min_le_left _ _)
  have hqz0 : z - ε / 2 < (q:ℝ) := lt_of_le_of_lt (le_max_right _ _) hq.1
  have hqz1 : (q:ℝ) < z + ε / 2 := lt_of_lt_of_le hq.2 (min_le_right _ _)
  obtain ⟨n, hn⟩ := ratSeq_surjective q
  refine ⟨(q : ℝ), ⟨?_, ?_⟩, ?_⟩
  · rw [Set.mem_Ioo]
    exact ⟨hq0, hq1⟩
  · rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.mem_Ioo]
    constructor
    · rw [← hn]
      linarith [rad_pos j n]
    · rw [← hn]
      linarith [rad_pos j n]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith


private lemma Uset_measure_le (j : ℕ) :
    volume (Uset j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
  have hsummable : Summable (fun n : ℕ => 2 * rad j n) := by
    have hpoint : (fun n : ℕ => 2 * rad j n) =
        fun n => ((1 / 2 : ℝ) ^ j / 4) * (1 / 2 : ℝ) ^ n := by
      funext n
      dsimp [rad]
      ring
    rw [hpoint]
    exact Summable.mul_left _ summable_geometric_two
  have hsum : (∑' n : ℕ, 2 * rad j n) = (1 / 2 : ℝ) ^ (j + 1) := by
    have hpoint : (fun n : ℕ => 2 * rad j n) =
        fun n => ((1 / 2 : ℝ) ^ j / 4) * (1 / 2 : ℝ) ^ n := by
      funext n
      dsimp [rad]
      ring
    simp_rw [hpoint]
    rw [tsum_mul_left, tsum_geometric_two]
    rw [pow_succ]
    ring
  calc volume (Uset j)
      ≤ volume (⋃ n : ℕ, Set.Ioo ((ratSeq n : ℝ) - rad j n) ((ratSeq n : ℝ) + rad j n)) :=
        measure_mono (Set.inter_subset_right)
    _ ≤ ∑' n : ℕ, volume (Set.Ioo ((ratSeq n : ℝ) - rad j n) ((ratSeq n : ℝ) + rad j n)) :=
        measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal (2 * rad j n) := by
        congr 1
        funext n
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, 2 * rad j n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by have := rad_pos j n; positivity) hsummable]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by rw [hsum]
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)


private def Hset (j : ℕ) (x : ℝ) : ℝ := volume.real (Uset j ∩ Set.Ioo 0 x)

private def Ffun (x : ℝ) : ℝ := 1 + x + ∑' j : ℕ, Hset j x

private def Dset : Set ℝ := ⋂ j : ℕ, Uset j

private lemma Hset_nonneg (j : ℕ) (x : ℝ) : 0 ≤ Hset j x := by
  dsimp [Hset]
  exact measureReal_nonneg

private lemma Hset_le (j : ℕ) (x : ℝ) : Hset j x ≤ (1 / 2 : ℝ) ^ j := by
  have hfin : volume (Uset j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Uset_subset_Ioo j))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top.ne
  calc Hset j x = volume.real (Uset j ∩ Set.Ioo 0 x) := rfl
    _ ≤ volume.real (Uset j) := measureReal_mono (Set.inter_subset_left) hfin
    _ ≤ (1 / 2 : ℝ) ^ j := by
        have h := Uset_measure_le j
        have hfin' : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≠ ∞ := ENNReal.ofReal_ne_top
        have := ENNReal.toReal_mono hfin' h
        simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (1 / 2 : ℝ) ^ j)]
          using this

private lemma Hset_measurableSet (j : ℕ) : MeasurableSet (Uset j) := (Uset_open j).measurableSet

private lemma Hset_add {j : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Hset j y = Hset j x + volume.real (Uset j ∩ Set.Ico x y) := by
  have hdisj : Disjoint (Uset j ∩ Set.Ioo 0 x) (Uset j ∩ Set.Ico x y) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact absurd hz2.2.1 (not_le.mpr hz1.2.2)
  have hunion : Uset j ∩ Set.Ioo 0 y = (Uset j ∩ Set.Ioo 0 x) ∪ (Uset j ∩ Set.Ico x y) := by
    ext z
    constructor
    · intro hz
      have hzy : z < y := hz.2.2
      by_cases hzx : z < x
      · exact Or.inl ⟨hz.1, hz.2.1, hzx⟩
      · exact Or.inr ⟨hz.1, le_of_not_gt hzx, hzy⟩
    · intro hz
      rcases hz with hz | hz
      · exact ⟨hz.1, hz.2.1, hz.2.2.trans_le hxy⟩
      · exact ⟨hz.1, lt_of_lt_of_le hx hz.2.1, hz.2.2⟩
  have hfin1 : volume (Uset j ∩ Set.Ioo 0 x) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top.ne
  have hfin2 : volume (Uset j ∩ Set.Ico x y) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right))
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top.ne
  dsimp [Hset]
  rw [hunion, measureReal_union hdisj ((Hset_measurableSet j).inter measurableSet_Ico) hfin1 hfin2]

private lemma Hset_mono {j : ℕ} {x y : ℝ} (hxy : x ≤ y) : Hset j x ≤ Hset j y := by
  dsimp [Hset]
  have hfin : volume (Uset j ∩ Set.Ioo 0 y) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top.ne
  exact measureReal_mono (Set.inter_subset_inter_right (Uset j) (Set.Ioo_subset_Ioo_right hxy)) hfin

private lemma Hset_diff_le {j : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Hset j y - Hset j x ≤ y - x := by
  rw [Hset_add hx hxy]
  have hfin : volume (Set.Ico x y) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top.ne
  have hle : volume.real (Uset j ∩ Set.Ico x y) ≤ volume.real (Set.Ico x y) :=
    measureReal_mono (Set.inter_subset_right) hfin
  rw [Real.volume_real_Ico_of_le hxy] at hle
  linarith

private lemma Hset_lipschitz (j : ℕ) :
    LipschitzOnWith 1 (Hset j) (Set.Ioo 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  by_cases hxy : x ≤ y
  · have hmono := Hset_mono (j := j) hxy
    have hdiff := Hset_diff_le (j := j) hx.1 hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hxy)
    have hmono := Hset_mono (j := j) hyx
    have hdiff := Hset_diff_le (j := j) hy.1 hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith


private lemma Hset_summable (x : ℝ) : Summable (fun j : ℕ => Hset j x) :=
  Summable.of_nonneg_of_le (fun j => Hset_nonneg j x) (fun j => Hset_le j x)
    summable_geometric_two

private lemma Ffun_continuousOn : ContinuousOn Ffun (Set.Ioo 0 1) := by
  have hH : ContinuousOn (fun x : ℝ => ∑' j : ℕ, Hset j x) (Set.Ioo 0 1) := by
    apply continuousOn_tsum
    · intro j
      exact (Hset_lipschitz j).continuousOn
    · exact summable_geometric_two
    · intro j x hx
      rw [Real.norm_of_nonneg (Hset_nonneg j x)]
      exact Hset_le j x
  have hx : ContinuousOn (fun x : ℝ => 1 + x) (Set.Ioo 0 1) := by fun_prop
  change ContinuousOn (fun x : ℝ => (1 + x) + ∑' j : ℕ, Hset j x) (Set.Ioo 0 1)
  exact hx.add hH

private lemma Ffun_bound {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : |Ffun x| ≤ 4 := by
  have hsum_nonneg : 0 ≤ ∑' j : ℕ, Hset j x := tsum_nonneg (fun j => Hset_nonneg j x)
  have hsum_le : (∑' j : ℕ, Hset j x) ≤ 2 := by
    calc (∑' j : ℕ, Hset j x) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
          Summable.tsum_le_tsum (fun j => Hset_le j x) (Hset_summable x) summable_geometric_two
      _ = 2 := tsum_geometric_two
  have hsum_abs : |∑' j : ℕ, Hset j x| ≤ 2 := by
    rw [abs_of_nonneg hsum_nonneg]
    exact hsum_le
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_pos hx.1]
    linarith [hx.2]
  dsimp [Ffun]
  calc |1 + x + ∑' j : ℕ, Hset j x| ≤ |1 + x| + |∑' j : ℕ, Hset j x| := abs_add_le _ _
    _ ≤ (1 + |x|) + 2 := by
        gcongr
        simpa using abs_add_le 1 x
    _ ≤ 4 := by linarith

private lemma Ffun_strict : StrictMonoOn Ffun (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hle : (∑' j : ℕ, Hset j x) ≤ ∑' j : ℕ, Hset j y :=
    Summable.tsum_le_tsum (fun j => Hset_mono (le_of_lt hxy))
      (Hset_summable x) (Hset_summable y)
  dsimp [Ffun]
  linarith

private lemma Dset_subset : Dset ⊆ Set.Ioo 0 1 := by
  intro x hx
  have hx0 : x ∈ Uset 0 := Set.mem_iInter.mp hx 0
  exact Uset_subset_Ioo 0 hx0

private lemma Dset_gdelta : IsGδ Dset := by
  dsimp [Dset]
  exact IsGδ.iInter_of_isOpen (fun j => Uset_open j)

private lemma Dset_dense : Set.Ioo 0 1 ⊆ closure Dset := by
  let T := ↥(Set.Ioo (0 : ℝ) 1)
  let valT : T → ℝ := fun z => z
  let S : Set T := ⋂ j : ℕ, valT ⁻¹' Uset j
  have hvalT : Continuous valT := continuous_subtype_val
  have hSopen : ∀ j : ℕ, IsOpen (valT ⁻¹' Uset j : Set T) :=
    fun j => (Uset_open j).preimage hvalT
  have hSdense : ∀ j : ℕ, Dense (valT ⁻¹' Uset j : Set T) := by
    intro j
    rw [Subtype.dense_iff]
    have himage : valT '' (valT ⁻¹' Uset j : Set T) = Uset j := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, Uset_subset_Ioo j hz⟩, hz, rfl⟩
    rw [himage]
    exact Uset_dense_in_Ioo j
  have hdenseS : Dense S := by
    dsimp [S]
    exact @dense_iInter_of_isOpen T ℕ _
      (IsOpen.baireSpace (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1))) _
      (fun j : ℕ => valT ⁻¹' Uset j) hSopen hSdense
  have himageS : valT '' S = Dset := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      dsimp [Dset]
      rw [Set.mem_iInter] at hw ⊢
      intro j
      simpa [valT] using hw j
    · intro hz
      have hzI : z ∈ Set.Ioo 0 1 := Dset_subset hz
      refine ⟨⟨z, hzI⟩, ?_, rfl⟩
      rw [Set.mem_iInter]
      intro j
      have hz' : z ∈ ⋂ j : ℕ, Uset j := hz
      rw [Set.mem_iInter] at hz'
      simpa [valT] using hz' j
  have := (Subtype.dense_iff (s := Set.Ioo (0 : ℝ) 1)).mp hdenseS
  rwa [himageS] at this


private lemma Uset_antitone : Antitone Uset :=
  antitone_nat_of_succ_le (fun j => Uset_nested j)

private lemma Hset_diff_ge {j : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hU : Set.Ioo x y ⊆ Uset j) : y - x ≤ Hset j y - Hset j x := by
  rw [Hset_add hx (le_of_lt hxy)]
  have hsub : Set.Ioo x y ⊆ Uset j ∩ Set.Ico x y := by
    intro z hz
    exact ⟨hU hz, le_of_lt hz.1, hz.2⟩
  have hfin : volume (Uset j ∩ Set.Ico x y) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right))
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top.ne
  have hle : volume.real (Set.Ioo x y) ≤ volume.real (Uset j ∩ Set.Ico x y) :=
    measureReal_mono hsub hfin
  rw [Real.volume_real_Ioo_of_le (le_of_lt hxy)] at hle
  linarith

private lemma Ffun_slope_local (N : ℕ) {p : ℝ} (hp : p ∈ Dset) :
    ∃ ε > 0, ∀ x ∈ Set.Ioo (p - ε) (p + ε), ∀ y ∈ Set.Ioo (p - ε) (p + ε),
      x < y → ((N : ℝ) + 2) * (y - x) ≤ Ffun y - Ffun x := by
  have hpN : p ∈ Uset N := Set.mem_iInter.mp hp N
  obtain ⟨ε, hε, hsub⟩ :=
    (nhds_basis_Ioo_pos p).mem_iff.mp ((Uset_open N).mem_nhds hpN)
  refine ⟨ε, hε, ?_⟩
  intro x hx y hy hxy
  have hxU : x ∈ Uset N := hsub hx
  have hyU : y ∈ Uset N := hsub hy
  have hxpos : 0 < x := (Uset_subset_Ioo N hxU).1
  have hxyI : Set.Ioo x y ⊆ Uset N := by
    intro z hz
    exact hsub ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
  have hterm_nonneg : ∀ j : ℕ, 0 ≤ Hset j y - Hset j x :=
    fun j => sub_nonneg.mpr (Hset_mono (le_of_lt hxy))
  have hsummable_diff : Summable (fun j : ℕ => Hset j y - Hset j x) :=
    (Hset_summable y).sub (Hset_summable x)
  have hsum_le : (∑ j ∈ Finset.range (N + 1), (Hset j y - Hset j x)) ≤
      ∑' j : ℕ, (Hset j y - Hset j x) :=
    Summable.sum_le_tsum _ (fun j _ => hterm_nonneg j) hsummable_diff
  have hrange_lower : ((N : ℝ) + 1) * (y - x) ≤
      ∑ j ∈ Finset.range (N + 1), (Hset j y - Hset j x) := by
    calc ((N : ℝ) + 1) * (y - x) = ∑ _j ∈ Finset.range (N + 1), (y - x) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ j ∈ Finset.range (N + 1), (Hset j y - Hset j x) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hU : Set.Ioo x y ⊆ Uset j := fun z hz => Uset_antitone hjN (hxyI hz)
          exact Hset_diff_ge hxpos hxy hU
  have hsum_lower : ((N : ℝ) + 1) * (y - x) ≤
      ∑' j : ℕ, (Hset j y - Hset j x) := hrange_lower.trans hsum_le
  have hFdiff : Ffun y - Ffun x = (y - x) + ∑' j : ℕ, (Hset j y - Hset j x) := by
    dsimp [Ffun]
    rw [show 1 + y + (∑' j : ℕ, Hset j y) - (1 + x + (∑' j : ℕ, Hset j x)) =
        (y - x) + ((∑' j : ℕ, Hset j y) - (∑' j : ℕ, Hset j x)) by ring]
    rw [← (Hset_summable y).tsum_sub (Hset_summable x)]
  calc ((N : ℝ) + 2) * (y - x) = (y - x) + ((N : ℝ) + 1) * (y - x) := by ring
    _ ≤ (y - x) + ∑' j : ℕ, (Hset j y - Hset j x) := by linarith
    _ = Ffun y - Ffun x := hFdiff.symm


private lemma Ffun_bounded : Bornology.IsBounded (Ffun '' Set.Ioo 0 1) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨4, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact Ffun_bound hx

theorem one_dim_unprescribable_limit : OneDimUnprescribableLimitStatement := by
  refine ⟨Ffun, Ffun_bounded, Ffun_continuousOn, Ffun_strict, Dset, Dset_subset,
    Dset_gdelta, Dset_dense, ?_⟩
  intro p hp
  rintro ⟨C, x, y, hxD, hyD, hxt, hyt, hpos, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨ε, hε, hslope⟩ := Ffun_slope_local N hp
  have hpI : p ∈ Set.Ioo (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  have hxev : ∀ᶠ i in atTop, x i ∈ Set.Ioo (p - ε) (p + ε) :=
    hxt.eventually (isOpen_Ioo.mem_nhds hpI)
  have hyev : ∀ᶠ i in atTop, y i ∈ Set.Ioo (p - ε) (p + ε) :=
    hyt.eventually (isOpen_Ioo.mem_nhds hpI)
  obtain ⟨i, hxi, hyi⟩ := (hxev.and hyev).exists
  have hne : y i ≠ x i := by
    intro h
    have : |y i - x i| = 0 := by simp [h]
    linarith [hpos i]
  have hslope_abs : ((N : ℝ) + 2) * |y i - x i| ≤ |Ffun (y i) - Ffun (x i)| := by
    rcases lt_or_gt_of_ne hne with hyx | hxy
    · have h := hslope (y i) hyi (x i) hxi hyx
      have hxylt : y i - x i < 0 := sub_neg.mpr hyx
      have hxyp : 0 < x i - y i := sub_pos.mpr hyx
      have hprod : 0 ≤ ((N : ℝ) + 2) * (x i - y i) :=
        mul_nonneg (by positivity) (le_of_lt hxyp)
      have hFle : Ffun (y i) - Ffun (x i) ≤ 0 := by linarith
      have habs1 : |y i - x i| = x i - y i := by
        rw [abs_of_neg hxylt]
        ring
      rw [habs1, show |Ffun (y i) - Ffun (x i)| = Ffun (x i) - Ffun (y i) from by
          rw [abs_of_nonpos hFle]
          ring]
      exact h
    · have h := hslope (x i) hxi (y i) hyi hxy
      have hxypos : 0 < y i - x i := sub_pos.mpr hxy
      have hprod : 0 ≤ ((N : ℝ) + 2) * (y i - x i) :=
        mul_nonneg (by positivity) (le_of_lt hxypos)
      have hFnonneg : 0 ≤ Ffun (y i) - Ffun (x i) := by linarith
      rw [show |y i - x i| = y i - x i from abs_of_pos hxypos,
        show |Ffun (y i) - Ffun (x i)| = Ffun (y i) - Ffun (x i) from abs_of_nonneg hFnonneg]
      exact h
  have hC : ((N : ℝ) + 2) ≤ C := by
    have hγ : 0 < |y i - x i| := hpos i
    nlinarith [hslope_abs, hbound i]
  linarith





theorem lem_packing_clocks : LemPackingClocksStatement :=
  ⟨lem_packing_clocks_high_dim, lem_packing_clocks_one_dim⟩

end GenericTypeI
