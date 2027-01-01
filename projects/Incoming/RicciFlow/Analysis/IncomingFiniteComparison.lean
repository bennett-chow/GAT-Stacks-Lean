/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A single trace lag on a regular chain in the heat quotient -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- A is the regular trace expectation. The observable u x is heat applied to distance
from x. Convergence is needed at each fixed pair, with no rate for the intermediate
vertices. The edge estimate uses only the projected distance. -/
def regularHeatTraceBounds {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X)
    (p : X → Q) (n B M r : ℝ) (A : X → ℝ → ℝ) (u : X → ℝ → X → ℝ) : Prop :=
  (∀ x ∈ G, ∀ y ∈ G, Tendsto (fun q => u x q y) (𝓝[>] 0) (𝓝 (dist x y))) ∧
  (∀ z ∈ G, ∀ ε ∈ Ioo 0 r, IntegrableOn (A z) (Icc (ε ^ 2) ε) ∧
    (∫ q in Icc (ε ^ 2) ε, A z q) ≤ n * ε + B * ε ^ 2 / 2) ∧
  (∀ x ∈ G, ∀ z ∈ G, ∀ w ∈ G, ∀ q ∈ Ioo 0 r,
    let d := dist (p z) (p w)
    0 ≤ A z q ∧
      (u x q w - u x q z) ^ 2 ≤ d ^ 2 * (A z q + 4 * M ^ 2 * d / (2 * q * √(2 * q))))

private lemma choose_average {a : ℝ → ℝ} {s : Set ℝ} {l c : ℝ}
    (hl : 0 < l) (hm : volume.real s = l) (hm' : volume s ≠ ⊤)
    (hs : MeasurableSet s) (hi : IntegrableOn a s)
    (hb : (∫ q in s, a q) ≤ l * c) {P : ℝ → Prop} (hP : ∀ᵐ q ∂volume.restrict s, P q) :
    ∃ q ∈ s, P q ∧ a q ≤ c := by
  let μ := volume.restrict s
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hm'
  have hl' : μ.real univ = l := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact hm
  have hμ : μ ≠ 0 := fun hz => by rw [hz] at hl'; simp at hl'; linarith
  have hpos := measure_le_average_pos hμ hi
  obtain ⟨q, hq, hmem, hp⟩ :=
    (frequently_ae_mem_iff.mpr hpos.ne').and_eventually ((ae_restrict_mem hs).and hP) |>.exists
  refine ⟨q, hmem, hp, le_trans hq ?_⟩
  rw [average_eq, hl', smul_eq_mul, inv_mul_le_iff₀ hl]
  exact hb

private lemma lag_remainder {h M ε q : ℝ} (he : 0 < ε) (hs : ε ^ 2 ≤ q) (hh : h ≤ ε ^ 4) :
    4 * M ^ 2 * h / (2 * q * √(2 * q)) ≤ 4 * M ^ 2 * ε := by
  have hq : 0 < q := (pow_pos he 2).trans_le hs
  have h₂ : ε ^ 2 ≤ 2 * q := by linarith
  have h₃ := mul_le_mul h₂ (Real.le_sqrt_of_sq_le h₂) he.le (by positivity)
  have ht : h ≤ ε * (2 * q * √(2 * q)) := by
    linarith only [hh, mul_le_mul_of_nonneg_left h₃ he.le]
  rw [div_le_iff₀ (by positivity : 0 < 2 * q * √(2 * q)), mul_assoc (4 * M ^ 2) ε]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

private lemma chain_sum {N : ℕ} {h C K : ℝ} {a v : ℕ → ℝ}
    (ha : (∑ j ∈ Finset.range N, a j) ≤ N * C)
    (hv : ∀ j < N, (v (j + 1) - v j) ^ 2 ≤ h ^ 2 * (a j + K)) :
    (v N - v 0) ^ 2 ≤ (N * h) ^ 2 * (C + K) := by
  have ht := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j => v (j + 1) - v j)
  rw [Finset.sum_range_sub, Finset.card_range] at ht
  apply ht.trans
  have hb := Finset.sum_le_sum (s := Finset.range N) fun j hj => hv j (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hb
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N)).trans
  calc
    _ ≤ (N : ℝ) * (h ^ 2 * ((N : ℝ) * C + N * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left ha _) (sq_nonneg h)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Choose one admissible lag by averaging the trace actions, then telescope at that lag. -/
theorem finite_chain_one_lag :
    ∀ {N : ℕ} {d ε n B M : ℝ} {a v : ℕ → ℝ → ℝ} {good : Set ℝ},
    let J := Icc (ε ^ 2) ε
    let h := (d + ε) / N
    0 < N → 0 ≤ d → 0 < ε → ε < 1 → h ≤ ε ^ 4 →
    (∀ j < N, IntegrableOn (a j) J ∧ (∫ q in J, a j q) ≤ n * ε + B * ε ^ 2 / 2) →
    (∀ᵐ q ∂volume.restrict J, q ∈ good ∧ ∀ j < N,
      (v (j + 1) q - v j q) ^ 2 ≤ h ^ 2 * (a j q + 4 * M ^ 2 * h / (2 * q * √(2 * q)))) →
    ∃ q ∈ J, q ∈ good ∧
      (v N q - v 0 q) ^ 2 ≤ (d + ε) ^ 2 * ((n + B * ε / 2) / (1 - ε) + 4 * M ^ 2 * ε) := by
  intro N d ε n B M a v good J h hN hd he he' hh ha hv
  let C := (n + B * ε / 2) / (1 - ε)
  let S := fun q => ∑ j ∈ Finset.range N, a j q
  have hm : volume.real J = ε * (1 - ε) := by
    rw [Real.volume_real_Icc_of_le (by nlinarith : ε ^ 2 ≤ ε)]
    ring
  have hi : ∀ j ∈ Finset.range N, IntegrableOn (a j) J :=
    fun j hj => (ha j (Finset.mem_range.mp hj)).1
  have hb : (∫ q in J, S q) ≤ ε * (1 - ε) * (N * C) := by
    unfold S
    rw [integral_finsetSum _ hi]
    have hs := Finset.sum_le_sum (s := Finset.range N)
      fun j hj => (ha j (Finset.mem_range.mp hj)).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    apply hs.trans_eq
    unfold C
    field_simp [(sub_pos.mpr he').ne']
  obtain ⟨q, hq, ⟨hg, hstep⟩, ht⟩ := choose_average (mul_pos he (sub_pos.mpr he')) hm
    isCompact_Icc.measure_lt_top.ne measurableSet_Icc (integrable_finsetSum _ hi) hb hv
  have hbound := chain_sum (h := h) (v := fun j => v j q) (K := 4 * M ^ 2 * ε) ht
    fun j hj => (hstep j hj).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (lag_remainder he hq.1 hh) _) (sq_nonneg _))
  have hmul : (N : ℝ) * h = d + ε := mul_div_cancel₀ _ (by positivity)
  rw [hmul] at hbound
  exact ⟨q, hq, hg, hbound⟩

/-- Approximate only the interior vertices in the quotient, keeping both endpoints. -/
theorem quotient_regular_mesh :
    ∀ {X Q : Type*} [MetricSpace X] [MetricSpace Q]
      {G : Set X} {p : X → Q}, Dense G → Function.Surjective p → LipschitzWith 1 p →
    (∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y) →
    ∀ {x y : X}, x ∈ G → y ∈ G → ∀ {N : ℕ} {ε : ℝ}, 0 < N → 0 < ε →
    ∃ z : ℕ → X, z 0 = x ∧ z N = y ∧ (∀ j, z j ∈ G) ∧
      ∀ j < N, dist (p (z j)) (p (z (j + 1))) ≤ (dist (p x) (p y) + ε) / N := by
  intro X Q _ _ G p hG hp hL hgeo x y hx hy N ε hN he
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let d := dist (p x) (p y)
  let t := fun j : ℕ => j * (d / N)
  let δ := ε / (2 * N)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨γ, hγ, h₀, h₁⟩ := hgeo (p x) (p y)
  have hdense := hp.denseRange.dense_image hL.continuous hG
  have hz (j : ℕ) : ∃ z ∈ G, dist (p z) (γ (t j)) ≤ δ ∧
      (j = 0 → z = x) ∧ (j = N → z = y) := by
    by_cases h : j = 0
    · subst j
      exact ⟨x, hx, by simpa [t, h₀] using hδ.le, fun _ => rfl, by omega⟩
    by_cases h' : j = N
    · subst j
      have ht : t N = d := mul_div_cancel₀ _ hN'.ne'
      exact ⟨y, hy, by rw [ht, show γ d = p y from h₁, dist_self]; exact hδ.le,
        by omega, fun _ => rfl⟩
    obtain ⟨_, hball, z, hmem, rfl⟩ := Metric.dense_iff.mp hdense (γ (t j)) δ hδ
    exact ⟨z, hmem, (Metric.mem_ball.mp hball).le, fun e => (h e).elim, fun e => (h' e).elim⟩
  choose z hz₁ hz₂ using hz
  refine ⟨z, (hz₂ 0).2.1 rfl, (hz₂ N).2.2 rfl, hz₁, ?_⟩
  intro j _
  have ht : dist (t j) (t (j + 1)) = d / N := by
    rw [dist_comm, Real.dist_eq]
    have h : t (j + 1) - t j = d / N := by simp [t, add_mul]
    rw [h, abs_of_nonneg (div_nonneg dist_nonneg hN'.le)]
  have hm := hγ.dist_le_mul (t j) (t (j + 1))
  rw [ht, NNReal.coe_one, one_mul] at hm
  calc
    _ ≤ dist (p (z j)) (γ (t j)) + dist (γ (t j)) (γ (t (j + 1))) +
        dist (γ (t (j + 1))) (p (z (j + 1))) :=
      (dist_triangle _ (γ (t (j + 1))) _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ ≤ δ + d / N + δ :=
      add_le_add (add_le_add (hz₂ j).1 hm) ((dist_comm _ _).trans_le (hz₂ (j + 1)).1)
    _ = _ := by unfold δ d; ring

private lemma estimate_at_scale {X Q : Type*} [MetricSpace X] [MetricSpace Q]
    {G : Set X} {p : X → Q} (hG : Dense G) (hp : Function.Surjective p)
    (hL : LipschitzWith 1 p)
    (hgeo : ∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y)
    {n B M r : ℝ} {A : X → ℝ → ℝ} {u : X → ℝ → X → ℝ}
    (ht : regularHeatTraceBounds G p n B M r A u)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hr : ε < r) :
    ∃ q ∈ Icc (ε ^ 2) ε, (u x q y - u x q x) ^ 2 ≤
      (dist (p x) (p y) + ε) ^ 2 * ((n + B * ε / 2) / (1 - ε) + 4 * M ^ 2 * ε) := by
  let d := dist (p x) (p y)
  obtain ⟨N, hN⟩ := exists_nat_gt ((d + ε) / ε ^ 4)
  have hd : 0 ≤ d := dist_nonneg
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hn : 0 < N := by exact_mod_cast hN'
  let h := (d + ε) / N
  have hh : h ≤ ε ^ 4 :=
    (div_le_iff₀ hN').mpr (((div_lt_iff₀ (by positivity)).mp hN).le.trans_eq (mul_comm _ _))
  obtain ⟨z, hz₀, hzN, hz, hstep⟩ := quotient_regular_mesh hG hp hL hgeo hx hy hn he
  have hev : ∀ᵐ q ∂volume.restrict (Icc (ε ^ 2) ε), q ∈ (univ : Set ℝ) ∧ ∀ j < N,
      (u x q (z (j + 1)) - u x q (z j)) ^ 2 ≤
        h ^ 2 * (A (z j) q + 4 * M ^ 2 * h / (2 * q * √(2 * q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hq' : 0 < q := lt_of_lt_of_le (pow_pos he 2) hq.1
    refine ⟨mem_univ _, ?_⟩
    intro j hj
    obtain ⟨ha, hb⟩ := ht.2.2 x hx (z j) (hz j) (z (j + 1)) (hz _) q
      ⟨hq', hq.2.trans_lt hr⟩
    apply hb.trans
    have hdj := hstep j hj
    have hh' : 0 ≤ h := dist_nonneg.trans hdj
    apply mul_le_mul (pow_le_pow_left₀ dist_nonneg hdj 2) _ (by positivity) (sq_nonneg h)
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdj (by positivity)) (by positivity)) _
  obtain ⟨q, hq, _, hb⟩ := finite_chain_one_lag (v := fun j q => u x q (z j))
    hn hd he he' hh (fun j _ => ht.2.1 (z j) (hz j) ε ⟨he, hr⟩) hev
  rw [hzN, hz₀] at hb
  exact ⟨q, hq, hb⟩

private lemma pass_lag {f : ℝ → ℝ} {D d n B M r : ℝ} (hr : 0 < r)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 D))
    (hb : ∀ ε : ℝ, 0 < ε → ε < 1 → ε < r →
      ∃ q ∈ Icc (ε ^ 2) ε, f q ^ 2 ≤
        (d + ε) ^ 2 * ((n + B * ε / 2) / (1 - ε) + 4 * M ^ 2 * ε)) :
    D ^ 2 ≤ d ^ 2 * n := by
  choose! q hq using hb
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 ∧ ε < r :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
        ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds))
  have hq' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < q ε ∧ q ε ≤ ε := by
    filter_upwards [he] with ε h
    have ht := (hq ε h.1 h.2.1 h.2.2).1
    exact ⟨(pow_pos h.1 2).trans_le ht.1, ht.2⟩
  have hlim : Tendsto q (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.squeeze' nhdsWithin_le_nhds
        (hq'.mono fun _ h => h.1.le) (hq'.mono fun _ h => h.2), hq'.mono fun _ h => h.1⟩
  let g := fun ε : ℝ => (d + ε) ^ 2 * ((n + B * ε / 2) / (1 - ε) + 4 * M ^ 2 * ε)
  have hc : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (d ^ 2 * n)) := by
    have hs : g 0 = d ^ 2 * n := by simp [g]
    rw [← hs]
    exact hc.continuousWithinAt
  apply le_of_tendsto_of_tendsto ((hf.comp hlim).pow 2) hg
  exact he.mono fun ε h => (hq ε h.1 h.2.1 h.2.2).2

/-- Pass from fixed regular endpoints to all points without assuming separation. -/
theorem incoming_finite_comparison :
    ∀ {X Q : Type*} [MetricSpace X] [MetricSpace Q]
      {G : Set X} {p : X → Q}, Dense G → Function.Surjective p → LipschitzWith 1 p →
    (∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y) →
    ∀ {n B M r : ℝ} {A : X → ℝ → ℝ} {u : X → ℝ → X → ℝ},
    0 ≤ n → 0 < r → regularHeatTraceBounds G p n B M r A u →
    ∀ x y, dist x y ≤ √n * dist (p x) (p y) := by
  intro X Q _ _ G p hG hp hL hgeo n B M r A u hn hr ht
  have hreg (x y : X) (hx : x ∈ G) (hy : y ∈ G) : dist x y ≤ √n * dist (p x) (p y) := by
    have hf := (ht.1 x hx y hy).sub (ht.1 x hx x hx)
    rw [dist_self, sub_zero] at hf
    have hb := pass_lag hr hf fun _ he he' her =>
      estimate_at_scale hG hp hL hgeo ht hx hy he he' her
    have hs := Real.le_sqrt_of_sq_le hb
    rwa [Real.sqrt_mul' _ hn, Real.sqrt_sq dist_nonneg, mul_comm] at hs
  refine hG.denseRange_val.induction_on₂ ?_ (fun a b => hreg a b a.property b.property)
  exact isClosed_le (continuous_fst.dist continuous_snd)
    (continuous_const.mul ((hL.continuous.comp continuous_fst).dist
      (hL.continuous.comp continuous_snd)))

end DifferentialGeometry.PDE.RicciFlow
end
