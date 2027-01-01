/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.CompactCompletionMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar band packing and sampling on the original completion -/

noncomputable section
open Set Filter MeasureTheory UniformSpace
open scoped Topology NNReal
namespace Metric.ScalarMarking

variable {G M Y : Type*} [PseudoMetricSpace G] [MeasurableSpace G]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [MetricSpace Y]

/-- One family for both scales and both samples, with terminal and fiber measures separate. -/
def Sampling (j : G → M) (f : M → Y) (μ : Measure G) (π : Completion G → Y)
    (L : ℝ≥0) (c : ℝ) (Q : ℕ) : Prop :=
  ∀ z : Completion G,
    let F := {a : M | f a = π z}
    IsPreconnected F ∧
    ∃ ν : Measure F, IsFiniteMeasure ν ∧
      ∃ b : ℝ, 0 < b ∧ ∃ k A : ℕ, 0 < k ∧ 1 < A ∧
      ∃ (N : Set M) (W : ℝ → M → ℝ) (δ : ℝ → ℝ), Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < δ r ∧ ContinuousOn (W r) F ∧
        (∀ a : F, b ≤ ν.real {v : F | |W r v - W r a| < δ r}) ∧
        μ.real {x : G | j x ∈ N ∧ r < |dist z (x : Completion G) - W (r ^ A) (j x)|} <
          c * (r ^ k / 2) ^ Q ∧
        ∀ x : G, dist (f (j x)) (π z) ≤ L * r ^ k →
          j x ∈ N ∧ |W (r ^ A) (j x) - W r (j x)| ≤ δ r ∧
          ∃ a : F, |W r (j x) - W r a| ≤ δ r

/-- A continuous scalar cannot span more disjoint bands than its finite measure allows. -/
theorem band_packing :
    ∀ {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [PreconnectedSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (W : K → ℝ) (_hW : Continuous W) (δ b : ℝ) (_hδ : 0 < δ)
    (_hb : ∀ a : K, b ≤ ν.real {v : K | |W v - W a| < δ})
    (J : ℕ) (_hp : 0 < J) (_hJ : ν.real univ < ((J : ℝ) + 1) * b) (x y : K),
    |W x - W y| < 3 * (J : ℝ) * δ := by
  intro K _ _ _ _ ν _ W hW δ b hδ hb J _ hJ
  have one_side (x y : K) : W y - W x < 3 * (J : ℝ) * δ := by
    by_contra! h
    let t := fun i : Fin (J + 1) => W x + 3 * (i.val : ℝ) * δ
    let U := fun i : Fin (J + 1) => {v : K | |W v - t i| < δ}
    have hmeas (i) : MeasurableSet (U i) :=
      (isOpen_lt (hW.sub continuous_const).abs continuous_const).measurableSet
    have mass (i) : b ≤ ν.real (U i) := by
      have hij : (i.val : ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hti : t i ∈ Icc (W x) (W y) := by
        refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
        have hu := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hij (show (0 : ℝ) ≤ 3 by norm_num)) hδ.le
        dsimp only [t]
        linarith
      obtain ⟨a, _, ha⟩ := isPreconnected_univ.intermediate_value (mem_univ x)
        (mem_univ y) hW.continuousOn hti
      simpa only [ha, U] using hb a
    have sep (i j) (hij : i < j) : Disjoint (U i) (U j) := by
      have hgap : (i.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hh := mul_le_mul_of_nonneg_right hgap hδ.le
      refine Set.disjoint_left.mpr fun v hi hj => ?_
      have hi' := (abs_lt.mp (show |W v - t i| < δ from hi)).2
      have hj' := (abs_lt.mp (show |W v - t j| < δ from hj)).1
      dsimp only [t] at hi' hj'
      linarith
    have hd : Pairwise fun i j => Disjoint (U i) (U j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact sep i j hl
      · exact (sep j i hl).symm
    apply (not_le.mpr hJ)
    calc
      _ = ∑ _i : Fin (J + 1), b := by simp
      _ ≤ ∑ i, ν.real (U i) := Finset.sum_le_sum fun i _ => mass i
      _ = ν.real (⋃ i, U i) := (measureReal_iUnion_fintype hd hmeas).symm
      _ ≤ ν.real univ := measureReal_mono (subset_univ _)
  intro x y
  exact abs_sub_lt_iff.mpr ⟨one_side y x, one_side x y⟩

private lemma good_sample (μ : Measure G) [IsFiniteMeasure μ] (c : ℝ) (Q : ℕ)
    (hm : ∀ (x : G) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r))
    (z : Completion G) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (bad : Set G) (hbad : μ.real bad < c * (q / 2) ^ Q) :
    ∃ x : G, dist (x : Completion G) z < q ∧ x ∉ bad := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe z (q / 2)
    (half_pos hq)
  by_contra! h
  have hs : Metric.ball y (q / 2) ⊆ bad := by
    intro x hx
    apply h
    apply lt_of_le_of_lt (dist_triangle _ (y : Completion G) _)
    rw [Completion.dist_eq, dist_comm (y : Completion G) z]
    exact (add_lt_add (Metric.mem_ball.mp hx) hy).trans_eq (add_halves _)
  exact hbad.not_ge ((hm y _ (half_pos hq) (by linarith)).trans (measureReal_mono hs))

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma anchor_sample (j : G → M) (f : M → Y) (μ : Measure G) [IsFiniteMeasure μ]
    (π : Completion G → Y) (L : ℝ≥0) (c : ℝ) (Q : ℕ)
    (hl : LipschitzWith L π) (ht : ∀ x : G, π (x : Completion G) = f (j x))
    (hm : ∀ (x : G) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r))
    (z w : Completion G) (he : π z = π w) (r q δ : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (N : Set M) (V W : M → ℝ)
    (hbad : μ.real {x : G | j x ∈ N ∧ r < |dist z (x : Completion G) - V (j x)|} <
      c * (q / 2) ^ Q)
    (htube : ∀ x : G, dist (f (j x)) (π z) ≤ L * q →
      j x ∈ N ∧ |V (j x) - W (j x)| ≤ δ ∧
      ∃ a : {a : M | f a = π z}, |W (j x) - W a| ≤ δ) :
    ∃ a : {a : M | f a = π z}, |dist z w - W a| ≤ q + r + 2 * δ := by
  obtain ⟨x, hx, hg⟩ := good_sample μ c Q hm w q hq hq' _ hbad
  have hy : dist (f (j x)) (π z) ≤ L * q := by
    rw [← ht, he]
    exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hx.le L.coe_nonneg)
  obtain ⟨hn, hs, a, ha⟩ := htube x hy
  have hgood : |dist z (x : Completion G) - V (j x)| ≤ r :=
    le_of_not_gt fun h => hg ⟨hn, h⟩
  have hzw := dist_triangle z (x : Completion G) w
  have hzx := dist_triangle z w (x : Completion G)
  rw [dist_comm w] at hzx
  refine ⟨a, abs_le.mpr ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.mp hgood
  obtain ⟨h3, h4⟩ := abs_le.mp hs
  obtain ⟨h5, h6⟩ := abs_le.mp ha
  constructor <;> linarith

/-- Sample two balls for the same distance test, then collapse its scalar bands. -/
theorem marking_injective_of_sampling :
    ∀ (j : G → M) (f : M → Y) (μ : Measure G) [IsFiniteMeasure μ]
    (π : Completion G → Y) (L : ℝ≥0) (c : ℝ) (Q : ℕ)
    (_hl : LipschitzWith L π) (_ht : ∀ x : G, π (x : Completion G) = f (j x))
    (_hm : ∀ (x : G) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r))
    (_hs : Sampling j f μ π L c Q), Function.Injective π := by
  intro j f μ _ π L c Q hl ht hm hs z w he
  let F := {a : M | f a = π z}
  obtain ⟨hF, ν, hν, b, hb, k, A, hk, _, N, W, δ, hδ, hall⟩ := hs z
  let : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hF
  let : IsFiniteMeasure ν := hν
  obtain ⟨n, hn⟩ := exists_nat_gt (ν.real univ / b)
  let J := n + 1
  have hJ : ν.real univ < ((J : ℝ) + 1) * b := by
    apply (div_lt_iff₀ hb).mp
    exact hn.trans (by dsimp only [J]; push_cast; linarith)
  have ht0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hpow : Tendsto (fun r : ℝ => r ^ k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using ht0.pow k
  have hlim : Tendsto (fun r => 2 * (r ^ k + r + 2 * δ r) + 3 * (J : ℝ) * δ r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hpow.add ht0).add (hδ.const_mul 2)).const_mul 2).add
      (hδ.const_mul (3 * (J : ℝ)))
  apply dist_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hlim ?_) dist_nonneg
  filter_upwards [hall, self_mem_nhdsWithin, hpow.eventually (gt_mem_nhds zero_lt_one)]
    with r hr hr0 hr1
  obtain ⟨hd, hc, hbands, hbad, htube⟩ := hr
  have hrp : 0 < r := hr0
  have ha (v : Completion G) (hv : π z = π v) :=
    anchor_sample j f μ π L c Q hl ht hm z v hv r (r ^ k) (δ r)
      (pow_pos hrp _) (le_of_lt hr1) N (W (r ^ A)) (W r) hbad htube
  obtain ⟨a, ha0⟩ := ha z rfl
  obtain ⟨a', ha1⟩ := ha w he
  have hg := band_packing ν (fun a : F => W r a) hc.domRestrict (δ r) b hd hbands J
    (Nat.succ_pos _) hJ a' a
  rw [dist_self] at ha0
  have h0 := (abs_le.mp ha0).1
  have h1 := (abs_le.mp ha1).2
  have h2 := (abs_lt.mp hg).2
  linarith

end Metric.ScalarMarking
end
