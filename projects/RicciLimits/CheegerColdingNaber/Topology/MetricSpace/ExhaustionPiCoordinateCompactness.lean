/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ApproximationPiExtension
import CheegerColdingNaber.Topology.MetricSpace.ProperMapCompactness
import CheegerColdingNaber.Topology.MetricSpace.ApproximationLipschitzExtension
import CheegerColdingNaber.Topology.MetricSpace.ProperLipschitzCompactness
import CheegerColdingNaber.Topology.MetricSpace.PointedApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Finite coordinate limits retaining every original map of a coherent metric exhaustion. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BigOperators
namespace Metric

/-- Locally almost 1-Lipschitz original finite coordinate families have a common limit
along the given coherent exhaustion maps. The maps are retained at every fixed
radius, so any existing weak measure limits along them survive reindexing. -/
theorem exists_original_pi_coordinate_limit_on_exhaustion
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hmono : Monotone R)
    (F : ∀ m i, closedBall (o i) (R m) → Z)
    (hbase : ∀ m i, F m i ⟨o i, mem_closedBall_self (hR m)⟩ = p)
    (δ ε : ℕ → ℕ → ℝ)
    (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) - dist x y| ≤ δ m i)
    (hoverlap : ∀ m i x, dist (F m i x)
      (F (m + 1) i (Set.inclusion
        (closedBall_subset_closedBall (hmono (Nat.le_succ m))) x)) ≤ ε m i)
    {ι : Type*} [Fintype ι]
    (u : ∀ i, X i → ι → ℝ) (hu0 : ∀ i, u i (o i) = 0)
    (hLip : ∀ m, ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (closedBall (o i) (R m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ι → ℝ,
      LipschitzWith 1 v ∧ v p = 0 ∧
      ∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : closedBall (o (φ i)) (R m), dist (u (φ i) x) (v (F m (φ i) x)) ≤ a := by
  let η : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hηp (i : ℕ) : 0 < η i := by dsimp [η]; positivity
  have hη1 (i : ℕ) : η i ≤ 1 := by
    dsimp [η]
    rw [div_le_iff₀ (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  have hηzero : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K : ℕ → ℝ≥0 := fun i => ⟨1 + η i, by have := hηp i; positivity⟩
  have hK (i : ℕ) : 1 < K i := by
    change (1 : ℝ) < 1 + η i
    linarith [hηp i]
  have hK2 (i : ℕ) : K i ≤ 2 := by
    change 1 + η i ≤ (2 : ℝ)
    linarith [hη1 i]
  have hfinite (i : ℕ) : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (i + 1),
      δ m n ≤ η i ∧ ε m n ≤ η i / ((i : ℝ) + 1) := by
    apply (Filter.eventually_all_finset _).mpr
    intro m _
    filter_upwards [(hδ m).eventually_lt_const (hηp i),
      (hε m).eventually_lt_const
        (show 0 < η i / ((i : ℝ) + 1) by have := hηp i; positivity)] with n hnδ hnε
    exact ⟨hnδ.le, hnε.le⟩
  obtain ⟨φ, hφ, hprops⟩ := extraction_forall_of_eventually (fun i =>
    (hfinite i).and (hLip i (K i) (hK i)))
  have hδnonneg (m n : ℕ) : 0 ≤ δ m n := by
    simpa only [dist_self, sub_self, abs_zero] using
      hdis m n ⟨o n, mem_closedBall_self (hR m)⟩ ⟨o n, mem_closedBall_self (hR m)⟩
  let : ∀ i, Nonempty (closedBall (o (φ i)) (R i)) :=
    fun i => ⟨⟨o (φ i), mem_closedBall_self (hR i)⟩⟩
  have hul (i : ℕ) : LipschitzWith (K i)
      (fun x : closedBall (o (φ i)) (R i) => u (φ i) x) :=
    fun x y => (hprops i).2 x.property y.property
  choose V hV hclose using fun i => (hul i).exists_pi_extension_of_distortion
    (F i (φ i)) (hdis i (φ i))
  have hb (i : ℕ) : dist (V i p) 0 ≤ 2 := by
    have hh := hclose i ⟨o (φ i), mem_closedBall_self (hR i)⟩
    rw [hbase, hu0] at hh
    have hδi := ((hprops i).1 i (by simp)).1
    have hm := mul_le_mul_of_nonneg_left (hδi.trans (hη1 i)) (K i).coe_nonneg
    have hk : (K i : ℝ) ≤ 2 := hK2 i
    nlinarith
  obtain ⟨ψ, hψ, v, _, _, hconv⟩ := exists_locally_uniform_subseq_of_lipschitzWith_proper_target
    p (0 : ι → ℝ) V (fun i => (hV i).weaken (hK2 i)) hb
  have hvlim (z : Z) : Tendsto (fun i => V (ψ i) z) atTop (𝓝 (v z)) := by
    apply Metric.tendsto_atTop.mpr
    intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv (dist z p + 1) a ha)
    refine ⟨N, fun i hi => ?_⟩
    have hh := hN i hi z (show z ∈ closedBall p (dist z p + 1) by
      change dist z p ≤ dist z p + 1; linarith)
    exact hh
  have hKlim : Tendsto (fun i => (K (ψ i) : ℝ)) atTop (𝓝 1) := by
    change Tendsto (fun i => 1 + η (ψ i)) atTop (𝓝 1)
    simpa only [add_zero, Function.comp_apply] using
      tendsto_const_nhds.add (hηzero.comp hψ.tendsto_atTop)
  have hv : LipschitzWith 1 v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := le_of_tendsto_of_tendsto' ((hvlim x).dist (hvlim y))
      (hKlim.mul_const (dist x y)) (fun i => (hV (ψ i)).dist_le_mul x y)
    simpa only [NNReal.coe_one, one_mul] using hh
  have hpzero : v p = 0 := by
    have hbound (i : ℕ) : dist (V i p) 0 ≤ 2 * η i := by
      have hh := hclose i ⟨o (φ i), mem_closedBall_self (hR i)⟩
      rw [hbase, hu0] at hh
      exact hh.trans (mul_le_mul (hK2 i) ((hprops i).1 i (by simp)).1
        (hδnonneg i (φ i)) (by norm_num))
    have ht : Tendsto (fun i => V (ψ i) p) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro a ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hηzero.comp hψ.tendsto_atTop).eventually_lt_const
          (show 0 < a / 2 by positivity))
      refine ⟨N, fun i hi => ?_⟩
      have hh := hbound (ψ i)
      have hn : η (ψ i) < a / 2 := hN i hi
      linarith
    exact tendsto_nhds_unique (hvlim p) ht
  have hcoh (m i : ℕ) (hmi : m ≤ i) (x : closedBall (o (φ i)) (R m)) :
      dist (F m (φ i) x)
        (F i (φ i) (Set.inclusion (closedBall_subset_closedBall (hmono hmi)) x)) ≤ η i := by
    have hFeq {j k : ℕ} (hj : m ≤ j) (hk : m ≤ k) (heq : j = k) :
        F j (φ i) (Set.inclusion (closedBall_subset_closedBall (hmono hj)) x) =
          F k (φ i) (Set.inclusion (closedBall_subset_closedBall (hmono hk)) x) := by
      subst k
      rfl
    let A : ℕ → Z := fun k => F (m + k) (φ i)
      (Set.inclusion (closedBall_subset_closedBall
        (hmono (Nat.le_add_right m k))) x)
    have hs : dist (A 0) (A (i - m)) ≤
        ∑ _k ∈ Finset.range (i - m), η i / ((i : ℝ) + 1) := by
      apply dist_le_range_sum_of_dist_le (i - m)
      intro k hk
      have hki : m + k ≤ i := by omega
      have hh := hoverlap (m + k) (φ i)
        (Set.inclusion (closedBall_subset_closedBall
          (hmono (Nat.le_add_right m k))) x)
      have he := ((hprops i).1 (m + k) (Finset.mem_range.mpr (by omega))).2
      have hnext : A (k + 1) = F ((m + k) + 1) (φ i)
          (Set.inclusion (closedBall_subset_closedBall (hmono (by omega))) x) :=
        hFeq (Nat.le_add_right m (k + 1)) (by omega) (by omega)
      rw [hnext]
      exact hh.trans he
    have hcount : ((i - m : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
      have hh : ((i - m : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i m
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ η i / ((i : ℝ) + 1) by have := hηp i; positivity)
    have hcancel : ((i : ℝ) + 1) * (η i / ((i : ℝ) + 1)) = η i := by
      field_simp
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hh := hs.trans (by simpa only [hcancel] using hmul)
    have hA0 : A 0 = F m (φ i) x := rfl
    have hAi : A (i - m) = F i (φ i)
        (Set.inclusion (closedBall_subset_closedBall (hmono hmi)) x) :=
      hFeq (Nat.le_add_right m (i - m)) hmi (by omega)
    rw [hA0, hAi] at hh
    exact hh
  refine ⟨φ ∘ ψ, hφ.comp hψ, v, hv, hpzero, ?_⟩
  intro m a ha
  filter_upwards [hconv (R m + 1) (a / 2) (by positivity),
    (hηzero.comp hψ.tendsto_atTop).eventually_lt_const
      (show 0 < a / 8 by positivity),
    hψ.tendsto_atTop.eventually (eventually_ge_atTop m)] with i hi hηa hmi
  change ∀ x : closedBall (o (φ (ψ i))) (R m),
    dist (u (φ (ψ i)) x) (v (F m (φ (ψ i)) x)) ≤ a
  have hηa' : η (ψ i) < a / 8 := hηa
  intro x
  have hδm := ((hprops (ψ i)).1 m (Finset.mem_range.mpr (by omega))).1
  have hd := (abs_le.mp (hdis m (φ (ψ i)) x
    ⟨o (φ (ψ i)), mem_closedBall_self (hR m)⟩)).2
  rw [hbase] at hd
  have htarget : F m (φ (ψ i)) x ∈ closedBall p (R m + 1) := by
    change dist (F m (φ (ψ i)) x) p ≤ R m + 1
    have hx : dist (x : X (φ (ψ i))) (o (φ (ψ i))) ≤ R m := x.property
    change dist (F m (φ (ψ i)) x) p -
      dist (x : X (φ (ψ i))) (o (φ (ψ i))) ≤ δ m (φ (ψ i)) at hd
    linarith [hη1 (ψ i)]
  let xi : closedBall (o (φ (ψ i))) (R (ψ i)) :=
    Set.inclusion (closedBall_subset_closedBall (hmono hmi)) x
  have hfirst := hclose (ψ i) xi
  have hδi := ((hprops (ψ i)).1 (ψ i) (by simp)).1
  have hfirstbound : (K (ψ i) : ℝ) * δ (ψ i) (φ (ψ i)) ≤ 2 * η (ψ i) :=
    mul_le_mul (hK2 (ψ i)) hδi (hδnonneg (ψ i) (φ (ψ i))) (by norm_num)
  have hbetween := (hV (ψ i)).dist_le_mul_of_le (hcoh m (ψ i) hmi x)
  have hbetweenbound : (K (ψ i) : ℝ) * η (ψ i) ≤ 2 * η (ψ i) :=
    mul_le_mul_of_nonneg_right (hK2 (ψ i)) (hηp (ψ i)).le
  have hlast := hi (F m (φ (ψ i)) x) htarget
  have htri := dist_triangle4 (u (φ (ψ i)) x)
    (V (ψ i) (F (ψ i) (φ (ψ i)) xi)) (V (ψ i) (F m (φ (ψ i)) x))
    (v (F m (φ (ψ i)) x))
  rw [dist_comm (u (φ (ψ i)) x)
    (V (ψ i) (F (ψ i) (φ (ψ i)) xi))] at htri
  rw [dist_comm (V (ψ i) (F (ψ i) (φ (ψ i)) xi))
    (V (ψ i) (F m (φ (ψ i)) x))] at htri
  change dist (V (ψ i) (F (ψ i) (φ (ψ i)) xi)) (u (φ (ψ i)) x) ≤ _ at hfirst
  change dist (u (φ (ψ i)) x) (v (F m (φ (ψ i)) x)) ≤ a
  linarith
end Metric
