/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.CountableProperMapCompactness
import CheegerColdingNaber.Topology.MetricSpace.ApproximationLipschitzExtension
import CheegerColdingNaber.Topology.MetricSpace.CompatibleApproximation
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionCoordinateConvergence
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-! Local original coordinate compactness with independently bounded fixed radii. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BigOperators
namespace Metric

/-- Eventual scalar Lipschitz bounds on each fixed source radius yield one
continuous limit along every original coherent exhaustion map. The constants
may grow arbitrarily with radius. No asymptotic unit bound or Hessian estimate
is needed. The resulting local Lipschitz constants are the original ones. -/
theorem exists_original_local_coordinate_limit_on_exhaustion
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hmono : Monotone R)
    (hRtop : Tendsto R atTop atTop)
    (F : ∀ m i, closedBall (o i) (R m) → Z)
    (hbase : ∀ m i, F m i ⟨o i, mem_closedBall_self (hR m)⟩ = p)
    (δ ε : ℕ → ℕ → ℝ)
    (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) - dist x y| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball p (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (hoverlap : ∀ m i x, dist (F m i x)
      (F (m + 1) i (Set.inclusion
        (closedBall_subset_closedBall (hmono (Nat.le_succ m))) x)) ≤ ε m i)
    (u : ∀ i, X i → ℝ) (hu0 : ∀ i, u i (o i) = 0)
    (K : ℕ → ℝ≥0)
    (hLip : ∀ m, ∀ᶠ i in atTop,
      LipschitzOnWith (K m) (u i) (closedBall (o i) (R m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ℝ,
      Continuous v ∧ v p = 0 ∧
      (∀ m, LipschitzOnWith (K m) v (ball p (R m))) ∧
      (∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : closedBall (o (φ i)) (R m),
          dist (u (φ i) x) (v (F m (φ i) x)) ≤ a) ∧
      TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
        (fun i => o (φ i)) p (fun i => u (φ i)) v := by
  have hchoice (i m : ℕ) : ∃ f : Z → ℝ,
      LipschitzWith (K m) f ∧ dist (f p) 0 ≤ K m ∧
      (LipschitzOnWith (K m) (u i) (closedBall (o i) (R m)) ∧ δ m i ≤ 1 →
        ∀ x, dist (f (F m i x)) (u i x) ≤ K m * δ m i) := by
    by_cases hgood : LipschitzOnWith (K m) (u i) (closedBall (o i) (R m)) ∧ δ m i ≤ 1
    · let : Nonempty (closedBall (o i) (R m)) :=
        ⟨⟨o i, mem_closedBall_self (hR m)⟩⟩
      have hl : LipschitzWith (K m)
          (fun x : closedBall (o i) (R m) => u i x) :=
        fun x y => hgood.1 x.property y.property
      obtain ⟨f, hf, hc⟩ := hl.exists_extension_of_distortion (F m i) (hdis m i)
      refine ⟨f, hf, ?_, fun _ x => by simpa only [Real.dist_eq] using hc x⟩
      have hh := hc ⟨o i, mem_closedBall_self (hR m)⟩
      rw [hbase, hu0] at hh
      have hm := mul_le_mul_of_nonneg_left hgood.2 (K m).coe_nonneg
      simpa only [Real.dist_eq, mul_one] using hh.trans hm
    · exact ⟨fun _ => 0, LipschitzWith.const' 0, by simp, fun h => (hgood h).elim⟩
  choose f hf hb hclose using hchoice
  have happrox (m : ℕ) : ∀ᶠ i in atTop,
      ∀ x, dist (f i m (F m i x)) (u i x) ≤ K m * δ m i := by
    filter_upwards [hLip m, (hδ m).eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with i hi hdi
    exact hclose i m ⟨hi, hdi.le⟩
  obtain ⟨φ, hφ, w, hw, _, hconv⟩ :=
    exists_locally_uniform_subseq_of_countable_lipschitz_family
      p (0 : ℝ) K (fun m => (K m : ℝ)) f hf hb
  have hwlim (m : ℕ) (z : Z) :
      Tendsto (fun i => f (φ i) m z) atTop (𝓝 (w m z)) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hconv m (dist z p) a ha] with i hi
    exact hi z (by change dist z p ≤ dist z p; rfl)
  have hw0 (m : ℕ) : w m p = 0 := by
    have ht : Tendsto (fun i => (K m : ℝ) * δ m (φ i)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((hδ m).comp hφ.tendsto_atTop).const_mul (K m : ℝ)
    have hh : dist (w m p) 0 ≤ 0 :=
      le_of_tendsto_of_tendsto ((hwlim m p).dist tendsto_const_nhds) ht (by
        filter_upwards [hφ.tendsto_atTop.eventually (happrox m)] with i hi
        have hx := hi ⟨o (φ i), mem_closedBall_self (hR m)⟩
        simpa only [hbase, hu0] using hx)
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  let E : ℕ → ℕ → ℕ → ℝ := fun m n i => ∑ t ∈ Finset.Ico m n, ε t i
  have hE (m n : ℕ) : Tendsto (E m n) atTop (𝓝 0) :=
    tendsto_sum_Ico_approximation_errors hε m n
  have hcoh (m n i : ℕ) (hmn : m ≤ n) (x : closedBall (o i) (R m)) :
      dist (F m i x)
        (F n i (Set.inclusion (closedBall_subset_closedBall (hmono hmn)) x)) ≤ E m n i := by
    exact dist_nested_approximations_le (fun j => closedBall (o i) (R j))
      (fun j k hjk => closedBall_subset_closedBall (hmono hjk))
      (fun j => F j i) (fun j => ε j i) (fun j => hoverlap j i) hmn x
  have hcompatible (m n : ℕ) (hmn : m ≤ n) : EqOn (w m) (w n) (ball p (R m)) := by
    intro z hz
    have ht : Tendsto (fun i => 2 * (K m : ℝ) * δ m (φ i) +
        (K n : ℝ) * (δ m (φ i) + E m n (φ i) + δ n (φ i))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, Function.comp_def] using
        (((hδ m).const_mul (2 * (K m : ℝ))).add
          ((((hδ m).add (hE m n)).add (hδ n)).const_mul (K n : ℝ))).comp
            hφ.tendsto_atTop
    have hh : dist (w m z) (w n z) ≤ 0 :=
      le_of_tendsto_of_tendsto ((hwlim m z).dist (hwlim n z)) ht (by
        filter_upwards [hφ.tendsto_atTop.eventually (happrox m),
          hφ.tendsto_atTop.eventually (happrox n)] with i him hin
        obtain ⟨x, hx⟩ := hdense m (φ i) z hz
        let y : closedBall (o (φ i)) (R n) :=
          Set.inclusion (closedBall_subset_closedBall (hmono hmn)) x
        have hxy : dist (F m (φ i) x) (F n (φ i) y) ≤ E m n (φ i) :=
          hcoh m n (φ i) hmn x
        have hzn : dist z (F n (φ i) y) ≤ δ m (φ i) + E m n (φ i) := by
          have hh := dist_triangle z (F m (φ i) x) (F n (φ i) y)
          rw [dist_comm z (F m (φ i) x)] at hh
          linarith
        have hm := (hf (φ i) m).dist_le_mul_of_le
          (show dist z (F m (φ i) x) ≤ δ m (φ i) by
            simpa only [dist_comm] using hx)
        have hn := (hf (φ i) n).dist_le_mul_of_le hzn
        have hmx := him x
        have hny := hin y
        have hleft := dist_triangle (f (φ i) m z) (f (φ i) m (F m (φ i) x))
          (u (φ i) x)
        have hright := dist_triangle (f (φ i) n z) (f (φ i) n (F n (φ i) y))
          (u (φ i) x)
        have hall := dist_triangle (f (φ i) m z) (u (φ i) x) (f (φ i) n z)
        rw [dist_comm (u (φ i) x) (f (φ i) n z)] at hall
        change dist (f (φ i) n (F n (φ i) y)) (u (φ i) x) ≤ _ at hny
        linarith)
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  let G : ∀ m, C(ball p (R m), ℝ) := fun m =>
    ⟨fun z => w m z, (hw m).continuous.comp continuous_subtype_val⟩
  have hG (m n : ℕ) (z : Z) (hm : z ∈ ball p (R m)) (hn : z ∈ ball p (R n)) :
      G m ⟨z, hm⟩ = G n ⟨z, hn⟩ := by
    rcases le_total m n with hmn | hnm
    · exact hcompatible m n hmn hm
    · exact (hcompatible n m hnm hn).symm
  have hcover (z : Z) : ∃ m, ball p (R m) ∈ 𝓝 z := by
    obtain ⟨m, hm⟩ := (hRtop.eventually_gt_atTop (dist z p)).exists
    exact ⟨m, isOpen_ball.mem_nhds hm⟩
  let v : C(Z, ℝ) := ContinuousMap.liftCover (fun m => ball p (R m)) G hG hcover
  have hveq (m : ℕ) (z : Z) (hz : z ∈ ball p (R m)) : v z = w m z :=
    ContinuousMap.liftCover_coe (S := fun m => ball p (R m))
      (φ := G) (hφ := hG) (hS := hcover) ⟨z, hz⟩
  have hv0 : v p = 0 := by
    obtain ⟨m, hm⟩ := (hRtop.eventually_gt_atTop 0).exists
    rw [hveq m p (mem_ball_self hm), hw0]
  have hvlip (m : ℕ) : LipschitzOnWith (K m) v (ball p (R m)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hveq m x hx, hveq m y hy]
    exact (hw m).dist_le_mul x y
  have hfinal (m : ℕ) (a : ℝ) (ha : 0 < a) : ∀ᶠ i in atTop,
      ∀ x : closedBall (o (φ i)) (R m),
        dist (u (φ i) x) (v (F m (φ i) x)) ≤ a := by
    obtain ⟨n, hmn, hn⟩ :=
      ((eventually_ge_atTop m).and (hRtop.eventually_gt_atTop (R m + 1))).exists
    have ht : Tendsto (fun i => (K n : ℝ) * (δ n (φ i) + E m n (φ i)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero, Function.comp_def] using
        (((hδ n).add (hE m n)).const_mul (K n : ℝ)).comp hφ.tendsto_atTop
    filter_upwards [hφ.tendsto_atTop.eventually (happrox n),
      ((hδ m).comp hφ.tendsto_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      ht.eventually_lt_const (show 0 < a / 2 by positivity),
      hconv n (R m + 1) (a / 2) (by positivity)] with i hi hdi hei hci
    change δ m (φ i) < 1 at hdi
    intro x
    have hd := (abs_le.mp (hdis m (φ i) x
      ⟨o (φ i), mem_closedBall_self (hR m)⟩)).2
    rw [hbase] at hd
    change dist (F m (φ i) x) p - dist (x : X (φ i)) (o (φ i)) ≤ δ m (φ i) at hd
    have hx : dist (x : X (φ i)) (o (φ i)) ≤ R m := x.property
    have htarget : F m (φ i) x ∈ closedBall p (R m + 1) := by
      change dist (F m (φ i) x) p ≤ R m + 1
      linarith
    have htargetn : F m (φ i) x ∈ ball p (R n) := by
      change dist (F m (φ i) x) p < R n
      linarith
    let y : closedBall (o (φ i)) (R n) :=
      Set.inclusion (closedBall_subset_closedBall (hmono hmn)) x
    have h1 := hi y
    have h2 := (hf (φ i) n).dist_le_mul_of_le (hcoh m n (φ i) hmn x)
    have h3 := hci (F m (φ i) x) htarget
    have hall := dist_triangle4 (u (φ i) x) (f (φ i) n (F n (φ i) y))
      (f (φ i) n (F m (φ i) x)) (w n (F m (φ i) x))
    rw [dist_comm (u (φ i) x) (f (φ i) n (F n (φ i) y)),
      dist_comm (f (φ i) n (F n (φ i) y)) (f (φ i) n (F m (φ i) x))] at hall
    change dist (f (φ i) n (F n (φ i) y)) (u (φ i) x) ≤ _ at h1
    rw [hveq n (F m (φ i) x) htargetn]
    linarith
  refine ⟨φ, hφ, v, v.continuous, hv0, hvlip, hfinal, ?_⟩
  exact tendstoPointedGromovHausdorffWithCoordinates_of_exhaustion
    (fun i => X (φ i)) (fun i => o (φ i)) p R hR hRtop
    (fun m i => F m (φ i)) (fun m i => hbase m (φ i))
    (fun m i => δ m (φ i)) (fun m => (hδ m).comp hφ.tendsto_atTop)
    (fun m i => hdis m (φ i)) (fun m i => hdense m (φ i))
    (fun i => u (φ i)) v hfinal
end Metric
