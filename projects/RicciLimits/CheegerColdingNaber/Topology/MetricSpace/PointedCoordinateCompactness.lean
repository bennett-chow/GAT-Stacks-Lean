/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ApproximationLipschitzExtension
import CheegerColdingNaber.Topology.MetricSpace.ProperLipschitzCompactness
import CheegerColdingNaber.Topology.MetricSpace.PointedCoordinateConvergence
import CheegerColdingNaber.Topology.MetricSpace.PointedApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Coordinate control through expanding actual approximation maps. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric
/-- One approximation on an expanding ball at each index suffices for pointed convergence. -/
private theorem coordinates_of_expanding_approximations
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (p : Y)
    (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, ball (o n) (R n) → Y)
    (hbase : ∀ n, F n ⟨o n, by simpa using hR n⟩ = p)
    (hdist : ∀ n x y, |dist (F n x) (F n y) - dist x y| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball p (R n - δ n) → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, X n → ℝ) (v : Y → ℝ)
    (hcoord : ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x : ball (o n) (R n), (x : X n) ∈ ball (o n) r → dist (u n x) (v (F n x)) ≤ ε) :
    TendstoPointedGromovHausdorffWithCoordinates X o p u v := by
  intro r hr ε hε
  filter_upwards [hRtop.eventually_gt_atTop (r + 1),
    hδ.eventually_lt_const (show 0 < ε / 4 by positivity),
    hδ.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    hcoord r ε hε] with n hn hnε hnδ hnc
  let inc : ball (o n) r → ball (o n) (R n) :=
    Set.inclusion (ball_subset_ball (by linarith))
  refine ⟨fun x => F n (inc x), hbase n, ?_, ?_, ?_⟩
  · intro x y
    have hh := hdist n (inc x) (inc y)
    change |dist (F n (inc x)) (F n (inc y)) - dist x y| ≤ δ n at hh
    exact hh.trans (by linarith)
  · intro y hy
    have hy' : dist y p < r - ε := hy
    have hyR : y ∈ ball p (R n - δ n) := by change dist y p < _; linarith
    obtain ⟨x, hx⟩ := hdense n y hyR
    have hd := (abs_le.mp (hdist n x ⟨o n, by simpa using hR n⟩)).1
    rw [hbase n] at hd
    change -(δ n) ≤ dist (F n x) p - dist (x : X n) (o n) at hd
    have ht := dist_triangle (F n x) y p
    have hxr : (x : X n) ∈ ball (o n) r := by change dist (x : X n) (o n) < r; linarith
    exact ⟨⟨x, hxr⟩, hx.trans (by linarith)⟩
  · intro x
    exact hnc (inc x) x.property
end Metric


/-! Constructing the original scalar coordinate on a prescribed proper pointed limit. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Metric

/-- Centered scalar functions which are eventually arbitrarily close to
1-Lipschitz on every fixed source ball have an actual coordinate-convergent
subsequence on the prescribed proper pointed limit. The limit function is
constructed from the original functions and the actual approximation maps. -/
theorem TendstoPointedGromovHausdorff.exists_coordinate_subseq
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (hlim : TendstoPointedGromovHausdorff X o p)
    (u : ∀ i, X i → ℝ) (hu0 : ∀ i, u i (o i) = 0)
    (hLip : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (ball (o i) R)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ℝ,
      LipschitzWith 1 v ∧ v p = 0 ∧
      TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
        (fun i => o (φ i)) p (fun i => u (φ i)) v := by
  let R : ℕ → ℝ := fun i => (i : ℝ) + 1
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hR (i : ℕ) : 0 < R i := by dsimp [R]; positivity
  have hδp (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  have hδ1 (i : ℕ) : δ i ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  let K : ℕ → ℝ≥0 := fun i => ⟨1 + δ i, by have := hδp i; positivity⟩
  have hK (i : ℕ) : 1 < K i := by
    change (1 : ℝ) < 1 + δ i
    linarith [hδp i]
  have hK2 (i : ℕ) : K i ≤ 2 := by
    change 1 + δ i ≤ (2 : ℝ)
    linarith [hδ1 i]
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
    · intro i; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, hprops⟩ := extraction_forall_of_eventually (fun i =>
    (hlim (R i) (hR i) (δ i) (hδp i)).and (hLip (R i) (hR i) (K i) (hK i)))
  choose F hF0 hFd hFden using fun i => (hprops i).1
  let : ∀ i, Nonempty (ball (o (φ i)) (R i)) :=
    fun i => ⟨⟨o (φ i), mem_ball_self (hR i)⟩⟩
  have hul (i : ℕ) : LipschitzWith (K i)
      (fun x : ball (o (φ i)) (R i) => u (φ i) x) :=
    fun x y => (hprops i).2 x.property y.property
  choose V hV hclose using fun i => (hul i).exists_extension_of_distortion
    (F i) (hFd i)
  have hb (i : ℕ) : |V i p| ≤ 2 := by
    have hh := hclose i ⟨o (φ i), mem_ball_self (hR i)⟩
    rw [hF0 i, hu0, sub_zero] at hh
    have hm := mul_le_mul_of_nonneg_left (hδ1 i) (K i).coe_nonneg
    have hk : (K i : ℝ) ≤ 2 := hK2 i
    nlinarith
  obtain ⟨ψ, hψ, v, _, _, hconv⟩ := exists_locally_uniform_subseq_of_lipschitzWith
    p V (fun i => (hV i).weaken (hK2 i)) hb
  have hvlim (z : Z) : Tendsto (fun i => V (ψ i) z) atTop (𝓝 (v z)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv (dist z p + 1) ε hε)
    refine ⟨N, fun i hi => ?_⟩
    have hh := hN i hi z (show z ∈ closedBall p (dist z p + 1) by
      change dist z p ≤ dist z p + 1; linarith)
    simpa only [Real.dist_eq] using hh
  have hKlim : Tendsto (fun i => (K (ψ i) : ℝ)) atTop (𝓝 1) := by
    change Tendsto (fun i => 1 + δ (ψ i)) atTop (𝓝 1)
    simpa only [add_zero, Function.comp_apply] using
      tendsto_const_nhds.add (hδzero.comp hψ.tendsto_atTop)
  have hv : LipschitzWith 1 v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := le_of_tendsto_of_tendsto' ((hvlim x).dist (hvlim y))
      (hKlim.mul_const (dist x y)) (fun i => (hV (ψ i)).dist_le_mul x y)
    simpa only [NNReal.coe_one, one_mul] using hh
  have herrzero : Tendsto (fun i => (K (ψ i) : ℝ) * δ (ψ i)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hKlim.mul (hδzero.comp hψ.tendsto_atTop)
  have hpzero : v p = 0 := by
    have ht : Tendsto (fun i => V (ψ i) p) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (herrzero.eventually_lt_const hε)
      refine ⟨N, fun i hi => ?_⟩
      have hh := hclose (ψ i) ⟨o (φ (ψ i)), mem_ball_self (hR (ψ i))⟩
      rw [hF0, hu0, sub_zero] at hh
      simpa only [Real.dist_eq, sub_zero] using hh.trans_lt (hN i hi)
    exact tendsto_nhds_unique (hvlim p) ht
  refine ⟨φ ∘ ψ, hφ.comp hψ, v, hv, hpzero, ?_⟩
  apply coordinates_of_expanding_approximations
    (fun i => X (φ (ψ i))) (fun i => o (φ (ψ i))) p
    (R ∘ ψ) (δ ∘ ψ) (fun i => hR (ψ i)) (hRtop.comp hψ.tendsto_atTop)
    (hδzero.comp hψ.tendsto_atTop) (fun i => F (ψ i))
    (fun i => hF0 (ψ i)) (fun i => hFd (ψ i)) (fun i => hFden (ψ i))
    (fun i => u (φ (ψ i))) v
  intro r ε hε
  filter_upwards [hconv (r + 1) (ε / 2) (by positivity),
    (hδzero.comp hψ.tendsto_atTop).eventually_lt_const
      (show 0 < ε / 4 by positivity),
    (hδzero.comp hψ.tendsto_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with i hi hδε hδsmall
  simp only [Function.comp_apply] at hδε hδsmall
  intro x hx
  have hd := (abs_le.mp (hFd (ψ i) x
    ⟨o (φ (ψ i)), mem_ball_self (hR (ψ i))⟩)).2
  rw [hF0] at hd
  change dist (F (ψ i) x) p - dist (x : X (φ (ψ i))) (o (φ (ψ i))) ≤ δ (ψ i) at hd
  have hx' : dist (x : X (φ (ψ i))) (o (φ (ψ i))) < r := hx
  have htarget : F (ψ i) x ∈ closedBall p (r + 1) := by
    change dist (F (ψ i) x) p ≤ r + 1
    linarith
  have hc := hi (F (ψ i) x) htarget
  have he := hclose (ψ i) x
  have hprod : (K (ψ i) : ℝ) * δ (ψ i) ≤ 2 * δ (ψ i) :=
    mul_le_mul_of_nonneg_right (hK2 (ψ i)) (hδp (ψ i)).le
  have htri := dist_triangle (u (φ (ψ i)) x) (V (ψ i) (F (ψ i) x)) (v (F (ψ i) x))
  simp only [Real.dist_eq] at htri
  rw [abs_sub_comm (u (φ (ψ i)) x) (V (ψ i) (F (ψ i) x))] at htri
  change |u (φ (ψ i)) x - v (F (ψ i) x)| ≤ ε
  linarith
end Metric
