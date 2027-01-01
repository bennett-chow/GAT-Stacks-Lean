/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Topology.MetricSpace.LipschitzProduct

/-! Concrete Lipschitz recovery of bounded compactly supported scalar tests through
additive distance approximations. Infimal extension removes the additive
Lipschitz error, and an explicit radial cutoff controls the support. -/

noncomputable section
open Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Estimates

/-- An additive Lipschitz error on a nonempty observation set admits a genuine
Lipschitz approximation on the ambient metric space, with the same multiplicative
constant and at most the original additive scalar error. -/
theorem exists_lipschitz_approximation_of_additive_error
    {X : Type*} [PseudoMetricSpace X] {S : Set X} (hS : S.Nonempty)
    (f : S → ℝ) (L : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoarse : ∀ x y : S, f x ≤ f y + (L : ℝ) * dist (x : X) y + ε) :
    ∃ u : X → ℝ, LipschitzWith L u ∧ ∀ x : S, |u x - f x| ≤ ε := by
  let : Nonempty S := hS.to_subtype
  let u := fun x : X => ⨅ y : S, f y + (L : ℝ) * dist x y
  have hbelow (x : X) : BddBelow (range fun y : S => f y + (L : ℝ) * dist x y) := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨f ⟨z, hz⟩ - ε - (L : ℝ) * dist x z, ?_⟩
    rintro a ⟨y, rfl⟩
    have hc := hcoarse ⟨z, hz⟩ y
    have ht := mul_le_mul_of_nonneg_left (dist_triangle_left z (y : X) x) L.coe_nonneg
    dsimp only [Subtype.coe_mk] at hc
    linarith only [hc, ht]
  have hLip : LipschitzWith L u := by
    apply LipschitzWith.of_le_add_mul L
    intro x y
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => ?_
    rw [sub_le_iff_le_add]
    calc
      u x ≤ f z + (L : ℝ) * dist x z := ciInf_le (hbelow x) z
      _ ≤ f z + (L : ℝ) * dist y z + (L : ℝ) * dist x y := by
        have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (z : X)) L.coe_nonneg
        linarith only [ht]
  refine ⟨u, hLip, ?_⟩
  intro x
  have hlo : f x - ε ≤ u x := by
    apply le_ciInf
    intro y
    linarith only [hcoarse x y]
  have hhi : u x ≤ f x := by
    simpa only [dist_self, mul_zero, add_zero] using ciInf_le (hbelow x) x
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi, hε]⟩

/-- Bounded coarse scalar data have a bounded Lipschitz approximation. Clipping
preserves the Lipschitz constant and does not enlarge the observation error. -/
theorem exists_bounded_lipschitz_approximation_of_additive_error
    {X : Type*} [PseudoMetricSpace X] {S : Set X} (hS : S.Nonempty)
    (f : S → ℝ) (L C : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoarse : ∀ x y : S, f x ≤ f y + (L : ℝ) * dist (x : X) y + ε)
    (hf : ∀ x : S, |f x| ≤ C) :
    ∃ u : X → ℝ, LipschitzWith L u ∧ (∀ x, |u x| ≤ C) ∧
      ∀ x : S, |u x - f x| ≤ ε := by
  obtain ⟨v, hv, herr⟩ := exists_lipschitz_approximation_of_additive_error hS f L hε hcoarse
  let clip := fun a : ℝ => max (-(C : ℝ)) (min (C : ℝ) a)
  have hclip : LipschitzWith 1 clip :=
    (LipschitzWith.id.const_min (C : ℝ)).const_max (-(C : ℝ))
  have hLip : LipschitzWith L (fun x => clip (v x)) := by
    simpa only [one_mul, Function.comp_def] using hclip.comp hv
  refine ⟨fun x => clip (v x), hLip, ?_, ?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [C.coe_nonneg]) (min_le_left _ _)⟩
  · intro x
    have heq : clip (f x) = f x := by
      dsimp only [clip]
      rw [min_eq_right (abs_le.mp (hf x)).2, max_eq_right (abs_le.mp (hf x)).1]
    have hd := hclip.dist_le_mul (v x) (f x)
    simp only [heq, NNReal.coe_one, one_mul, Real.dist_eq] at hd
    exact hd.trans (herr x)

/-- An actual additive distance approximation transports every bounded Lipschitz
limit test to a bounded Lipschitz source function with explicit scalar error.
No regularity of the approximation map is required. -/
theorem exists_bounded_lipschitz_test_of_distance_error
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set X} (hS : S.Nonempty) (F : S → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ x y : S, dist (F x) (F y) ≤ dist (x : X) y + δ)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C) :
    ∃ u : X → ℝ, LipschitzWith L u ∧ (∀ x, |u x| ≤ C) ∧
      ∀ x : S, |u x - φ (F x)| ≤ (L : ℝ) * δ := by
  apply exists_bounded_lipschitz_approximation_of_additive_error hS (fun x => φ (F x)) L C
    (mul_nonneg L.coe_nonneg hδ) _ (fun x => hC (F x))
  intro x y
  have hb := hφ.le_add_mul (F x) (F y)
  have ht := mul_le_mul_of_nonneg_left (hF x y) L.coe_nonneg
  linarith only [hb, ht]

/-- A metric radial cutoff has an explicit Lipschitz constant and compact support
whenever its outer closed ball is compact. -/
theorem exists_lipschitz_radial_cutoff
    {X : Type*} [PseudoMetricSpace X] (o : X) {a b : ℝ} (hab : a < b)
    (hcompact : IsCompact (Metric.closedBall o b)) :
    ∃ χ : X → ℝ, LipschitzWith (Real.toNNReal (1 / (b - a))) χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ Metric.closedBall o b ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall o a, χ x = 1) := by
  let k : ℝ≥0 := Real.toNNReal (1 / (b - a))
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hk : (k : ℝ) = 1 / (b - a) := Real.coe_toNNReal _ (by positivity)
  let q := fun x : X => (b - dist x o) / (b - a)
  have hq : LipschitzWith k q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have heq : dist (q x) (q y) = |dist x o - dist y o| / (b - a) := by
      rw [Real.dist_eq]
      dsimp only [q]
      rw [← sub_div, show (b - dist x o) - (b - dist y o) = -(dist x o - dist y o) by ring,
        abs_div, abs_neg, abs_of_pos hgap]
    rw [heq, hk]
    have hb := div_le_div_of_nonneg_right (abs_dist_sub_le x y o) hgap.le
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hb
  let χ := fun x => min 1 (max 0 (q x))
  have hχ : LipschitzWith k χ := (hq.const_max 0).const_min 1
  have hχ01 (x : X) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hzero (x : X) (hx : b ≤ dist x o) : χ x = 0 := by
    have hq0 : q x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hgap.le
    dsimp only [χ]
    rw [max_eq_left hq0, min_eq_right zero_le_one]
  have hsupp : tsupport χ ⊆ Metric.closedBall o b := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hd : b < dist x o := not_le.mp hn
    exact hx (hzero x hd.le)
  refine ⟨χ, hχ, hcompact.of_isClosed_subset (isClosed_tsupport χ) hsupp,
    hsupp, hχ01, ?_⟩
  intro x hx
  have hq1 : 1 ≤ q x := (le_div_iff₀ hgap).mpr (by
    change dist x o ≤ a at hx
    linarith only [hx])
  dsimp only [χ]
  rw [min_eq_left (hq1.trans (le_max_right _ _))]

/-- A compactly supported bounded Lipschitz limit test has a compact Lipschitz
recovery function through an actual distance approximation. The support buffer
cost is explicit, and the scalar error remains at most the distortion times L. -/
theorem exists_compact_lipschitz_test_of_distance_error
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (z : Y) {r a b R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hra : r + δ ≤ a) (hab : a < b) (hbR : b < R)
    (hcompact : IsCompact (Metric.closedBall o b))
    (F : Metric.closedBall o R → Y)
    (hbase : F ⟨o, Metric.mem_closedBall_self hR.le⟩ = z)
    (hF : ∀ x y : Metric.closedBall o R,
      |dist (F x) (F y) - dist (x : X) y| ≤ δ)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    ∃ u : X → ℝ, LipschitzWith (C * Real.toNNReal (1 / (b - a)) + L) u ∧
      HasCompactSupport u ∧ tsupport u ⊆ Metric.ball o R ∧
      (∀ x, |u x| ≤ C) ∧
      ∀ x : Metric.closedBall o R, |u x - φ (F x)| ≤ (L : ℝ) * δ := by
  have hS : (Metric.closedBall o R).Nonempty := ⟨o, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨v, hv, hvbound, herr⟩ := exists_bounded_lipschitz_test_of_distance_error hS F hδ
    (fun x y => by have hb := (abs_le.mp (hF x y)).2; linarith only [hb]) hφ hC
  obtain ⟨χ, hχ, hχc, hχsupp, hχ01, hχone⟩ := exists_lipschitz_radial_cutoff o hab hcompact
  have hprod : LipschitzWith (C * Real.toNNReal (1 / (b - a)) + L)
      (fun x => χ x * v x) := by
    have hp := lipschitzWith_mul_of_support_bound (A := 1) (B := C) hχ hv
      (fun x => by simpa only [Real.norm_of_nonneg (hχ01 x).1, NNReal.coe_one] using (hχ01 x).2)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hvbound x)
    simpa only [one_mul] using hp
  have habs (x : X) : |χ x * v x| ≤ |v x| := by
    rw [abs_mul, abs_of_nonneg (hχ01 x).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ01 x).2 (abs_nonneg (v x))
  refine ⟨fun x => χ x * v x, hprod, hχc.mul_right, ?_,
    fun x => (habs x).trans (hvbound x), ?_⟩
  · exact tsupport_mul_subset_left.trans (hχsupp.trans (Metric.closedBall_subset_ball hbR))
  · intro x
    change |χ x * v x - φ (F x)| ≤ _
    by_cases hx : (x : X) ∈ Metric.closedBall o a
    · rw [hχone x hx, one_mul]
      exact herr x
    · have hxgt : a < dist (x : X) o := not_le.mp hx
      have hd := (abs_le.mp (hF x ⟨o, Metric.mem_closedBall_self hR.le⟩)).1
      rw [hbase] at hd
      have houtside : F x ∉ Metric.closedBall z r := by
        change ¬ dist (F x) z ≤ r
        dsimp only [Subtype.coe_mk] at hd
        linarith only [hd, hxgt, hra]
      have hz : φ (F x) = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxφ => houtside (hsupp hxφ))
      rw [hz, sub_zero]
      have he := herr x
      rw [hz, sub_zero] at he
      exact (habs x).trans he

end RicciFlow.Analysis.Estimates
