/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RadialIntegralCurveDenseSplit

/-! # Box 2.18, (Db-1): a singular space is proper

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Definition 2.15 (l.690–702). The children
(Db-1a) `SingularSpaceLocallyCompactStatement` and (Db-1b)
`CompleteLengthLocallyCompactProperStatement` of `Box218RadialIntegralCurveDenseSplit.lean` are
proved here, and (Db-1) `SingularSpaceProperStatement` follows by
`singularSpaceProper_of_children`.

* (Db-1a) `singularSpaceLocallyCompact`. If no closed ball about `z` were compact, then (`X`
  complete) for `ε_k = 1 / (k + 1)` the ball `B̄(z, ε_k)` is not totally bounded, so it contains
  an infinite `δ_k`-separated sequence. The balls of radius `δ_k / 2` about its points are
  disjoint and lie in `B(z, 3)`, whose regular part has finite volume by the upper bound of
  clause 4 on `{z}`; so one of them, `B(y_k, ρ_k)`, has regular volume `< ρ_kⁿ / (k + 1)`. Since
  `y_k → z`, the set `{z} ∪ {y_k}` is compact, and the lower bound of clause 4 on it fails.
* (Db-1b) `completeLengthLocallyCompactProper` (Hopf–Rinow–Cohn-Vossen, Burago–Burago–Ivanov
  Prop. 2.5.22). Let `r*` be the supremum of the radii `r` with `B̄(p, r)` compact. In a length
  space every point of `B̄(p, r)` is within `η + ε` of `B̄(p, r - η)`
  (`lengthSpace_exists_dist_eq_dist_lt`), so `B̄(p, r*)` is totally bounded, hence compact; and a
  compact `B̄(p, r)` lies with a thickening in a compact set (local compactness), which contains
  `B̄(p, r + δ)`. So `r* = ∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Hopf–Rinow–Cohn-Vossen -/

section HopfRinow

variable {X : Type*} [MetricSpace X]

/-- In a length space, for `0 ≤ s ≤ d(x, y)` and `ε > 0` there is a point `z` with
`d(x, z) = s` and `d(z, y) < d(x, y) - s + ε`: a point at distance `s` on a nearly shortest path
(intermediate value theorem and the three-point partition of its length). -/
theorem lengthSpace_exists_dist_eq_dist_lt (h : IsLengthSpace X) {x y : X} {s ε : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ dist x y) (hε : 0 < ε) :
    ∃ z, dist x z = s ∧ dist z y < dist x y - s + ε := by
  have hlt : edist x y < ENNReal.ofReal (dist x y + ε) := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, hγ⟩ := h.exists_eLength_lt hlt
  have hcont : ContinuousOn (fun t => dist x (γ.extend t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.dist γ.continuous_extend).continuousOn
  have h01 : s ∈ Icc (dist x (γ.extend 0)) (dist x (γ.extend 1)) := by
    rw [Path.extend_zero, Path.extend_one, dist_self]
    exact ⟨hs0, hs⟩
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one hcont h01
  have hts' : dist x (γ.extend t) = s := hts
  refine ⟨γ.extend t, hts', ?_⟩
  have hsum := (γ.edist_add_edist_le_eLength ht).trans_lt hγ
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hsum
  linarith

/-- **Open step.** In a locally compact length space, if `B̄(p, r)` is compact (`r ≥ 0`), so is
`B̄(p, r + δ)` for some `δ > 0`. -/
theorem lengthSpace_exists_isCompact_closedBall_add [LocallyCompactSpace X]
    (h : IsLengthSpace X) {p : X} {r : ℝ} (hr : 0 ≤ r) (hK : IsCompact (closedBall p r)) :
    ∃ δ > 0, IsCompact (closedBall p (r + δ)) := by
  obtain ⟨K', hK', hsub⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ / 2, by positivity, hK'.of_isClosed_subset isClosed_closedBall ?_⟩
  intro y hy
  refine interior_subset (hthick ?_)
  rw [mem_closedBall, dist_comm] at hy
  rcases le_or_gt (dist p y) r with hyr | hyr
  · exact self_subset_thickening hδ _ (mem_closedBall.2 (by rw [dist_comm]; exact hyr))
  · obtain ⟨z, hz, hzy⟩ := lengthSpace_exists_dist_eq_dist_lt h hr hyr.le (half_pos hδ)
    rw [mem_thickening_iff]
    refine ⟨z, mem_closedBall.2 (by rw [dist_comm]; exact hz.le), ?_⟩
    rw [dist_comm]
    linarith

/-- **Closed step.** In a complete length space, if `B̄(p, s)` is compact for every `s < r`
(`r > 0`), then `B̄(p, r)` is compact: it lies in the `2ε / 3`-neighbourhood of `B̄(p, r - η)`,
so it is totally bounded. -/
theorem lengthSpace_isCompact_closedBall_of_forall_lt [CompleteSpace X] (h : IsLengthSpace X)
    {p : X} {r : ℝ} (hr : 0 < r) (hK : ∀ s < r, IsCompact (closedBall p s)) :
    IsCompact (closedBall p r) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedBall
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨η, hη0, hηε, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 3 ∧ η ≤ r :=
    ⟨min (ε / 3) r, lt_min (by positivity) hr, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1
    (hK (r - η) (by linarith)).totallyBounded (ε / 3) (by positivity)
  refine ⟨t, htf, fun y hy => ?_⟩
  rw [mem_closedBall, dist_comm] at hy
  obtain ⟨z, hzK, hzy⟩ : ∃ z ∈ closedBall p (r - η), dist y z < 2 * ε / 3 := by
    rcases le_or_gt (dist p y) (r - η) with hyr | hyr
    · exact ⟨y, mem_closedBall.2 (by rw [dist_comm]; exact hyr), by
        rw [dist_self]; positivity⟩
    · obtain ⟨z, hz, hzy⟩ := lengthSpace_exists_dist_eq_dist_lt h (s := r - η)
        (by linarith) hyr.le (show 0 < ε / 3 by positivity)
      refine ⟨z, mem_closedBall.2 (by rw [dist_comm]; exact hz.le), ?_⟩
      rw [dist_comm]
      linarith
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
  refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
  rw [mem_ball] at hzw ⊢
  linarith [dist_triangle y z w]

end HopfRinow

/-- **Child (Db-1b), proved: Hopf–Rinow–Cohn-Vossen.** A complete, locally compact length space
is proper (Burago–Burago–Ivanov, Prop. 2.5.22). -/
theorem completeLengthLocallyCompactProper : CompleteLengthLocallyCompactProperStatement := by
  intro X _ hc hL hlc
  refine ⟨fun p R => ?_⟩
  by_contra hR
  have hmono : ∀ {a b : ℝ}, a ≤ b → IsCompact (closedBall p b) → IsCompact (closedBall p a) :=
    fun hab hb => hb.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hab)
  have hbdd : BddAbove {r : ℝ | IsCompact (closedBall p r)} := ⟨R, fun r hr => by
    by_contra hlt
    exact hR (hmono (le_of_lt (not_le.1 hlt)) hr)⟩
  have h0 : (0 : ℝ) ∈ {r : ℝ | IsCompact (closedBall p r)} := by
    change IsCompact (closedBall p 0)
    rw [closedBall_zero]
    exact isCompact_singleton
  have hr0 : 0 ≤ sSup {r : ℝ | IsCompact (closedBall p r)} := le_csSup hbdd h0
  have hrT : IsCompact (closedBall p (sSup {r : ℝ | IsCompact (closedBall p r)})) := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h]
      exact h0
    · refine lengthSpace_isCompact_closedBall_of_forall_lt hL h fun s hs => ?_
      obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hs
      exact hmono hst.le ht
  obtain ⟨δ, hδ, hδT⟩ := lengthSpace_exists_isCompact_closedBall_add hL hr0 hrT
  have := le_csSup hbdd hδT
  linarith

/-! ## Local compactness from clause 4 -/

/-- **Child (Db-1a), proved: a singular space is locally compact.** Packing against the
two-sided volume bounds of Definition 2.15, clause 4 (see the module docstring). -/
theorem singularSpaceLocallyCompact : SingularSpaceLocallyCompactStatement := by
  intro n X _ reg
  have hcomp : CompleteSpace X := reg.singular.complete
  suffices H : ∀ z : X, ∃ ε > 0, IsCompact (closedBall z ε) by
    have : WeaklyLocallyCompactSpace X := ⟨fun z => by
      obtain ⟨ε, hε, hK⟩ := H z
      exact ⟨closedBall z ε, hK, closedBall_mem_nhds z hε⟩⟩
    infer_instance
  intro z
  by_contra hz'
  have hz : ∀ ε > 0, ¬ IsCompact (closedBall z ε) := fun ε hε hK => hz' ⟨ε, hε, hK⟩
  let _ : MeasurableSpace reg.R := borel reg.R
  have _ : BorelSpace reg.R := ⟨rfl⟩
  have hιc : Continuous reg.ι := reg.singular.isOpenEmbedding.continuous
  -- finite regular volume of `B(z, 3)` (upper bound of clause 4 on `{z}`)
  obtain ⟨κ₀, κ₂, -, -, hup⟩ := reg.singular.volume_bounds {z} isCompact_singleton 4
  have hfin : riemannianVolumeMeasure (𝓡 n) reg.R reg.g (reg.ι ⁻¹' ball z 3) ≠ ∞ :=
    ((hup z (mem_singleton z) 3 (by norm_num) (by norm_num)).2.trans
      ENNReal.ofReal_lt_top).ne
  -- at every scale a nearby ball of small regular volume
  have hsmall : ∀ k : ℕ, ∃ y ∈ closedBall z (1 / ((k : ℝ) + 1)), ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      riemannianVolumeMeasure (𝓡 n) reg.R reg.g (reg.ι ⁻¹' ball y ρ) <
        ENNReal.ofReal (ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hεdef]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hε : 0 < ε := by rw [hεdef]; positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      linarith
    obtain ⟨δ, hδ, hnet⟩ : ∃ δ > 0, ∀ t : Set X, t.Finite →
        ¬ closedBall z ε ⊆ ⋃ y ∈ t, ball y δ := by
      by_contra hcon
      apply hz ε hε
      refine TotallyBounded.isCompact_of_isClosed
        (Metric.totallyBounded_iff.2 fun δ hδ => ?_) isClosed_closedBall
      by_contra hδ'
      exact hcon ⟨δ, hδ, fun t ht hsub => hδ' ⟨t, ht, hsub⟩⟩
    obtain ⟨f, hfK, hfsep⟩ := exists_seq_of_forall_finset_exists
      (fun x => x ∈ closedBall z ε) (fun x y => δ ≤ dist x y) (fun s _ => by
        by_contra hcon
        refine hnet (↑s) s.finite_toSet fun y hy => ?_
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ s, dist x y < δ := by
          by_contra hne
          exact hcon ⟨y, hy, fun x hx => le_of_not_gt fun hlt => hne ⟨x, hx, hlt⟩⟩
        exact mem_iUnion₂.2 ⟨x, hx, by rw [mem_ball, dist_comm]; exact hxy⟩)
    have hfK' : ∀ i, dist (f i) z ≤ ε := fun i => mem_closedBall.1 (hfK i)
    have hsep : ∀ i j : ℕ, i ≠ j → δ ≤ dist (f i) (f j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hfsep i j hlt
      · rw [dist_comm]
        exact hfsep j i hlt
    have hδ2 : δ ≤ 2 * ε := by
      have h01 : δ ≤ dist (f 0) (f 1) := hfsep 0 1 one_pos
      have h0 := hfK' 0
      have h1 := hfK' 1
      linarith [dist_triangle_right (f 0) (f 1) z]
    have hdisj : Pairwise (Function.onFun Disjoint fun i => reg.ι ⁻¹' ball (f i) (δ / 2)) := by
      intro i j hij
      change Disjoint (reg.ι ⁻¹' ball (f i) (δ / 2)) (reg.ι ⁻¹' ball (f j) (δ / 2))
      exact (ball_disjoint_ball (by linarith [hsep i j hij])).preimage reg.ι
    have hU : riemannianVolumeMeasure (𝓡 n) reg.R reg.g
        (⋃ i, reg.ι ⁻¹' ball (f i) (δ / 2)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfin (measure_mono ?_)
      refine iUnion_subset fun i => preimage_mono fun x hx => ?_
      rw [mem_ball] at hx ⊢
      have hi := hfK' i
      linarith [dist_triangle x (f i) z]
    have hmeas : ∀ i, MeasurableSet (reg.ι ⁻¹' ball (f i) (δ / 2)) := fun i =>
      (isOpen_ball.preimage hιc).measurableSet
    have hfinite := Measure.finite_const_le_meas_of_disjoint_iUnion
      (riemannianVolumeMeasure (𝓡 n) reg.R reg.g)
      (ENNReal.ofReal_pos.2 (show 0 < (δ / 2) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) /
        ((k : ℝ) + 1) by positivity)) hmeas hdisj hU
    obtain ⟨i, hi⟩ := hfinite.exists_notMem
    simp only [mem_ofPred_eq, not_le] at hi
    exact ⟨f i, hfK i, δ / 2, by positivity, by linarith, hi⟩
  choose y hyK ρ hρ0 hρ1 hρμ using hsmall
  have hyt : Tendsto y atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => mem_closedBall.1 (hyK k))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨κ₁, κ₃, hκ₁, -, hlow⟩ := reg.singular.volume_bounds _ hyt.isCompact_insert_range 2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hκ₁
  have h1 := (hlow (y k) (mem_insert_of_mem _ (mem_range_self k)) (ρ k) (hρ0 k)
    (by linarith [hρ1 k])).1
  have hpow : 0 < ρ k ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos (hρ0 k) _
  have h2 := h1.trans (hρμ k)
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hpow (by positivity))] at h2
  have hle : ρ k ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / ((k : ℝ) + 1) ≤
      κ₁ * ρ k ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [div_eq_mul_one_div, mul_comm κ₁]
    exact mul_le_mul_of_nonneg_left hk.le hpow.le
  linarith

/-! ## (Db-1) -/

/-- **(Db-1), proved: a singular space is proper**, from (Db-1a) `singularSpaceLocallyCompact`
and (Db-1b) `completeLengthLocallyCompactProper`. -/
theorem singularSpaceProper : SingularSpaceProperStatement :=
  singularSpaceProper_of_children singularSpaceLocallyCompact completeLengthLocallyCompactProper

end RicciFlow.Bamler.Structure
