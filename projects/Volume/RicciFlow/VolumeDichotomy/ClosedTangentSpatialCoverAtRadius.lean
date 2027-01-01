/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSpatialCoverGrid
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension
import RicciFlow.VolumeDichotomy.ClosedTangentMetricSingular
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceCoversDilation

/-! # Counted spatial covers of the singularities on a negative tangent slice -/
noncomputable section
open Set Filter Metric DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

include P in
/-- On bounded parts of the reference slice, the local upper comparison for a parabolic
ball gives a spatial exponent of one half. Only comparisons on the fixed slab are used.
All parabolic covers are obtained from the two radius theorems on the given closed rows. -/
theorem spatial_singular_covers_on_negative_slab
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) {X : Type u} [MetricSpace X] (o : X)
    (e : ∀ t : Iio (0 : ℝ), X ≃ᵈ (closedLimitStrictPast Q full).Slice t)
    (loc : ∀ k : ℕ, ∃ s : Iio (0 : ℝ), ∃ A : ℝ≥0, ∀ t : Iio (0 : ℝ),
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ closedBall o k,
        (⟨t, e t x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
          closedPastPoleCoverWindow Q full p s A)
    (diam : ∀ k : ℕ, ∃ D > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r : ℝ≥0, 0 < r → (r : ℝ) < r₀ →
      ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) → ∀ c : Q.flow.SpaceTime,
      ∀ x ∈ closedBall o k, ∀ y ∈ closedBall o k,
        closedPastOriginalPoint Q full ⟨t, e t x⟩ ∈ Q.flow.starBall c r →
        closedPastOriginalPoint Q full ⟨t, e t y⟩ ∈ Q.flow.starBall c r →
        dist x y ≤ D * r) :
    MetricSingularSpatialCovers 4 X := by
  classical
  let S (k : ℕ) := closedBall o (k : ℝ) ∩ {x | ¬ IsMetricRegularPoint 4 x}
  refine ⟨S, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := exists_nat_ge (dist x o)
    exact mem_iUnion.mpr ⟨k, hk, hx⟩
  intro k
  obtain ⟨s, A, window⟩ := loc k
  obtain ⟨D, hD, r₀, hr₀, diamBound⟩ := diam k
  let δ : ℝ≥0 := 5 / 2
  have δval : (δ : ℝ) = 1 / 2 + 2 := by norm_num [δ]
  obtain ⟨K, _, covers⟩ := P.singular_pole_covers_of_row_radius hdim full pole hH p
    (P.regularOfPositiveRowRadius_of_original_comparison full (hdim.symm ▸ hH) pole)
    (P.rowLowRadiusPowerCovers_of_closed_regularity hdim h17 hthree) s A δ (by norm_num [δ])
  let r (j : ℕ) := tangentCoverGridRadius (j + 1)
  have positive (j : ℕ) : 0 < r j := by dsimp [r, tangentCoverGridRadius]; positivity
  have vanish : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0) := by
    have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa [r, tangentCoverGridRadius, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm] using hc
  obtain ⟨j₀, late⟩ := eventually_atTop.mp (vanish.eventually_lt_const (lt_min hr₀ one_pos))
  have one (j : ℕ) : ∃ Z : Finset X, (S k ⊆ ⋃ z ∈ Z, closedBall z (D * r (j + j₀))) ∧
      (Z.card : ℝ) ≤ 4 * K * (r (j + j₀) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    let m := j + j₀ + 1
    let τ := tangentCoverGridTime m
    let a := r (j + j₀)
    have hm : 0 < m := Nat.succ_pos _
    have ha := lt_min_iff.mp (late (j + j₀) (Nat.le_add_left _ _))
    obtain ⟨C, cover, card⟩ := covers a (positive _) (by exact_mod_cast ha.2)
    let T (i : Fin (m ^ 2)) : Q.times := ⟨τ i, full.ge (mem_Iic.mpr (τ i).2.le)⟩
    let point (i : Fin (m ^ 2)) (x : X) := e (τ i) x
    let hit (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) (x : X) : Prop :=
      x ∈ S k ∧ (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a
    let proj (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) : X :=
      if h : ∃ x, hit i c x then h.choose else o
    have used (i : Fin (m ^ 2)) (x : X) (hx : x ∈ S k) :
        ∃ c ∈ C, (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a := by
      let w : (closedLimitStrictPast Q full).SpaceTime := ⟨τ i, e (τ i) x⟩
      have singular : ¬(closedLimitStrictPast Q full).HasLocalDimension w 4 := fun h =>
        hx.2 ((metricRegularPoint_dilation_iff 4 (e (τ i)) x).mp
          (metricRegular_of_hasLocalDimension
            (fun t => isLeftAccumulationTime_of_isOpen isOpen_Iio t.2) h))
      obtain ⟨c, hc, hhit⟩ := mem_iUnion₂.mp (cover
        ⟨w, ⟨singular, window _ (tangentCoverGridTime_mem m i) x hx.1⟩, rfl⟩)
      exact ⟨c, hc, by simpa only [closedPastOriginalPoint, w, T, point] using hhit⟩
    have bound (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) (_ : c ∈ C) (x : X)
        (hx : x ∈ S k) (inBall : (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a) :
        dist x (proj i c) ≤ D * a := by
      have existsHit : ∃ y, hit i c y := ⟨x, hx, inBall⟩
      simp only [proj, dite_eq_left existsHit]
      exact diamBound a (positive _) ha.1 _ (tangentCoverGridTime_mem m i) c x hx.1 _
        existsHit.choose_spec.1.1 inBall existsHit.choose_spec.2
    obtain ⟨Z, hz, hcount⟩ := spatial_cover_of_separated_star_ball_times Q.flow (S k)
      (pow_pos hm 2) T a (fun _ _ hij => tangentCoverGridTime_separated hm hij) point C used proj
      (D * a) bound
    refine ⟨Z, hz, hcount.trans ?_⟩
    calc
      _ ≤ K * (a : ℝ) ^ (-(1 / 2 + 2 : ℝ)) / (m ^ 2 : ℕ) := by
        rw [← δval]
        exact div_le_div_of_nonneg_right card (Nat.cast_nonneg _)
      _ = _ := tangentCoverGrid_count hm K (1 / 2)
  choose Z hz card using one
  refine ⟨4 * K * D ^ (1 / 2 : ℝ), 1 / 2, by norm_num, fun j => D * r (j + j₀),
    fun j => mul_pos hD (by exact_mod_cast positive (j + j₀)), ?_, Z, hz, ?_⟩
  · simpa only [Function.comp_apply, mul_zero] using
      (vanish.comp (tendsto_add_atTop_nat j₀)).const_mul D
  · intro j
    apply (card j).trans_eq
    rw [Real.mul_rpow hD.le (NNReal.coe_nonneg _)]
    have cancel : D ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hD, add_neg_cancel, Real.rpow_zero]
    linear_combination -(4 * K * ((r (j + j₀) : ℝ) ^ (-(1 / 2 : ℝ)))) * cancel

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
