/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGridForSpatialRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension

/-! # Spatial covers at every scale of the persistent spacetime singular set -/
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
/-- Bamler III, equation `eq_dim_SS_star`. A set of model points singular in spacetime
throughout the slab has spatial covering exponent at most every positive number.
Both the set and the requested spatial radius are specified before choosing the cover. -/
theorem spatial_covers_of_persistent_spacetime_singularity
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) {X : Type u} [MetricSpace X]
    (B : Set X) (o : X)
    (e : ∀ t : Iio (0 : ℝ), X → (closedLimitStrictPast Q full).Slice t)
    (s : Iio (0 : ℝ)) (A : ℝ≥0)
    (bad : ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ B,
      ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨t,e t x⟩ 4)
    (window : ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ B,
      (⟨t,e t x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s A)
    {D r₀ : ℝ} (hD : 0 < D) (hr₀ : 0 < r₀)
    (diam : ∀ r : ℝ≥0, 0 < r → (r : ℝ) < r₀ → ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) →
      ∀ c : Q.flow.SpaceTime, ∀ x ∈ B, ∀ y ∈ B,
        closedPastOriginalPoint Q full ⟨t,e t x⟩ ∈ Q.flow.starBall c r →
        closedPastOriginalPoint Q full ⟨t,e t y⟩ ∈ Q.flow.starBall c r → dist x y ≤ D * r)
    (d : ℝ≥0) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, 0 < R → R < R₀ → ∃ Z : Finset X,
      (B ⊆ ⋃ z ∈ Z, closedBall z R) ∧ (Z.card : ℝ) ≤ K * R ^ (-(d : ℝ)) := by
  classical
  obtain ⟨K,hK,covers⟩ := P.singular_pole_covers_of_row_radius hdim full pole hH p
    (P.regularOfPositiveRowRadius_of_original_comparison full (hdim.symm ▸ hH) pole)
    (P.rowLowRadiusPowerCovers_of_closed_regularity hdim h17 hthree) s A (d+2) (by simpa using hd)
  refine ⟨4 * K * (1 / (2*D)) ^ (-(d : ℝ)), by positivity, min (D/2) (D * r₀),
    lt_min (by positivity) (mul_pos hD hr₀), ?_⟩
  intro R hR small
  obtain ⟨m,hm,fit,lo⟩ := exists_tangent_cover_grid_for_spatial_radius (D := D) hR
    (by linarith only [small.trans_le (min_le_left _ _)])
  let a := tangentCoverGridRadius m
  have positive : 0 < a := by dsimp [a,tangentCoverGridRadius]; positivity
  have tiny : (a : ℝ) < r₀ :=
    lt_of_mul_lt_mul_left (fit.trans_lt (small.trans_le (min_le_right _ _))) hD.le
  have under : (a : ℝ) < 1 := by
    have pos : 0 < (m : ℝ) := by exact_mod_cast hm
    have natOne : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    change 1 / (2 * (m : ℝ)) < 1
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨C,cover,card⟩ := covers a positive (by exact_mod_cast under)
  let τ := tangentCoverGridTime m
  let T (i : Fin (m ^ 2)) : Q.times := ⟨τ i, full.ge (mem_Iic.mpr (τ i).2.le)⟩
  let point (i : Fin (m ^ 2)) (x : X) := e (τ i) x
  let hit (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) (x : X) : Prop :=
    x ∈ B ∧ (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a
  let proj (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) : X :=
    if h : ∃ x, hit i c x then h.choose else o
  have used (i : Fin (m ^ 2)) (x : X) (hx : x ∈ B) :
      ∃ c ∈ C, (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a := by
    let w : (closedLimitStrictPast Q full).SpaceTime := ⟨τ i, e (τ i) x⟩
    have singular := bad (τ i) (tangentCoverGridTime_mem m i) x hx
    obtain ⟨c, hc, hhit⟩ := mem_iUnion₂.mp (cover
      ⟨w, ⟨singular, window _ (tangentCoverGridTime_mem m i) x hx⟩, rfl⟩)
    exact ⟨c, hc, by simpa only [closedPastOriginalPoint, w, T, point] using hhit⟩
  have bound (i : Fin (m ^ 2)) (c : Q.flow.SpaceTime) (_ : c ∈ C) (x : X)
      (hx : x ∈ B) (inBall : (⟨T i, point i x⟩ : Q.flow.SpaceTime) ∈ Q.flow.starBall c a) :
      dist x (proj i c) ≤ D * a := by
    have existsHit : ∃ y, hit i c y := ⟨x, hx, inBall⟩
    simp only [proj, dite_eq_left existsHit]
    exact diam a positive tiny _ (tangentCoverGridTime_mem m i) c x hx _
      existsHit.choose_spec.1 inBall existsHit.choose_spec.2
  obtain ⟨Z, hz, hcount⟩ := spatial_cover_of_separated_star_ball_times Q.flow B
    (pow_pos hm 2) T a (fun _ _ hij => tangentCoverGridTime_separated hm hij) point C used proj
    (D * a) bound
  refine ⟨Z,hz.trans (iUnion₂_mono fun _ _ => closedBall_subset_closedBall fit),hcount.trans ?_⟩
  calc
    _ ≤ K * (a : ℝ) ^ (-((d : ℝ) + 2)) / (m ^ 2 : ℕ) := by
      simpa only [NNReal.coe_add, NNReal.coe_ofNat] using
        div_le_div_of_nonneg_right card (Nat.cast_nonneg (m ^ 2))
    _ = 4 * K * (a : ℝ) ^ (-(d : ℝ)) := tangentCoverGrid_count hm K d
    _ ≤ 4 * K * (R / (2 * D)) ^ (-(d : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) lo
        (neg_nonpos.mpr d.coe_nonneg)) (by positivity)
    _ = _ := by
      rw [div_eq_mul_one_div R,Real.mul_rpow hR.le (by positivity)]
      ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
