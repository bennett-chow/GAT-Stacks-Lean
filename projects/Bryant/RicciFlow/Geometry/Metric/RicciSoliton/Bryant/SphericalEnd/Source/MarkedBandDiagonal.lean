/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedHeatCenterFamily

/-! # A common subsequence for the full expanding marked cylindrical limit -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantLaw
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- Arbitrarily wide smooth bands with a uniform bound on the marked preimages
supply a strictly increasing sequence of original physical indices and genuine
centered charts of every requested order and radius. -/
theorem exists_markedBandStages_of_bands (g : SmoothRiemannianMetric I₄ M) (x : ℕ → M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (t : Iio (0 : ℝ)) (q : RoundLink)
    {b W₀ : ℝ} (hW₀ : b ≤ W₀)
    (hbands : ∀ a > W₀, let W := roundBandOpen (-a) a
      ∃ (N : ℕ) (Φ : ℕ → W → M) (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)),
        (∀ n, Injective (Φ n)) ∧ MetricCInfConvergenceOnCompacts
          (fun n => localPullMetric (scaleMetric (c (n + N) ^ 2) (sq_pos_of_pos (hc (n + N))) g)
            (Φ n) (hf n)) (roundBandMetric t (-a) a) (roundBandMetric t (-a) a) ∧
        ∀ᶠ n in atTop, ∃ y : W, y.val ∈ roundBandOpen (-b) b ∧ Φ n y = x (n + N)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n,
      Nonempty (MarkedBandStage g (x (σ n)) (c (σ n)) (hc (σ n)) t q n) := by
  classical
  have h (n l : ℕ) : ∃ i > l,
      Nonempty (MarkedBandStage g (x i) (c i) (hc i) t q n) := by
    let R := b + ((n : ℝ) + 1)
    let a := W₀ + ((n : ℝ) + 2)
    have ha : W₀ < a := by dsimp [a]; linarith
    have hRa : R < a := by dsimp [R,a]; linarith
    let W := roundBandOpen (-a) a
    obtain ⟨N,Φ,hf,hi,hconv,hmark⟩ := hbands a ha
    let K := roundPolarMap '' ((univ : Set RoundLink) ×ˢ Icc (-R) R)
    have hKU : K ⊆ W := image_mono (Set.prod_mono Subset.rfl
      (fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩))
    have hK : IsCompact ((Subtype.val : W → Euc 4) ⁻¹' K) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage'
        ((isCompact_univ.prod isCompact_Icc).image roundPolarMap_smooth.continuous)
        (by simpa only [Subtype.range_coe] using hKU)
    obtain ⟨N',hN'⟩ := hconv _ hK n (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨i,⟨y,hy,hxy⟩,hbound⟩ := (hmark.and (eventually_gt_atTop (max l N'))).exists
    refine ⟨i + N,by omega,nonempty_markedBandStage_of_polar g _ _ (hc _) t q n hRa (Φ i)
      (hf i) (hi i) y hy hxy ?_⟩
    intro j hj z hz
    exact ((derivNorm_le_sup hK hj _ _ _ (show z ∈ _ from hz)).trans_lt
      (hN' i (by omega))).le
  choose f hlt hstage using h
  let σ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun n i => f (n + 1) i)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ (fun n => hlt (n + 1) (σ n))
  refine ⟨σ,hσ,?_⟩
  rintro (_|n)
  · exact hstage 0 0
  · exact hstage (n + 1) (σ n)

/-- The finite-order bounds of the diagonal yield compact smooth convergence at
every fixed positive width in every angular chart, all with the same scales and centers. -/
theorem marked_round_convergence_with_angle_of_stages (g : SmoothRiemannianMetric I₄ M) (x : ℕ → M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hzero : Tendsto c atTop (𝓝 0)) (t : Iio (0 : ℝ))
    (q : RoundLink) (D : ∀ n, MarkedBandStage g (x n) (c n) (hc n) t q n) :
    ∃ C : MarkedRoundCylinderConvergence g, C.angle = q ∧ C.linkScale = -4 * (t : ℝ) ∧
      (∀ n, C.chart n (C.angle,0) = x n) ∧ (∀ n, C.scale n = c n) ∧
      ∀ W : ℝ, 0 < W → C.GramOn W := by
  let Φ n := (D n).chart
  have hpos : 0 < -4 * (t : ℝ) := by linarith [show (t : ℝ) < 0 from t.2]
  have hslab (W : ℝ) : ∀ᶠ n in atTop, univ ×ˢ Icc (-W) W ⊆ (Φ n).source := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop W] with n hn
    rw [(D n).source]
    exact fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hgram (W : ℝ) (hW : 0 < W) (a : Euc 3 → RoundLink)
      (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (i j) :
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-W) W)
        (fun n => markedProductGram g (Φ n) (c n) a i j)
        (chartGramOnE
          (roundPatchMetric (-4 * (t : ℝ)) hpos a ha) 0 i j) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_gt_atTop W)
    have hs (n : ℕ) : (cylinderWindow W : Set RoundCylinder) ⊆ (Φ (n + N)).source := by
      rw [(D (n + N)).source]
      have hh := hN (n + N) (Nat.le_add_left ..)
      exact fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    have hm : let L := (cylinderSliceMetric t).restrictOpen (cylinderWindow W)
        MetricCInfConvergenceOnCompacts
          (fun n => markedWindowMetric g (c (n + N)) (hc _) (Φ (n + N)) W (hs n)) L L := by
      intro L K hK p ε hε
      obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε)
      refine ⟨max p n₀,fun n hn => ?_⟩
      apply (metricDerivNormSupOn_le_of_forall _ _ _ _ _ (1 / (((n + N : ℕ) : ℝ) + 1))
        (by positivity) ?_).trans_lt
      · exact hn₀ (n + N) (by omega)
      · intro j hj z _
        exact (D (n + N)).jets W (by linarith [hN (n + N) (Nat.le_add_left ..)]) (hs n)
          j (by omega) z
    exact markedProductGram_of_metric_window g Φ c hc hpos hW N hs hm a ha i j
  let C : MarkedRoundCylinderConvergence g :=
    { chart := Φ, contains_slabs := fun W _ => hslab W, scale := c, scale_pos := hc,
      scale_zero := hzero, angle := q, linkScale := -4 * (t : ℝ), linkScale_pos := hpos,
      gram := hgram 3 (by norm_num) }
  exact ⟨C,rfl,rfl,fun n => (D n).center,fun _ => rfl,fun W hW => hgram W hW⟩

/-- The finite-order bounds of the diagonal yield compact smooth convergence at
every fixed positive width in every angular chart, all with the same scales and centers. -/
theorem marked_round_convergence_of_stages (g : SmoothRiemannianMetric I₄ M) (x : ℕ → M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hzero : Tendsto c atTop (𝓝 0)) (t : Iio (0 : ℝ))
    (q : RoundLink) (D : ∀ n, MarkedBandStage g (x n) (c n) (hc n) t q n) :
    ∃ C : MarkedRoundCylinderConvergence g, C.linkScale = -4 * (t : ℝ) ∧
      (∀ n, C.chart n (C.angle,0) = x n) ∧ (∀ n, C.scale n = c n) ∧
      ∀ W : ℝ, 0 < W → C.GramOn W := by
  obtain ⟨C,_,h⟩ := marked_round_convergence_with_angle_of_stages g x c hc hzero t q D
  exact ⟨C,h⟩

end BryantBlueprint.SphericalEnd
