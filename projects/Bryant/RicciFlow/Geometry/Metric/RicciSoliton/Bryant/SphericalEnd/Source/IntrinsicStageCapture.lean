/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedHeatCenterFamily

/-! # Keeping the physical partial diffeomorphisms during spatial recentering -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantLaw
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- The finite-order bounds of the diagonal yield compact smooth convergence with
the exact chart, angle, physical scale and center retained. -/
theorem marked_round_convergence_with_charts_of_stages (g : SmoothRiemannianMetric I₄ M) (x : ℕ → M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hzero : Tendsto c atTop (𝓝 0)) (t : Iio (0 : ℝ))
    (q : RoundLink) (D : ∀ n, MarkedBandStage g (x n) (c n) (hc n) t q n) :
    ∃ C : MarkedRoundCylinderConvergence g, C.chart = (fun n => (D n).chart) ∧
      C.angle = q ∧ C.linkScale = -4 * (t : ℝ) ∧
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
  exact ⟨C,rfl,rfl,rfl,fun n => (D n).center,fun _ => rfl,fun W hW => hgram W hW⟩

/-- Observed points in a fixed physical center ball have preimages in one
compact slab. Their rescaled scalar curvatures converge to the model value. -/
theorem MarkedRoundCylinderConvergence.capture_and_scalar [T3Space M]
    {g : SmoothRiemannianMetric I₄ M} (D : MarkedRoundCylinderConvergence g)
    (hgram : ∀ W : ℝ, 0 < W → D.GramOn W) (p : ℕ → M) (L : ℝ)
    (hp : ∀ᶠ n in atTop, p n ∈ riemannianBallOf g (D.chart n (D.angle,0)) (L / D.scale n)) :
    ∃ b : ℝ, 0 < b ∧ (∀ᶠ n in atTop, p n ∈ D.chart n '' (univ ×ˢ Icc (-b) b)) ∧
      Tendsto (fun n => (D.scale n ^ 2)⁻¹ * metricScalarAt g (p n)) atTop
        (𝓝 (6 / D.linkScale)) := by
  obtain ⟨d,hd,hD⟩ := exists_finite_round_link_distance_bound
    (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric)
  let r := 2 * (d + 2) + |L| + 1
  let b := 12 * r + 1
  let A := d + b + 1
  let W := A + 1
  have hr : 2 * (d + 2) < r := by dsimp [r]; linarith [abs_nonneg L]
  have hrL : L ≤ 6*r := by dsimp [r]; linarith [le_abs_self L,abs_nonneg L]
  have hb : 12*r < b := lt_add_one _
  have hA : d+b < A := lt_add_one _
  have hW : A < W := lt_add_one _
  have hW' : b < W := by linarith
  have hW₀ : 0 < W := by linarith
  have hballs := D.eventually_cylinder_bands hd hD
    (by norm_num : (0 : ℝ) < 2) hr hb hA hW (hgram W hW₀)
  have hsample : ∀ᶠ n in atTop, p n ∈ D.chart n '' (univ ×ˢ Icc (-b) b) := by
    filter_upwards [hballs,hp] with n hn hp'
    have hin : p n ∈ riemannianBallOf g (D.chart n (D.angle,0)) (6*r / D.scale n) :=
      lt_of_lt_of_le hp' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hrL
        (D.scale_pos n).le))
    obtain ⟨x,hx,hx'⟩ := hn.2.1 hin
    exact ⟨x,⟨hx.1,Ioo_subset_Icc_self hx.2⟩,hx'⟩
  refine ⟨b,by linarith,hsample,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := D.scaled_scalar_uniform_on_slab hW₀ hW' (hgram W hW₀)
  filter_upwards [hsample,(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with n hn hnear
  obtain ⟨z,hz,hzp⟩ := hn
  rw [← hzp,dist_comm]
  exact hnear z hz

end BryantBlueprint.SphericalEnd
