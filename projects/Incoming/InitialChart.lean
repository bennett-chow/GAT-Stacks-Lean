/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import InitialChartWeak
import ScalarIdentify
import ScalarSpeed
import OriginalDiscClockConcavitySources

/-! # Compact chart tests from the supplied flow and the weak initial current -/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The volume multiplier is continuous on the regular open. One fixed proper
time suffices after using corrected concavity to recover joint speed continuity. -/
theorem initial_clock_regular {T : ℝ} (hT : 0 < T)
    {h : SmoothRiemannianMetric II M} {g : ℝ → SmoothRiemannianMetric II M}
    {f : ℝ → Sc} {R : M → ℝ} {A χ : DifferentialForm II M 2}
    (hp : nativeDiscAffineClockPath h f g R A χ T) :
    Continuous R ∧ ContinuousOn (fun p : ℝ × M =>
      2 * Real.log (riemannianVolumeDensity h (g p.1) p.2 / R p.2)) (Ioo 0 T ×ˢ univ) := by
  let V := fun t x => 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)
  have hv : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    scalar_speed_continuous (f := fun t x => f t x) (v := V) (d := Module.finrank ℝ E) hp.1
      (fun x => (native_disc_affine_concavity h f g R A χ T hp x).1) hp.2.2.1
  obtain ⟨b, hb, hb'⟩ := exists_between hT
  have hbv : Continuous (V b) := by
    rw [← continuousOn_univ]
    exact hv.comp (Continuous.prodMk_right b).continuousOn (fun _ hz => ⟨⟨hb, hb'⟩, hz⟩)
  exact ⟨scalar_multiplier_continuous (riemannianVolumeDensity_contMDiff h (g b)).continuous
    (riemannianVolumeDensity_pos h (g b)) hp.2.1 hbv (fun _ => rfl), hv⟩

set_option maxHeartbeats 800000 in
-- Reducing the chart pullbacks and the real model of the complex tangent
-- space in the application of scalar_chart_of_current exceeds 200000 heartbeats.
/-- The only input at time zero is the ordinary weak pairing with constant
directions on compactly supported smooth chart tests. -/
theorem initial_chart_tests (hn : 0 < Module.finrank ℂ E) {T : ℝ} (hT : 0 < T)
    {h : SmoothRiemannianMetric II M} {g : ℝ → SmoothRiemannianMetric II M}
    {f : ℝ → Sc} {R : M → ℝ} {A χ : DifferentialForm II M 2}
    (hp : nativeDiscAffineClockPath h f g R A χ T)
    {φ : ℝ → M → ℝ} (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t x)
    {u : M → ℝ} (hu : UpperSemicontinuous u) {B : ℝ} (hb : ∀ x, |u x| ≤ B)
    (hw : InitialWeakCurrent (E := E) g A u) (x : M) {K L : Set E} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ interior L) (hsub : L ⊆ (chartAt E x).target) :
    scalarChartTests modelHaar (Module.finrank ℂ E) K T
      (fun t y => φ t ((chartAt E x).symm y)) (u ∘ (chartAt E x).symm)
      (fun v => Complex.I • v) := by
  let c := chartAt E x
  have hk : K ⊆ c.target := hKL.trans (interior_subset.trans hsub)
  have hl : ContinuousOn (fun p : ℝ × E => (p.1, c.symm p.2)) (Ioo 0 T ×ˢ K) :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn_symm.comp continuous_snd.continuousOn (fun _ hq => hk hq.2))
  have hm : MapsTo (fun p : ℝ × E => (p.1, c.symm p.2))
      (Ioo 0 T ×ˢ K) (Ioo 0 T ×ˢ univ) := fun _ hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨hR, hv⟩ := initial_clock_regular hT hp
  obtain ⟨hρ, hρp⟩ := initial_density_regular h x hR hp.2.1
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  let W := fun t v y => 2 * (initialChartMetric (g t) x v y - scalarChartDiagonal A x v y)
  let D := fun v y => 2 * scalarChartDiagonal χ x v y
  let V := fun t y => 2 * Real.log (riemannianVolumeDensity h (g t) (c.symm y) / R (c.symm y))
  refine scalar_chart_of_current (scalarRealJ E) hK hL hKL hT
    (vel := V) (tr := fun t => initialChartMass (g t) x) (ρ := initialChartDensity h R x)
    (a := initialChartBackground A x) (w := W) (s := D)
    (scalar_usc_on_chart x hK hk hu hb) ?_ (hv.comp hl hm) ?_ (hρ.mono hk)
    (fun y hy => hρp y (hk hy)) ?_ ((initial_background_continuous A x).mono hsub) ?_
    (fun t _ => (initial_mass_continuous (g t) x).mono hsub) ?_ ?_ ?_ ?_
    (initial_current_compact hw x hL hsub)
  · exact (hp.1.comp hl hm).congr (fun p hq => (he p.1 hq.1 (c.symm p.2)).symm)
  · intro t ht y _
    refine (hp.2.2.1 t ht (c.symm y)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (he r hr (c.symm y)).symm
  · exact fun t _ y hy => (initial_mass_speed h (g t) A x (hsub hy) hn hp.2.1).1
  · exact fun v => continuousOn_const.mul ((scalar_chart_diagonal_continuous χ x v).mono hk)
  · intro t _ v
    exact continuousOn_const.mul (((initial_metric_continuous (g t) x v).mono hsub).sub
      ((scalar_chart_diagonal_continuous A x v).mono hsub))
  · exact fun t _ y hy => (initial_mass_speed h (g t) A x (hsub hy) hn hp.2.1).2
  · intro t ht
    have hf : ContDiffOn ℝ ∞ (⇑(f t) ∘ c.symm) c.target :=
      ((f t).contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc))).contDiffOn
    exact (hf.mono (interior_subset.trans hk)).congr (fun y _ => (he t ht (c.symm y)).symm)
  intro t ht v y hy
  obtain ⟨hg, heq⟩ := hp.2.2.2.1 t ht
  exact initial_plane_entry hg heq x v (hk (interior_subset hy))
    (F := fun z => φ t (c.symm z)) (Eventually.of_forall fun z => (he t ht (c.symm z)).symm)

/-- Take an outer closed ball in the preferred chart and a strictly smaller
concentric one for the estimates. No chart data are required from the caller. -/
theorem initial_charts_of_current (hn : 0 < Module.finrank ℂ E) {T : ℝ} (hT : 0 < T)
    {h : SmoothRiemannianMetric II M} {g : ℝ → SmoothRiemannianMetric II M}
    {f : ℝ → Sc} {R : M → ℝ} {A χ : DifferentialForm II M 2}
    (hp : nativeDiscAffineClockPath h f g R A χ T)
    {φ : ℝ → M → ℝ} (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t x)
    {u : M → ℝ} (hu : UpperSemicontinuous u) {B : ℝ} (hb : ∀ x, |u x| ≤ B)
    (hw : InitialWeakCurrent (E := E) g A u) : scalarInitialCharts E φ u T := by
  unfold scalarInitialCharts
  intro x
  let c := chartAt E x
  obtain ⟨r, hr, ht⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source (mem_chart_source E x)))
  have hi : closedBall (c x) (r / 2) ⊆ interior (closedBall (c x) r) :=
    (closedBall_subset_ball (by linarith only [hr] : r / 2 < r)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have ht' : c.target ⊆ (extChartAt II x).target := by
    rw [extChartAt_target]
    exact fun y hy => ⟨hy, y, rfl⟩
  refine ⟨closedBall (c x) (r / 2), r / 4, isCompact_closedBall _ _,
    (hi.trans interior_subset).trans (ht.trans ht'), by positivity, ?_, ?_⟩
  · exact (ball_subset_ball (by linarith only [hr] : 2 * (r / 4) ≤ r / 2)).trans
      ball_subset_closedBall
  exact initial_chart_tests hn hT hp he hu hb hw x (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) hi ht

end MMPCheck
end
