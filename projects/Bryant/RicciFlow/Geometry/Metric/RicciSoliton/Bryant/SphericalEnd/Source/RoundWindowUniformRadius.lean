/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowHeatScale
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundHeatCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowPhysicalCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalEntropyThreshold
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorNashProfiles

/-! # Uniform original curvature radius on a forward strip past an almost-everywhere round window -/
noncomputable section
open Set Filter MeasureTheory Real Bamler DifferentialGeometry Manifold Metric
open DifferentialGeometry.Geometry RicciFlow.Geometry.Metric
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- One and the same positive Nash scale works for all poles of the forward strip,
including poles at unbounded cylindrical heights and points outside known charts. -/
theorem RadiusAtlas.exists_uniform_nash_scale_after_round_window (D : B.RadiusAtlas p)
    {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b),
      ∃ θ : (P).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ b + δ < 0 ∧ ∀ z : (P).flow.SpaceTime,
      (z.time : ℝ) ∈ Icc (b - δ/2) (b + δ) →
      ∀ xs : ∀ i, (B.subsequencePairs D.index (some i)).flow.SpaceTime,
      D.terminalCorrespondence.PointConvergesWithin (fun o => (extend z xs o).time)
        (fun o => (extend z xs o).point) {0} →
      ∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (B.originalSolution (D.index i)).base.metric
        (B.normalizedKernel (D.index i)) (((xs i).time : ℝ)-δ) (xs i).time (xs i).point.val := by
  obtain ⟨β,hβ,H⟩ := B.exists_physical_affine_ball_nash_tolerance hε
  let D₀ := 2 / β
  have hD : 1 ≤ D₀ := (le_div_iff₀ hβ.1).mpr (by linarith [hβ.2])
  let C := D₀ * (bamlerHn 4 : ℝ)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hD) (NNReal.coe_nonneg _)
  obtain ⟨r,hr,_,hnash⟩ := H (6*sqrt C)
  let q : RoundLink := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  obtain ⟨L,d,hd,hU,hframe⟩ := exists_calibrated_round_heat_coordinates ⟨b,hb⟩ q
    (show 0 < β/8 by linarith [hβ.1])
  obtain ⟨δ,hδ,hleft,hright,hβδ,hδd,hsize⟩ := exists_round_forward_heat_step hab hb hβ.1 hd
    (‖(L : Euc 4 →L[ℝ] Euc 4)‖ * (2*r))
  refine ⟨δ,hδ,hright,?_⟩
  intro z hz xs hx
  by_contra hfail
  obtain ⟨ns,hns,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  have hbnd : Icc (b-3*δ) (b-2*δ) ⊆ Ioo a b := fun y hy =>
    ⟨hleft.trans_le hy.1,by linarith [hy.2]⟩
  obtain ⟨κ,hκ,s,hs,A,hcapture⟩ := D.exists_captured_round_window_slice hb
    (show b-3*δ < b-2*δ by linarith) hbnd hround z (by linarith [hz.1]) xs hx q hD
    (show 0 < β/2 by linarith [hβ.1]) hns
  let i := ns ∘ κ
  have hi := hns.comp hκ
  have hsd : |(s : ℝ)-b| < d := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨f,hchart⟩ := A.exists_affine_physical_heat_charts L hd hr hδ hβ
    (show sqrt (5*δ) * ‖(L : Euc 4 →L[ℝ] Euc 4)‖ * (2*r) ≤ d by
      rw [mul_assoc]; exact hsize.le) hU (hframe s hsd)
  have htime : Tendsto (fun n => ((xs (i n)).time : ℝ)-(s : ℝ))
      atTop (𝓝 ((z.time : ℝ)-(s : ℝ))) := (hx.1.comp hi.tendsto_atTop).sub_const s
  have hlim : ((z.time : ℝ)-(s:ℝ)) ∈ Ioo δ (5*δ) :=
    ⟨by linarith [hs.2,hz.1],by linarith [hs.1,hz.2]⟩
  have hst := htime.eventually (isOpen_Ioo.mem_nhds hlim)
  have hwait := (D.strictMono.comp hi).tendsto_atTop.eventually
    (eventually_subset_physicalWindow ((s : ℝ)-1) 0 (fun _ h => h.2))
  obtain ⟨n,hn,hw,ht,hen⟩ :=
    (hcapture.and (hwait.and (hst.and (hi.tendsto_atTop.eventually hchart)))).exists
  let m := i n
  let j := D.index m
  let t := (xs m).time
  let x := (xs m).point.val
  let τ := (t : ℝ)-(s:ℝ)
  obtain ⟨hsj,hstj,hcap⟩ := hn
  obtain ⟨hf,hfi,hrest⟩ := hen
  have hτ : 0 < τ := sub_pos.mpr hstj
  have hτI : τ ∈ Icc δ (5*δ) := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hfit,hg,y,hy,heq⟩ := hrest τ hτI hτ
  let g := (B.originalSolution j).base.metric
  let G := scaleMetric τ⁻¹ (inv_pos.mpr hτ) (g s)
  let ν := conjugateKernelMeasure g (B.normalizedKernel j) t x s
  let E := heatChartAffine (roundPolarMap (q,0)) L (sqrt τ) (sqrt_pos.mpr hτ)
  have hcap' : 1-β ≤ ν.real (riemannianBallOf G (f m (E y)) (6*sqrt C)) := by
    rw [heq]
    have hh := normalized_center_radius_le hC hτ (show (z.time : ℝ)-(s:ℝ) ≤ 4*τ by
      linarith [hs.1,hz.2,ht.1])
    have hK := B.rescaled j s t hstj (ordConnected_Ioc.out hsj t.2)
    let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate le_rfl hstj.le le_rfl x
    have hic : (D₀)⁻¹ = β/2 := by simp [D₀, inv_div]
    have hth : 1-β ≤ 1-D₀⁻¹-β/2 := by rw [hic]; ring_nf; rfl
    apply (hth.trans hcap).trans
    apply measureReal_mono (μ := ν) _ (measure_ne_top ν _)
    intro w hw'
    let o := B.chartPointAt (D.chart (A.index A.markedIndex)) m s A.label
    change riemannianEDistOf G o w < ENNReal.ofReal (6*sqrt C)
    change riemannianEDistOf G o w <
      ENNReal.ofReal (3*sqrt (D₀*((bamlerHn 4 : ℝ)*((z.time : ℝ)-s)))/sqrt τ) at hw'
    apply hw'.trans_le
    apply ENNReal.ofReal_le_ofReal
    simpa only [C, mul_assoc] using hh
  have hsneg : (s : ℝ) < 0 := s.2
  have hsleft : (s : ℝ)-1 ∈ physicalWindow j := hw ⟨le_rfl,by linarith⟩
  have hnear := hnash j ⟨s,hsj⟩ t hstj hsleft
    (hτI.2.trans hβδ.le) x (roundBandOpen (-1) 1) (f m) hf hfi _ L hfit hg y hy hcap'
  have htw : (t : ℝ)-1 ∈ physicalWindow j :=
    hw ⟨by linarith [show (s : ℝ) < t from hstj],by linarith [t.2.2]⟩
  have hmon := (B.original_entropy_profile_on_unit t.2 htw x).1
    (show δ ∈ Ioc 0 1 from ⟨hδ,by linarith [hβ.2]⟩)
    (show τ ∈ Ioc 0 1 from ⟨hτ,hτI.2.trans (hβδ.le.trans hβ.2.le)⟩) hτI.1
  change pointedNashEntropy g (B.normalizedKernel j) ((t:ℝ)-τ) t x ≤ _ at hmon
  rw [show (t:ℝ)-τ = s by dsimp [τ]; ring] at hmon
  exact hbad (κ n) (hnear.trans hmon)

/-- A uniform strictly positive original curvature radius and genuine chart coverage
on a buffered strip across the future boundary of an almost-everywhere round past interval. -/
theorem RadiusAtlas.exists_uniform_radius_after_round_window (D : B.RadiusAtlas p)
    {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b),
      ∃ θ : (P).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ b + δ < 0 ∧ ∀ z : (P).flow.SpaceTime,
      (z.time : ℝ) ∈ Icc (b - δ/2) (b + δ) → ENNReal.ofReal c ≤ D.radius z ∧
        ∃ j, z ∈ range (D.chart j).lim.toSpaceTime := by
  obtain ⟨ε,hε,_,hreg⟩ := D.exists_supported_nash_regularity
  obtain ⟨δ,hδ,hbδ,H⟩ := D.exists_uniform_nash_scale_after_round_window hab hb hround hε
  refine ⟨δ,ε*sqrt δ,hδ,mul_pos hε (sqrt_pos.mpr hδ),hbδ,?_⟩
  intro z hz
  let d (j : ℕ) : (B.subsequencePairs D.index (some j)).flow.SpaceTime :=
    ⟨⟨0,(greatest (D.index j)).1⟩,Classical.choice ((B.supportedPair (D.index j)).nonempty_slice _)⟩
  obtain ⟨xs,hx⟩ := D.setting.exists_pointConvergesWithin_extend z d
  have he := D.point_iff id
  rw [Option.map_id] at he
  have hx' := (he _ _).mp hx
  apply hreg z (hz.2.trans_lt hbδ) xs hx' (sqrt δ) (sqrt_pos.mpr hδ)
  simpa only [sq_sqrt hδ.le] using H z hz xs hx
end BryantBlueprint.PhysicalSourceSlabs
