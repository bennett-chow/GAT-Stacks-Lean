/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowFutureRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandRecenter
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # Buffered, recentered slice coverage inside a round past interval -/
noncomputable section
open Set Filter MeasureTheory Bamler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- The recentering preserves the intrinsic product distance, including its spherical factor. -/
theorem exists_round_slice_motion (t : Iio (0 : ℝ)) (v : RoundCylinder) (q : RoundLink) :
    ∃ e : RoundCylinder ≃ RoundCylinder, e v = (q,0) ∧
      ∀ x y, cylinderSliceEDist t x y = cylinderSliceEDist t (e x) (e y) := by
  obtain ⟨A,_,hA⟩ := exists_sphereDiffeo_det_one (n := 3) (by decide) v.1 q
  let Φ := roundCylinderDiffeomorph (n := 3) A (-v.2)
  let G := cylinderSliceMetric t
  have hG : Diffeomorph.pullbackMetricCross G Φ = G := by
    refine Eq.trans ?_ (localPull_cylinderSliceMetric_motion t A (-v.2))
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    rw [Diffeomorph.pullbackMetricCross_inner, localPullMetric_inner]
  refine ⟨Φ.toEquiv,?_,fun x y => ?_⟩
  · change Φ v = _
    simp only [Φ,roundCylinderDiffeomorph_apply,hA,neg_add_cancel]
  · change riemannianEDistOf G x y = riemannianEDistOf G (Φ x) (Φ y)
    rw [← edistOf_pullbackMetricCross G Φ x y, hG]
end BryantBlueprint.SphericalEnd

namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
local notation "V" => ofConjugateHeatFlowSupport μ

/-- The almost-everywhere round-slice assumption alone gives actual radius-atlas
coverage of these slices, with any prescribed pole sent to the fixed model point. -/
theorem RadiusAtlas.ae_exists_covered_marked_slice_of_round_window (D : B.RadiusAtlas p)
    {a b : ℝ} (hb : b < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b),
      ∃ θ : (V).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z)) :
    ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b) (x : (V).flow.Slice ⟨t,(ht.2.trans hb).le⟩) (q : RoundLink),
      ∃ e : (V).flow.Slice ⟨t,(ht.2.trans hb).le⟩ ≃ RoundCylinder, e x = (q,0) ∧
      (∀ y z, edist y z = cylinderSliceEDist ⟨t,ht.2.trans hb⟩ (e y) (e z)) ∧
      ∃ (ι : Type) (i : ι → D.chartIndex), (∀ j, Nonempty (D.chart (i j)).lim.Carrier) ∧
        ∃ h : ∀ j, t ∈ interior (D.chart (i j)).lim.times,
          ∀ y, ∃ j m, e ((D.chart (i j)).lim.slice ⟨t, interior_subset (h j)⟩ m) = y := by
  filter_upwards [hround] with t hslice ht x q
  obtain ⟨θ,hθ⟩ := hslice ht
  obtain ⟨A,hA,H⟩ := exists_round_slice_motion ⟨t,ht.2.trans hb⟩ (θ x) q
  let e := θ.trans A
  let ι := {i : D.chartIndex // Nonempty (D.chart i).lim.Carrier ∧
    t ∈ interior (D.chart i).lim.times}
  refine ⟨e,hA,fun y z => (hθ y z).trans (H _ _),ι,Subtype.val,
    fun j => j.2.1, fun j => j.2.2, ?_⟩
  intro y
  let z : (V).flow.SpaceTime := ⟨⟨t,(ht.2.trans hb).le⟩,e.symm y⟩
  have hp := D.radius_pos_at_end_of_round_window z.time ht.1 (ht.2.trans hb)
    (hround.mono fun _ h u => h ⟨u.1,u.2.trans ht.2⟩) z.point
  obtain ⟨i, ⟨⟨m, s⟩, hm⟩⟩ := D.mem_chart_of_positive_radius z (ht.2.trans hb) hp
  have hst : (s : ℝ) = t := congrArg (fun z : (V).flow.SpaceTime => (z.time : ℝ)) hm
  have hi : t ∈ interior (D.chart i).lim.times := hst ▸ (D.chart i).mem_interior_times
    D.setting m s.2 (mem_Iic.mpr le_rfl) (hst ▸ (ht.2.trans hb))
  have hs : s = ⟨t,interior_subset hi⟩ := Subtype.ext hst
  rw [hs] at hm
  exact ⟨⟨i, ⟨m⟩, hi⟩,m,(congrArg e (eq_of_heq (SpaceTime.mk.inj hm).2)).trans
    (e.apply_symm_apply y)⟩
end BryantBlueprint.PhysicalSourceSlabs
