/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGlobalChart

/-! # A single smooth marking of all negative-time metrics -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- A global round marking is a genuine two-equation flow box with a fixed diffeomorphism
of its carrier onto the full product. -/
structure RoundWorldlineChart (V : MetricFlowPair.{u} (Iic (0 : ℝ))) where
  chart : V.flow.RegularChart
  dim_four : chart.dim = 4
  times_eq : chart.times = Iio 0
  onto : ∀ r : chart.times, Function.Surjective (chart.slice r)
  coord : Diffeomorph (𝓡 chart.dim) Cyl chart.Carrier RoundCylinder ∞
  inner_eq : ∀ (t : Iio (0 : ℝ)) (p : chart.Carrier) (v w : TangentSpace (𝓡 chart.dim) p),
    (chart.metric t).inner p v w = (cylinderSliceMetric t).inner (coord p)
      (mfderiv (𝓡 chart.dim) Cyl coord p v) (mfderiv (𝓡 chart.dim) Cyl coord p w)

/-- Prescribe the gauge at one fixed negative time in the global flow box. -/
theorem exists_roundWorldlineChart_with_marking {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V) (φ : V.flow.RegularChart)
    (hd : φ.dim = 4) (hJ : φ.times = Iio 0) (honto : ∀ r, Function.Bijective (φ.slice r))
    {T : ℝ} (hTneg : T < 0)
    (θ : V.flow.Slice ⟨T, φ.times_subset (hJ.symm ▸ hTneg)⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨T, hTneg⟩ (θ x) (θ y)) :
    ∃ C : RoundWorldlineChart V, ∀ y : C.chart.Carrier,
      C.coord y = θ (C.chart.slice ⟨T, C.times_eq.symm ▸ hTneg⟩ y) := by
  let t₀ : φ.times := ⟨T, hJ.symm ▸ hTneg⟩
  let χ := θ ∘ φ.slice t₀
  have hlocal : IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ := fun p =>
    (regularChart_round_slice_of_leftAccumulation φ t₀ hTneg
      (isLeftAccumulationTime_of_Ioo_subset (show T - 1 < T by linarith)
        (fun r hr => φ.times_subset (hJ.symm ▸ (hr.2.trans hTneg)))) θ hθ p).2.1 p
  let k := hlocal.diffeomorphOfBijective (θ.bijective.comp (honto t₀))
  refine ⟨⟨φ, hd, hJ, fun r => (honto r).2, k, ?_⟩, fun _ => rfl⟩
  intro t p v w
  let a := min T (t : ℝ) - 1
  let b := (max T (t : ℝ)) / 2
  have hneg : max T (t : ℝ) < 0 := max_lt hTneg t.2
  have hab₁ : a < min T (t : ℝ) := sub_lt_self _ zero_lt_one
  have hab₂ : max T (t : ℝ) < b := by dsimp [b]; linarith
  have hb : b < 0 := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ φ.times := fun _ hr => hJ.symm ▸ (hr.2.trans_lt hb)
  have hTT : T ∈ Ioo a b :=
    ⟨hab₁.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hab₂⟩
  have htt : (t : ℝ) ∈ Ioo a b :=
    ⟨hab₁.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hab₂⟩
  exact (regularChart_synchronous_cylinder_metric hround e φ hb.le hsub hTT θ hθ).2
    t htt p v w

/-- For a global regular chart, the marking from one good time synchronizes the metric
on every negative time. The time windows in the local metric identity can be enlarged
while the reference map remains fixed. -/
theorem roundWorldlineChart_of_global_chart {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V) (φ : V.flow.RegularChart)
    (hd : φ.dim = 4) (hJ : φ.times = Iio 0) (honto : ∀ r, Function.Bijective (φ.slice r)) :
    Nonempty (RoundWorldlineChart V) := by
  have hvol : volume (Ioo (-2 : ℝ) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨S, _, _, hfull, hmark⟩ := exists_measurable_round_marked_times hround e
  have hcommon : (Ioo (-2 : ℝ) (-1) ∩ S).Nonempty := by
    by_contra! hn
    apply hvol
    apply measure_mono_null _ hfull
    intro s hs
    exact ⟨lt_trans hs.2 (by norm_num), fun h => (eq_empty_iff_forall_notMem.mp hn) s ⟨hs, h⟩⟩
  obtain ⟨T, hT, hg⟩ := hcommon
  obtain ⟨η⟩ := hmark T hg
  have hTneg : T < 0 := η.neg
  obtain ⟨C, _⟩ := exists_roundWorldlineChart_with_marking hround e φ hd hJ honto hTneg
    η.equiv η.metric
  exact ⟨C⟩

namespace PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The original supported representative of a metric-only round seed has a single
global round worldline marking, without prescribing any transition measures. -/
theorem RadiusAtlas.nonempty_roundWorldlineChart (D : B.RadiusAtlas p)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ))
    (hf : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous) :
    Nonempty (RoundWorldlineChart (ofConjugateHeatFlowSupport μ)) := by
  obtain ⟨φ, hd, ht, hh⟩ := D.exists_global_round_chart hround e hf
  exact roundWorldlineChart_of_global_chart hround e φ hd ht hh

end PhysicalSourceSlabs
end BryantBlueprint
