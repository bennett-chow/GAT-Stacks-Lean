/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWholeSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGlobalFlowBox

/-! # A single worldline chart covering the entire physical round seed -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ))

include hround e in
/-- Every regular worldline through the strict past of the supported round seed
is defined at every negative time. -/
theorem RadiusAtlas.survival_all_negative (hf : (V).flow.IsFutureContinuous)
    (x : (V).flow.regularPart) (hx : (x.val.time : ℝ) < 0) :
    Iio (0 : ℝ) ⊆ ((V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
      (D.compatible none)).survivalTimes x := by
  let 𝒮 := (V).flow.regularPartSpacetime (D.ordConnected none) (D.nontrivial none)
    (D.compatible none)
  apply RicciFlowSpacetime.survival_of_whole_slices (S := 𝒮) (fun _ h => mem_Iic.mpr h.le)
    isOpen_Iio isPreconnected_Iio _ _ x hx
  · intro r hr
    let t : (V).times := ⟨r, mem_Iic.mpr hr.le⟩
    let z : (V).flow.SpaceTime := ⟨t, ((V).nonempty_slice t).some⟩
    exact ⟨⟨z, D.isRegularPoint_of_positive_radius z hr (D.radius_pos_of_round_seed hround e z hr)⟩,
      rfl⟩
  · intro y z he hy r hr h
    let t := y.val.time
    have ht : (t : ℝ) < 0 := hy
    have hfull := D.surjective_round_toSlice hround e ht
    obtain ⟨u, hu⟩ := SliceManifold.exists_val_of_surjective_toSlice hfull y rfl
    obtain ⟨v, hv⟩ := SliceManifold.exists_val_of_surjective_toSlice hfull z he.symm
    exact hv ▸ D.survival_whole_slice hround e hf ht hr u v (hu.symm ▸ h)

include D hround e in
/-- There is one genuine four-dimensional Bamler regular chart on the whole strict past.
All slice maps are bijections onto the actual physical fibers, including at exceptional times;
the chart carries both the heat and the conjugate heat equations from Definition 9.11. -/
theorem RadiusAtlas.exists_global_round_chart (hf : (V).flow.IsFutureContinuous) :
    ∃ φ : (V).flow.RegularChart, φ.dim = 4 ∧ φ.times = Iio 0 ∧
      ∀ r : φ.times, Function.Bijective (φ.slice r) := by
  let t : (V).times := ⟨-1, mem_Iic.mpr (by norm_num)⟩
  have ht : (t : ℝ) < 0 := by norm_num [t]
  obtain ⟨φ, hd, htime, hs⟩ := exists_surjective_regularChart_of_survival
    (D.ordConnected none) (D.nontrivial none) (D.compatible none) ordConnected_Iio
    isOpen_Iio (fun _ h => mem_Iic.mpr h.le) ht
    (fun z h => D.isRegularPoint_of_positive_radius z h (D.radius_pos_of_round_seed hround e z h))
    (D.surjective_round_toSlice hround e ht) (D.survival_all_negative hround e hf)
  exact ⟨φ, hd, htime, fun r => ⟨φ.injective_slice r, hs r⟩⟩

end BryantBlueprint.PhysicalSourceSlabs
