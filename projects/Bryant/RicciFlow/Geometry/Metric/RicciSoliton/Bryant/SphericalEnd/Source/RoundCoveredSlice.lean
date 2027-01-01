/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RoundCylinder

/-! # A whole round slice covered by genuine original-stage parabolic charts -/
noncomputable section
open Set Filter Bamler
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology
namespace BryantBlueprint.PhysicalSourceSlabs
universe u
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
local notation "V" => ofConjugateHeatFlowSupport μ

/-- For every physical realization of an actual round tangent, and at every
strictly negative time, its true radius atlas has a subfamily of nonempty
charts with buffered times that covers the whole marked cylinder slice. -/
theorem RadiusAtlas.exists_covered_round_slice (D : B.RadiusAtlas p)
    (hround : IsRoundShrinkingCylinder (V)) {t : ℝ} (ht : t < 0) :
    ∃ (ht₀ : t ∈ (V).times) (e : (V).flow.Slice ⟨t, ht₀⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) ∧
      ∃ (ι : Type) (i : ι → D.chartIndex), (∀ j, Nonempty (D.chart (i j)).lim.Carrier) ∧
        ∃ h : ∀ j, t ∈ interior (D.chart (i j)).lim.times,
          ∀ y, ∃ j q, e ((D.chart (i j)).lim.slice ⟨t, interior_subset (h j)⟩ q) = y := by
  obtain ⟨ht₀, e, he⟩ := hround.roundSlices ⟨t, ht⟩
  let ι := {i : D.chartIndex // Nonempty (D.chart i).lim.Carrier ∧
    t ∈ interior (D.chart i).lim.times}
  refine ⟨ht₀, e, he, ι, Subtype.val, fun j => j.2.1, fun j => j.2.2, ?_⟩
  intro y
  let z : (V).flow.SpaceTime := ⟨⟨t, ht₀⟩, e.symm y⟩
  have hpos := D.radius_pos_of_round_seed hround.roundSlices (AEIsometry.refl (V)) z ht
  obtain ⟨i, ⟨⟨q, s⟩, hq⟩⟩ := D.mem_chart_of_positive_radius z ht hpos
  have hst : (s : ℝ) = t := congrArg (fun z : (V).flow.SpaceTime => (z.time : ℝ)) hq
  have hi : t ∈ interior (D.chart i).lim.times := hst ▸ (D.chart i).mem_interior_times
    D.setting q s.2 (mem_Iic.mpr le_rfl) (hst ▸ ht)
  have hs : s = ⟨t, interior_subset hi⟩ := Subtype.ext hst
  rw [hs] at hq
  exact ⟨⟨i, ⟨q⟩, hi⟩, q, (congrArg e (eq_of_heq (SpaceTime.mk.inj hq).2)).trans
    (e.apply_symm_apply y)⟩

end BryantBlueprint.PhysicalSourceSlabs
