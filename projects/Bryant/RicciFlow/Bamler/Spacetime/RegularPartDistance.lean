/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance

/-!
# The distance of the canonical regular spacetime

The regular slice distance and the slice distance of `regularPartSpacetime` are
chain distances from precisely the same restricted regular charts. Their equality
connects the metric-flow distance API to ordinary spacetime parabolic neighborhoods.

The atlas compatibility input is retained by the canonical spacetime constructor.
No identification with a separate globally constructed Riemannian slice manifold
is asserted here. Intermediate points outside the regular slice have infinite
one-chart cost and cannot shorten either distance.

Source: Bamler II, arXiv:2008.09298v2, `Thm_regular_part_XX_b` and the definition of
`d_{g_t}` before `Prop_RR_intrinsic`; consumer: Bamler III, arXiv:2009.03243v2,
`Lem_tdrrm_g`, ordinary parabolic neighborhoods on the actual regular part.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry
open scoped ENNReal Manifold

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}
  {hI : I.OrdConnected} {hIn : I.Nontrivial}
  {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
  {t : I}

private theorem spacetime_le_regularChart (x y : F.Slice t)
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    (hy : (⟨t, y⟩ : F.SpaceTime) ∈ F.regularPart) :
    (F.regularPartSpacetime hI hIn hcompat).sliceEDist t ⟨⟨t, x⟩, hx⟩ ⟨⟨t, y⟩, hy⟩ ≤
      F.regularChartSliceEDist t x y := by
  refine le_iInf fun φ => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
    le_iInf fun ha => le_iInf fun hb => ?_
  subst ha hb
  exact (F.regularPartSpacetime hI hIn hcompat).sliceEDist_le
    (φ := φ.toRegularPartChart) ⟨φ, rfl⟩ a b ⟨t, ht⟩ rfl

private theorem regularChart_le_spacetime_chart (x y : F.Slice t)
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    (hy : (⟨t, y⟩ : F.SpaceTime) ∈ F.regularPart) :
    F.regularChartSliceEDist t x y ≤
      (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t
        ⟨⟨t, x⟩, hx⟩ ⟨⟨t, y⟩, hy⟩ := by
  refine le_iInf₂ fun φ hφ => ?_
  obtain ⟨φ, rfl⟩ := hφ
  refine le_iInf fun a => le_iInf fun b => le_iInf fun s =>
    le_iInf fun hs => le_iInf fun ha => le_iInf fun hb => ?_
  have ht : (t : ℝ) ∈ φ.openTimes := hs ▸ s.2
  have hst : s = ⟨t, ht⟩ := Subtype.ext hs
  subst hst
  have hax : φ.slice ⟨t, ht.1⟩ a = x :=
    (φ.eq_slice_of_toSpaceTime_eq (p := (a, ⟨t, ht.1⟩))
      (t := ⟨t, ht.1⟩) (congrArg Subtype.val ha)).2
  have hby : φ.slice ⟨t, ht.1⟩ b = y :=
    (φ.eq_slice_of_toSpaceTime_eq (p := (b, ⟨t, ht.1⟩))
      (t := ⟨t, ht.1⟩) (congrArg Subtype.val hb)).2
  rw [← hax, ← hby]
  exact F.regularChartSliceEDist_le φ ht a b

/-- The canonical regular spacetime and the metric flow's regular slice have
exactly the same extended distance, including the value `∞`. The points, chart
metrics and atlas are the actual ones supplied by `F`. -/
theorem regularPartSpacetime_sliceEDist (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (t : I) (x y : F.Slice t)
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    (hy : (⟨t, y⟩ : F.SpaceTime) ∈ F.regularPart) :
    (F.regularPartSpacetime hI hIn hcompat).sliceEDist t
        ⟨⟨t, x⟩, hx⟩ ⟨⟨t, y⟩, hy⟩ = F.regularSliceEDist t x y := by
  let S := F.regularPartSpacetime hI hIn hcompat
  apply le_antisymm
  · refine le_iInf fun l => ?_
    induction l generalizing x with
    | nil => exact spacetime_le_regularChart x y hx hy
    | cons z l ih =>
      by_cases hz : (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart
      · exact (S.sliceEDist_triangle t _ ⟨⟨t, z⟩, hz⟩ _).trans
          (add_le_add (spacetime_le_regularChart x z hx hz) (ih z hz))
      · rw [regularChainEDist, F.regularChartSliceEDist_comm x z,
          F.regularChartSliceEDist_eq_top_of_not_mem hz x, top_add]
        exact le_top
  · refine le_iInf fun l => ?_
    induction l generalizing x with
    | nil =>
      exact (F.regularSliceEDist_le_regularChartSliceEDist x y).trans
        (regularChart_le_spacetime_chart x y hx hy)
    | cons z l ih =>
      by_cases hz : z.1.time = t
      · rcases z with ⟨⟨zt, zp⟩, hzreg⟩
        dsimp only at hz
        subst zt
        exact (F.regularSliceEDist_triangle x zp y).trans
          (add_le_add ((F.regularSliceEDist_le_regularChartSliceEDist x zp).trans
            (regularChart_le_spacetime_chart x zp hx hzreg)) (ih zp hzreg))
      · have hzt : S.time z ≠ (t : ℝ) := fun h => hz (Subtype.ext h)
        change F.regularSliceEDist t x y ≤ S.chartSliceEDist t _ z + S.chainEDist t z l _
        rw [S.chartSliceEDist_comm, S.chartSliceEDist_eq_top_of_time_ne hzt, top_add]
        exact le_top

end Bamler.MetricFlow
