import IndexTheory.Index.ActualLocalOrientationObstruction
import IndexTheory.Index.OrientedAtlasCriterion
import Mathlib.Tactic.Linter

/-!
# A global orientation gives orientations near compact sets

`ActualLocalOrientationObstruction.OrientableAtlasNear` asks for a locally constant orientation on an
open neighbourhood of every compact subset of the irreducible locus. This file proves that it is
implied by the global condition `ActualPhysicalAtlasObstruction.OrientableAtlas`, so the near form
of S06 is a genuine weakening:
- `tangentCoordChange_opens`: on an open subset `U` of a manifold modelled on `E`, the tangent
  coordinate changes of the induced atlas agree with those of the ambient atlas;
- `isLocallyConstantOrientation_restrict`: a locally constant orientation restricts to one on `U`;
- `orientableAtlasNear_of_orientableAtlas`.
-/
noncomputable section
namespace IndexTheory.Index.OrientableAtlasNearOfGlobal
open Set Topology Filter
open scoped Manifold ContDiff
open SmoothHomologicalOrientation ActualPhysicalAtlasObstruction ActualLocalOrientationObstruction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) 1 Y]

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 Y] in
/-- Membership in a chart source of the induced atlas on an open subset. -/
theorem mem_chartAt_source_opens (U : TopologicalSpace.Opens Y) {x p : U} :
    x ∈ (chartAt E p).source ↔ (x : Y) ∈ (chartAt E (p : Y)).source := by
  rw [show chartAt E p = (chartAt E (p : Y)).subtypeRestr ⟨p⟩ from rfl,
    OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- On an open subset, the tangent coordinate change of the induced atlas is the ambient one. -/
theorem tangentCoordChange_opens (U : TopologicalSpace.Opens Y) (x p : U) :
    tangentCoordChange 𝓘(ℝ, E) x p x = tangentCoordChange 𝓘(ℝ, E) (x : Y) (p : Y) (x : Y) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
  have hxU : chartAt E x = (chartAt E (x : Y)).subtypeRestr ⟨x⟩ := rfl
  have hpU : chartAt E p = (chartAt E (p : Y)).subtypeRestr ⟨p⟩ := rfl
  rw [hxU, hpU]
  have hpt : (chartAt E (x : Y)).subtypeRestr ⟨x⟩ x = chartAt E (x : Y) (x : Y) := rfl
  rw [hpt]
  apply Filter.EventuallyEq.fderiv_eq
  have hmem : chartAt E (x : Y) (x : Y) ∈ ((chartAt E (x : Y)).subtypeRestr ⟨x⟩).target :=
    (chartAt E (x : Y)).map_subtype_source ⟨x⟩ (mem_chart_source E (x : Y))
  filter_upwards [((chartAt E (x : Y)).subtypeRestr ⟨x⟩).open_target.mem_nhds hmem] with w hw
  change (chartAt E (p : Y)) (((chartAt E (x : Y)).subtypeRestr ⟨x⟩).symm w : Y) =
    (chartAt E (p : Y)) ((chartAt E (x : Y)).symm w)
  rw [← (chartAt E (x : Y)).subtypeRestr_symm_apply ⟨x⟩ hw]
  rfl

/-- A locally constant tangent orientation restricts to an open subset. -/
theorem isLocallyConstantOrientation_restrict (U : TopologicalSpace.Opens Y)
    (o : ∀ y : Y, Orientation ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o) :
    IsLocallyConstantOrientation (M := U) (fun y => o y) := by
  intro p
  obtain ⟨V, hVs, hVo, hpV, hV⟩ := ho p
  refine ⟨Subtype.val ⁻¹' V, fun x hx => (mem_chartAt_source_opens U).2 (hVs hx),
    hVo.preimage continuous_subtype_val, hpV, fun x hx => ?_⟩
  have h1 := hV x hx
  have hxs : (x : Y) ∈ (chartAt E (p : Y)).source := hVs hx
  have hps : (p : Y) ∈ (chartAt E (p : Y)).source := mem_chart_source E (p : Y)
  have hxsU : x ∈ (chartAt E p).source := (mem_chartAt_source_opens U).2 hxs
  have hpsU : p ∈ (chartAt E p).source := mem_chart_source E p
  convert h1 using 1
  · congr 2
    ext v
    exact (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange (M := U) hxsU v).trans
      ((congrArg (fun T : E →L[ℝ] E => T v) (tangentCoordChange_opens U x p)).trans
        (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange (M := Y) hxs v).symm)
  · congr 2
    ext v
    exact (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange (M := U) hpsU v).trans
      ((congrArg (fun T : E →L[ℝ] E => T v) (tangentCoordChange_opens U p p)).trans
        (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange (M := Y) hps v).symm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ, E) 1 Y] in
/-- **The global orientation condition S06 implies its form near compact sets.** -/
theorem orientableAtlasNear_of_orientableAtlas {P V F Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : P × V → F} {g : P × V → Z} {u : V} {η : Z}
    (act : MulAction Circle (RegularFiberQuotientPatch.equationFiber f g η))
    (hc : @ContinuousSMul Circle (RegularFiberQuotientPatch.equationFiber f g η) act.toSMul _ _)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act,
      IrreducibleQuotientManifold.Witness act k q)
    (h : OrientableAtlas (u := u) act hc k w) : OrientableAtlasNear (u := u) act hc k w := by
  let := IrreducibleQuotientManifold.chartedSpace act hc k w
  intro hman K _
  obtain ⟨o, ho⟩ := @h hman
  exact ⟨⊤, fun y _ => trivial, fun y => o y, isLocallyConstantOrientation_restrict ⊤ o ho⟩

end IndexTheory.Index.OrientableAtlasNearOfGlobal
#lint- only unusedArguments simpNF checkType synTaut
