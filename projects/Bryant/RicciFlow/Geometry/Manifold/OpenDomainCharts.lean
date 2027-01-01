/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.EuclideanCharts

/-! # Euclidean charts on the ambient manifold from an open exhaustion domain -/
set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Topology
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Schauder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- The actual Euclidean chart on an open domain, viewed as an ambient partial
homeomorphism. Its source lies in that same domain. -/
def openDomainEuclideanChart (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (U : Opens M) (p : U) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm.trans (euclideanChart I p)

@[simp] theorem openDomainEuclideanChart_symm_apply (U : Opens M) (p : U)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (openDomainEuclideanChart I U p).symm y =
      ((extChartAt I p).symm ((toEuclidean (E := E)).symm y)).val := rfl

@[simp] theorem openDomainEuclideanChart_apply_coe (U : Opens M) (p x : U) :
    openDomainEuclideanChart I U p x.val = toEuclidean (extChartAt I p x) := by
  change euclideanChart I p ((U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm x.val) = _
  have hy : (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm x.val = x :=
    (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).left_inv (mem_univ x)
  rw [hy]
  rfl

@[simp] theorem openDomainEuclideanChart_target (U : Opens M) (p : U) :
    (openDomainEuclideanChart I U p).target =
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target := by
  simp [openDomainEuclideanChart]

/-- The ambient chart only uses points of its original open domain. -/
theorem openDomainEuclideanChart_source_subset (U : Opens M) (p : U) :
    (openDomainEuclideanChart I U p).source ⊆ U := by
  intro x hx
  have hh : x ∈ (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).target := hx.1
  rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hh
  exact hh

/-- Source membership agrees with the actual domain chart at every domain point. -/
theorem mem_openDomainEuclideanChart_source (U : Opens M) (p x : U) :
    x.val ∈ (openDomainEuclideanChart I U p).source ↔ x ∈ (extChartAt I p).source := by
  change (x.val ∈ (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).target ∧
    (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm x.val ∈ (euclideanChart I p).source) ↔ _
  have hy : (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm x.val = x :=
    (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).left_inv (mem_univ x)
  rw [hy]
  simp only [Opens.openPartialHomeomorphSubtypeCoe_target, euclideanChart_source]
  exact ⟨And.right, fun h => ⟨x.property, h⟩⟩

variable [IsManifold I ∞ M]

/-- The ambient chart is smooth for the unchanged original manifold model. -/
theorem openDomainEuclideanChart_contMDiffOn (U : Opens M) (p : U) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (openDomainEuclideanChart I U p) (openDomainEuclideanChart I U p).source := by
  intro x hx
  let y : U := ⟨x, openDomainEuclideanChart_source_subset U p hx⟩
  have hy : y ∈ (euclideanChart I p).source :=
    (mem_openDomainEuclideanChart_source U p y).mp hx
  have hh := (euclideanChart_contMDiffOn (I := I) p).contMDiffAt
    ((euclideanChart I p).open_source.mem_nhds hy)
  have heq : (fun z : U => openDomainEuclideanChart I U p z.val) = euclideanChart I p := by
    funext z
    exact openDomainEuclideanChart_apply_coe U p z
  rw [← heq] at hh
  exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt

/-- The inverse chart is the actual open-domain inverse followed by inclusion. -/
theorem openDomainEuclideanChart_symm_contMDiffOn (U : Opens M) (p : U) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (openDomainEuclideanChart I U p).symm (openDomainEuclideanChart I U p).target := by
  have hh := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).comp_contMDiffOn
    (euclideanChart_symm_contMDiffOn (I := I) p)
  change ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
    (fun y => ((extChartAt I p).symm ((toEuclidean (E := E)).symm y)).val) _
  simpa only [Function.comp_def, openDomainEuclideanChart_target,
    euclideanChart_symm_apply, euclideanChart_target] using hh

end RicciFlow.Geometry.Manifold
