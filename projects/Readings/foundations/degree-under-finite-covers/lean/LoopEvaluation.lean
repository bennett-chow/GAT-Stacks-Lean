/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean LoopEvaluation.lean
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.EssentialClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing

open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace RicciFlow.Book.LoopEvaluation

local notation "LoopCircle" => DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Circle

variable {Q : Type*} [TopologicalSpace Q]

private def evaluate : C(ContractibleContinuousLoop Q × LoopCircle, Q) :=
  ⟨fun p => p.1.val p.2,
   continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

/-- Evaluate the loop indexed by the point of the two-sphere at the given circle time. -/
def familyEvaluation (F : ContractibleSphereFamily Q) : C(Sphere 2 × LoopCircle, Q) :=
  evaluate.comp (F.prodMap (ContinuousMap.id LoopCircle))

/-- Evaluating a free homotopy of families gives a homotopy of maps on the product. -/
theorem homotopic_evaluation {F G : ContractibleSphereFamily Q} (h : F.Homotopic G) :
    (familyEvaluation F).Homotopic (familyEvaluation G) := by
  obtain ⟨H⟩ := h
  exact ⟨(ContinuousMap.Homotopy.refl evaluate).comp (H.prodMap (ContinuousMap.Homotopy.refl _))⟩

/-- A nonzero image in third homology rules out a deformation of the family to constant loops. -/
-- BEGIN READER essential_of_evaluation_nonzero
theorem essential_of_evaluation_nonzero {Q : Type} [TopologicalSpace Q]
    (F : ContractibleSphereFamily Q) (z : integralSingularHomology 3 (Sphere 2 × LoopCircle))
    (hnonzero : integralSingularHomologyMap 3 (familyEvaluation F) z ≠ 0) :
    IsEssentialFamilyClass (FreeHomotopyClass.mk F) := by
  intro centers heq
  have hh := homotopic_evaluation ((FreeHomotopyClass.mk_eq_mk_iff _ _).mp heq)
  have hm := integralSingularHomologyMap_homotopic 3 hh
  have hf : familyEvaluation (constantContractibleLoops.comp centers) =
      centers.comp (ContinuousMap.fst : C(Sphere 2 × LoopCircle, Sphere 2)) := rfl
  let := integralSphereHomology_subsingleton 2 3 (EuclideanSpace ℝ (Fin 3))
    (by simp) (by decide) (by decide)
  apply hnonzero
  rw [← hm, hf, integralSingularHomologyMap_comp, LinearMap.comp_apply,
    Subsingleton.elim (integralSingularHomologyMap 3 ContinuousMap.fst z) 0, map_zero]
-- END READER essential_of_evaluation_nonzero

end RicciFlow.Book.LoopEvaluation
