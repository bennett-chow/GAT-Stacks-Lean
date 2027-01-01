import DifferentialGeometry.Analysis.Convex.PiecewiseAffine
import Mathlib.Geometry.Manifold.StructureGroupoid

namespace DifferentialGeometry

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private def piecewiseAffinePregroupoid : Pregroupoid E where
  property := IsLocallyPiecewiseAffineOn
  comp hf hg _ _ _ := hg.comp_inter hf
  id_mem := IsLocallyPiecewiseAffineOn.id Set.univ
  locality _ hf := IsLocallyPiecewiseAffineOn.locality hf
  congr _ heq hf := hf.congr heq

def piecewiseAffineGroupoid : StructureGroupoid E :=
  (piecewiseAffinePregroupoid E).groupoid

theorem mem_piecewiseAffineGroupoid {e : OpenPartialHomeomorph E E} :
    e ∈ piecewiseAffineGroupoid E ↔
      IsLocallyPiecewiseAffineOn e e.source ∧
        IsLocallyPiecewiseAffineOn e.symm e.target := Iff.rfl

instance : ClosedUnderRestriction (piecewiseAffineGroupoid E) where
  closedUnderRestriction he _ _ :=
    ⟨he.1.mono Set.inter_subset_left, he.2.mono Set.inter_subset_left⟩

end DifferentialGeometry
