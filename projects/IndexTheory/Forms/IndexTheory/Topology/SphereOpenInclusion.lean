import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.SphereOrientation

/-! # The actual sphere inclusion into an open neighborhood -/
noncomputable section
open Manifold Module Set Metric DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The smooth sphere inclusion, with codomain restricted to any open set
containing the sphere. -/
def sphereInclusionToOpen (U : TopologicalSpace.Opens E)
    (hU : sphere (0 : E) 1 ⊆ (U : Set E)) :
    C^∞⟮𝓡 n,sphere (0 : E) 1;𝓘(ℝ,E),U⟯ :=
  ⟨fun p => ⟨p,hU p.property⟩,
    (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_coe_sphere⟩

@[simp] theorem coe_sphereInclusionToOpen (U : TopologicalSpace.Opens E)
    (hU : sphere (0 : E) 1 ⊆ (U : Set E)) (p : sphere (0 : E) 1) :
    (sphereInclusionToOpen (n := n) U hU p : E) = (p : E) := rfl

/-- The differential is exactly that of the original sphere inclusion. -/
theorem mfderiv_sphereInclusionToOpen (U : TopologicalSpace.Opens E)
    (hU : sphere (0 : E) 1 ⊆ (U : Set E)) (p : sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ,E) (sphereInclusionToOpen (n := n) U hU) p =
      mfderiv (𝓡 n) 𝓘(ℝ,E) (Subtype.val : sphere (0 : E) 1 → E) p :=
  (mfderiv_subtypeVal_comp (sphereInclusionToOpen (n := n) U hU) p).symm

end IndexTheory
