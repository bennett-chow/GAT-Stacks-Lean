import IndexTheory.SpinCIndex.Applications.RealRelativeLowVanishing
import IndexTheory.SpinCIndex.Applications.PuncturedExteriorHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing

/-!
# Low-degree real relative homology of arbitrary-base complex product pairs

The base is an arbitrary topological space. Only the fiber subset must be
path connected and contain a supplied point. This includes the punctured
complex plane and the actual open exterior of the radius-two disk.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.RealProductPairLowVanishing
open SingularRealRelativeHomology RealRelativeLowVanishing PuncturedExteriorHomotopy
universe u
variable (B : Type u) [TopologicalSpace B] (F : Set ℂ)

def productSubset : Set (B × ℂ) := {p | p.2 ∈ F}

def productSubsetHomeomorph : productSubset B F ≃ₜ B × F where
  toFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- A supplied fiber point gives the actual nonzero or exterior section. -/
def sectionRetraction (a : F) : C(B × ℂ, productSubset B F) :=
  ⟨fun p => ⟨(p.1, a.val), a.property⟩, by fun_prop⟩

/-- Straight-line motion is only asserted in the whole fiber, not in F. -/
def wholeHomotopy (a : F) : ContinuousMap.Homotopy
    ((singularSubspaceInclusion (productSubset B F)).comp (sectionRetraction B F a))
    (ContinuousMap.id (B × ℂ)) where
  toFun p := (p.2.1, (1 - p.1.val) • a.val + p.1.val • p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by simp [sectionRetraction, singularSubspaceInclusion]
  map_one_left p := by simp

theorem subspace_joined [PathConnectedSpace F] (a : F) (p : productSubset B F) :
    Joined (sectionRetraction B F a p.val) p := by
  have h : Joined (p.val.1, a) (p.val.1, (⟨p.val.2, p.property⟩ : F)) :=
    (Joined.refl p.val.1).prod (PathConnectedSpace.joined _ _)
  exact h.map (productSubsetHomeomorph B F).symm.continuous

/-- Actual relative H₀ and H₁ vanish, with no hypothesis on base components. -/
theorem product_zero_and_one [PathConnectedSpace F] (a : F) :
    Subsingleton (relativeRealHomology 0 (productSubset B F)) ∧
      Subsingleton (relativeRealHomology 1 (productSubset B F)) :=
  zero_and_one (productSubset B F) (sectionRetraction B F a)
    ⟨wholeHomotopy B F a⟩ (subspace_joined B F a)

/-- Specialization to the literal punctured complex product pair. -/
theorem punctured_zero_and_one :
    Subsingleton (relativeRealHomology 0 (productSubset B {z : ℂ | z ≠ 0})) ∧
      Subsingleton (relativeRealHomology 1 (productSubset B {z : ℂ | z ≠ 0})) := by
  let : PathConnectedSpace {z : ℂ | z ≠ 0} :=
    puncturedSpace_pathConnected_of_finrank ℂ
      (by simp)
  exact product_zero_and_one B _ ⟨1, one_ne_zero⟩

/-- The actual open complex exterior is path connected, by the proved radial homotopies. -/
theorem exterior_pathConnected (R : ℝ) (hR : 0 ≤ R) : PathConnectedSpace (Exterior ℂ R) := by
  let : PathConnectedSpace (Punctured ℂ) := puncturedSpace_pathConnected_of_finrank ℂ (by simp)
  refine { nonempty := ⟨push R hR (⟨1, one_ne_zero⟩ : Punctured ℂ)⟩, joined := ?_ }
  intro x y
  exact (show Joined x (push R hR (inclusion R hR x)) from
    ⟨(exteriorHomotopy R hR).evalAt x⟩).trans
      (((PathConnectedSpace.joined (inclusion R hR x) (inclusion R hR y)).map
        (push R hR).continuous).trans ⟨((exteriorHomotopy R hR).evalAt y).symm⟩)

/-- The radius-two product pair used by the curvature cocycle has actual vanishing H₀ and H₁. -/
theorem exterior_zero_and_one :
    Subsingleton (relativeRealHomology 0 (productSubset B {z : ℂ | 2 < ‖z‖})) ∧
      Subsingleton (relativeRealHomology 1 (productSubset B {z : ℂ | 2 < ‖z‖})) := by
  let : PathConnectedSpace {z : ℂ | 2 < ‖z‖} := exterior_pathConnected 2 (by norm_num)
  exact product_zero_and_one B _ (push 2 (by norm_num) (⟨1, one_ne_zero⟩ : Punctured ℂ))

end IndexTheory.SpinCIndex.RealProductPairLowVanishing
