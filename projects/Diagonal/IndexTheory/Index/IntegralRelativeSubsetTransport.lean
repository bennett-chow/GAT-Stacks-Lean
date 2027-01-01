import IndexTheory.Index.IntegralRelativeLowVanishing
import IndexTheory.Index.OrbitLineContractibleChart
import IndexTheory.Index.IntegralRelativeMayerVietoris
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeSubsetTransport
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open OrbitLineContractibleChart IntegralRelativeMayerVietoris ComplexLocalThomClass

/-- Transfer actual relative cohomology vanishing through a genuine pair
homeomorphism, using the already proved original pullback bijection. -/
theorem subsingleton_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) (T : Set Y)
    (hf : MapsTo (toContinuousMap e) S T) (hg : MapsTo (toContinuousMap e.symm) T S)
    (n : ℕ) [Subsingleton (integralRelativeCohomology n T)] :
    Subsingleton (integralRelativeCohomology n S) :=
  (pairHomeomorph_bijective e S T hf hg n).surjective.subsingleton

variable {X : Type} [TopologicalSpace X]

/-- Flatten the two actual nested subspace carriers, preserving their
original points and induced topologies. -/
def nestedHomeomorph (V U : Set X) (hU : U ⊆ V) : onSubspace V U ≃ₜ U where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,hU p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Vanishing on the original U pair transfers to its literal nested
representation inside V, with the support set S unchanged. -/
theorem nested (S V U : Set X) (hU : U ⊆ V) (n : ℕ)
    [Subsingleton (integralRelativeCohomology n (onSubspace U S))] :
    Subsingleton (integralRelativeCohomology n
      (onSubspace (onSubspace V U) (onSubspace V S))) :=
  subsingleton_of_homeomorph (nestedHomeomorph V U hU)
    (onSubspace (onSubspace V U) (onSubspace V S)) (onSubspace U S)
    (fun _ h => h) (fun _ h => h) n

/-- Forgetting the actual universal-subspace wrapper is an original-point
homeomorphism; it does not replace the underlying space. -/
def univHomeomorph : (univ : Set X) ≃ₜ X where
  toFun p := p.val
  invFun p := ⟨p,mem_univ p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

theorem from_univ (S : Set X) (n : ℕ)
    [Subsingleton (integralRelativeCohomology n (onSubspace (univ : Set X) S))] :
    Subsingleton (integralRelativeCohomology n S) :=
  subsingleton_of_homeomorph (univHomeomorph (X := X)).symm S
    (onSubspace (univ : Set X) S) (fun _ h => h) (fun _ h => h) n

/-- The empty piece starts finite induction with an actual empty-pair
construction, including the empty-base case. -/
theorem empty_zero_and_one (S : Set X) :
    Subsingleton (integralRelativeCohomology 0 (onSubspace (∅ : Set X) S)) ∧
      Subsingleton (integralRelativeCohomology 1 (onSubspace (∅ : Set X) S)) := by
  let A := onSubspace (∅ : Set X) S
  let r : C((∅ : Set X),A) := ⟨fun x => isEmptyElim x,continuous_of_discreteTopology⟩
  have heq : (singularSubspaceInclusion A).comp r = ContinuousMap.id (∅ : Set X) := by
    ext x
    exact isEmptyElim x
  exact IntegralRelativeLowVanishing.zero_and_one A r
    (heq ▸ ContinuousMap.Homotopic.refl _) (fun a => isEmptyElim a.val)

end IndexTheory.Index.IntegralRelativeSubsetTransport
#lint- only unusedArguments simpNF checkType synTaut
