import Continuation.KirbySiebenmannHomogeneousBar.Comparison
import Continuation.KirbySiebenmannHomogeneousBar.Principal

/-! The actual map EH → EG, its simplicial homotopy inverse and its square on PL orbits. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {G K : SimplicialObject GrpCat.{u}}

/-- Apply the original group-family morphism to every homogeneous vertex coordinate. -/
def homogeneousMap (φ : G ⟶ K) : homogeneousEG G ⟶ homogeneousEG K where
  app n := ↾fun a i => φ.app n (a i)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    exact congrArg (fun h : G.obj n ⟶ K.obj m => h (a (f.unop.toOrderHom i))) (φ.naturality f)

/-- Diagonal right multiplication acts equivariantly under this original total-space map. -/
theorem homogeneousMap_right (φ : G ⟶ K) (n : SimplexCategoryᵒᵖ)
    (a : Fin (n.unop.len + 1) → G.obj n) (g : G.obj n) (i : Fin (n.unop.len + 1)) :
    ((homogeneousMap φ).app n (fun j => a j * g)) i =
      ((homogeneousMap φ).app n a) i * φ.app n g := (φ.app n).hom.map_mul _ _

/-- The canonical identity tuple vertex of the actual homogeneous total space. -/
def homogeneousUnitVertex (G : SimplicialObject GrpCat.{u}) : (homogeneousEG G) _⦋0⦌ :=
  fun _ => (1 : G.obj (op ⦋0⦌))

/-- The total-space map has a genuine simplicial homotopy inverse. These total-space
homotopies need no equivariance assumption and make no assertion about the orbit spaces. -/
theorem homogeneousMap_has_homotopy_inverse (φ : G ⟶ K) :
    ∃ r : homogeneousEG K ⟶ homogeneousEG G,
      Nonempty (SSet.Homotopy (homogeneousMap φ ≫ r) (𝟙 (homogeneousEG G))) ∧
        Nonempty (SSet.Homotopy (r ≫ homogeneousMap φ) (𝟙 (homogeneousEG K))) := by
  refine ⟨SSet.const (homogeneousUnitVertex G), ⟨homogeneousContraction G⟩, ?_⟩
  have hu : (homogeneousMap φ).app (op ⦋0⦌) (homogeneousUnitVertex G) = homogeneousUnitVertex K :=
    funext fun _ => (φ.app (op ⦋0⦌)).hom.map_one
  rw [SSet.const_comp, hu]
  exact ⟨homogeneousContraction K⟩

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual full PL-to-TOP homogeneous map commutes with quotienting by the same
original PL group. On each side the same coordinates and their common right multiplier are used. -/
theorem homogeneousPLFamilyOrbitInclusion_total_square :
    homogeneousMap (plSimplicialInclusion F) ≫
      homogeneousOrbitProjection (simplicial F) (fun n => simplexPLSubgroup F n.unop)
        (fun f _ h => simplexPullback_mem_plSubgroup F f.unop h) =
      homogeneousOrbitProjection (plSimplicial F) (fun _ => ⊤) (fun _ _ _ => trivial) ≫
        homogeneousPLFamilyOrbitInclusion F := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

end Smoothability.TopologicalHomeomorphismFamily
