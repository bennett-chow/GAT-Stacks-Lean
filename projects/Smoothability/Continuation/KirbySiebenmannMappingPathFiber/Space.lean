import Continuation.KirbySiebenmannMappingPathFiber.Paths

/-! The genuine mapping-path fiber over an original vertex, using the interval exponential. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory MonoidalCategory Limits SSet
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u
variable {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)

/-- The original strict fiber over b, on its equalizer carrier. -/
abbrev strictFiber := equalizer p (SSet.const b)

/-- The mapping-path fiber consists of x in E and a path in B from p(x) to b.
Both endpoint conditions use actual morphisms from the native interval exponential. -/
abbrev mappingPathFiber := pullback (lift p (SSet.const b)) (lift (pathStart B) (pathEnd B))

/-- Projection to the original point of the domain. -/
def point : mappingPathFiber p b ⟶ E := pullback.fst _ _

/-- The original parameterized path from the projected domain point to b. -/
def track : mappingPathFiber p b ⊗ Δ[1] ⟶ B := pathFamily (pullback.snd _ _)

theorem start_track : ι₀ ≫ track p b = point p b ≫ p := by
  have h := congrArg (· ≫ fst B B) (pullback.condition (f := lift p (SSet.const b))
    (g := lift (pathStart B) (pathEnd B)))
  simpa only [track, point, start_pathFamily, Category.assoc, lift_fst] using h.symm

theorem end_track : ι₁ ≫ track p b = SSet.const b := by
  have h := congrArg (· ≫ snd B B) (pullback.condition (f := lift p (SSet.const b))
    (g := lift (pathStart B) (pathEnd B)))
  simpa only [track, end_pathFamily, Category.assoc, lift_snd, SSet.comp_const] using h.symm

/-- Package any actual family of domain points and paths satisfying both endpoint laws. -/
def liftPath {A : SSet.{u}} (x : A ⟶ E) (w : A ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ w = x ≫ p) (h₁ : ι₁ ≫ w = SSet.const b) : A ⟶ mappingPathFiber p b :=
  pullback.lift x (pathMap w) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, ← start_pathFamily, pathFamily_map, h₀]
    · simp only [Category.assoc, lift_snd, ← end_pathFamily, pathFamily_map, h₁, SSet.comp_const])

theorem liftPath_point {A : SSet.{u}} (x : A ⟶ E) (w : A ⊗ Δ[1] ⟶ B) (h₀ h₁) :
    liftPath p b x w h₀ h₁ ≫ point p b = x := pullback.lift_fst _ _ _

theorem liftPath_track {A : SSet.{u}} (x : A ⟶ E) (w : A ⊗ Δ[1] ⟶ B) (h₀ h₁) :
    (liftPath p b x w h₀ h₁ ▷ Δ[1]) ≫ track p b = w := by
  rw [track, ← pathFamily_pre]
  change pathFamily (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
  rw [pullback.lift_snd, pathFamily_map]

/-- Universal equality test using the actual point and its whole native simplicial path. -/
theorem hom_ext {A : SSet.{u}} {f g : A ⟶ mappingPathFiber p b}
    (hp : f ≫ point p b = g ≫ point p b)
    (ht : f ▷ Δ[1] ≫ track p b = g ▷ Δ[1] ≫ track p b) : f = g := by
  apply pullback.hom_ext hp
  change f ▷ Δ[1] ≫ pathFamily _ = g ▷ Δ[1] ≫ pathFamily _ at ht
  rw [← pathFamily_pre, ← pathFamily_pre] at ht
  exact (pathMap_family _).symm.trans ((congrArg pathMap ht).trans (pathMap_family _))

end Smoothability.SimplicialPathFiber
