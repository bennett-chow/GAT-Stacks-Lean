import Continuation.KirbySiebenmannAlexanderScale.Compact
import Smoothability.Topology.TopologicalHomeomorphismSimplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! Apply genuine bounded-displacement Alexander rescaling to the simplicial parameter interval. -/
noncomputable section
open CategoryTheory MonoidalCategory SSet Opposite Convexity
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
open AlexanderScale
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def time {n : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj n) :
    C(SimplexCategory.toTop₀.obj n.unop, ℝ) :=
  ⟨fun t => (SimplexCategory.toTop₀.map e.down t).weights 1,
    (StdSimplex.continuous_weights_apply ℝ 1).comp
      (SimplexCategory.toTop₀.map e.down).hom.continuous⟩

private theorem time_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (e : Δ[1].obj n)
    (t : SimplexCategory.toTop₀.obj m.unop) :
    time (Δ[1].map f e) t = time e (SimplexCategory.toTop₀.map f.unop t) := by
  change ((SimplexCategory.toTop₀.map (f.unop ≫ e.down)) t).weights 1 = _
  rw [Functor.map_comp]
  rfl

private theorem time_const (n : SimplexCategoryᵒᵖ) (i : Fin 2)
    (t : SimplexCategory.toTop₀.obj n.unop) :
    time (stdSimplex.const 1 i n) t = (if i = 1 then 1 else 0) := by
  change (StdSimplex.map (fun _ => i) t).weights 1 = _
  rw [StdSimplex.map_const]
  simp [Finsupp.single_apply]

def hasBoundedDisplacement {n : SimplexCategoryᵒᵖ} (g : (simplicialSet F).obj n) : Prop :=
  ∃ C : ℝ, ∀ p x, ‖g.fiberHomeomorph p x - x‖ ≤ C

private def atTime {n : SimplexCategoryᵒᵖ} (g : (simplicialSet F).obj n)
    (hg : hasBoundedDisplacement g) (e : Δ[1].obj n) : (simplicialSet F).obj n :=
  pullback ((ContinuousMap.id _).prodMk (time e)) (alexanderFamily g hg.choose_spec)

/-- A simplicial family whose individual parameter simplices have uniform displacement bounds
admits a cylinder from the identity TOP family to the prescribed original map f. -/
def boundedFamilyCylinder {A : SSet.{0}} (f : A ⟶ simplicialSet F)
    (hf : ∀ n x, hasBoundedDisplacement (f.app n x)) : A ⊗ Δ[1] ⟶ simplicialSet F where
  app n := ↾fun z => atTime (f.app n z.1) (hf n z.1) z.2
  naturality := by
    intro n m θ
    apply ConcreteCategory.hom_ext
    rintro ⟨x, e⟩
    apply TopologicalHomeomorphismFamily.ext
    rintro ⟨t, v⟩
    apply Prod.ext
    · rfl
    · have ht := time_map θ e t
      have h := ConcreteCategory.congr_hom (f.naturality θ) x
      change f.app m (A.map θ x) =
        pullback (SimplexCategory.toTop₀.map θ.unop).hom (f.app n x) at h
      change scaled (fun p y => (f.app m (A.map θ x)).fiberHomeomorph p y) t
        (time (Δ[1].map θ e) t) v = scaled (fun p y => (f.app n x).fiberHomeomorph p y)
          (SimplexCategory.toTop₀.map θ.unop t) (time e (SimplexCategory.toTop₀.map θ.unop t)) v
      rw [h, ht]
      rfl

/-- At the initial endpoint every original fiber vector is fixed. -/
theorem boundedFamilyCylinder_zero {A : SSet.{0}} (f : A ⟶ simplicialSet F) (hf) :
    ι₀ ≫ boundedFamilyCylinder f hf =
      SSet.const (X := A) (Y := simplicialSet F) (1 : (simplicial F).obj (op ⦋0⦌)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨t, v⟩
  apply Prod.ext
  · rfl
  · change scaled (fun p y => (f.app n x).fiberHomeomorph p y) t
      (time (stdSimplex.const 1 0 n) t) v = v
    rw [time_const, ite_eq_right (by decide), scaled_zero]

theorem boundedFamilyCylinder_one {A : SSet.{0}} (f : A ⟶ simplicialSet F) (hf) :
    ι₁ ≫ boundedFamilyCylinder f hf = f := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨t, v⟩
  apply Prod.ext
  · exact ((f.app n x).projection (t, v)).symm
  · change scaled (fun p y => (f.app n x).fiberHomeomorph p y) t
      (time (stdSimplex.const 1 1 n) t) v = _
    rw [time_const, ite_eq_left rfl, scaled_one]
    rfl

/-- Any input simplex already equal to the identity family stays exactly the identity
throughout the whole original interval over that simplex. -/
theorem boundedFamilyCylinder_fixed {A : SSet.{0}} (f : A ⟶ simplicialSet F) (hf)
    (n : SimplexCategoryᵒᵖ) (x : A.obj n) (e : Δ[1].obj n)
    (hx : f.app n x = (1 : (simplicial F).obj n)) :
    (boundedFamilyCylinder f hf).app n (x, e) = (1 : (simplicial F).obj n) := by
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨t, v⟩
  apply Prod.ext
  · rfl
  · change scaled (fun p y => (f.app n x).fiberHomeomorph p y) t (time e t) v = v
    rw [hx]
    change v + time e t • ((time e t)⁻¹ • v - (time e t)⁻¹ • v) = v
    rw [sub_self, smul_zero, add_zero]

end Smoothability.TopologicalHomeomorphismFamily
