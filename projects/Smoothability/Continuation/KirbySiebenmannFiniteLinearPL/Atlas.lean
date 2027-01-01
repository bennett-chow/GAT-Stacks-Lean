import Continuation.KirbySiebenmannFiniteLinearPL.Families
import Continuation.KirbySiebenmannFiniteLinearPL.Lift

/-! The actual full-fiber atlas map lifts through PL when its linear changes range finitely. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E ι : Type u} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : C(B, X)} {π : C(X, B)}

/-- Every overlap may have its own finite set of allowable linear transformations.
Parameter continuity makes the transformation constant along an entire singular Čech
simplex, giving a genuine lift of the original atlas map to the joint PL bar. -/
theorem existsUnique_chartCechBarMap_pl_lift_of_finite_linear
    (N : Opens X) (a : ι → TopologicalMicrobundleChart E s π) (hN : ∀ i, (a i).FillsOverBase N)
    (S : ι → ι → Set (E ≃L[ℝ] E)) (hS : ∀ i j, (S i j).Finite)
    (h : ∀ i j (y : B), y ∈ (a i).baseSet → y ∈ (a j).baseSet →
      ∃ L ∈ S i j, ∀ v : E, ((a j).chart ((a i).chart.symm (y, v))).2 = L v) :
    ∃! g : singularCechDiagonal (B := B) (fun i => (a i).baseSet) ⟶ plBar E,
      g ≫ plBarInclusion E = chartCechBarMap (B := B) N a hN := by
  apply existsUnique_plBar_lift
  intro n x i j hij
  let U := fun k => (a k).baseSet
  let z := singularCechParameter U n x
  let t₀ : SimplexCategory.toTop₀.obj n := Classical.arbitrary _
  let k (l) := (cechNerveComponent U n.len l (z t₀)).1
  let e := chartBarArrow ((chartCechBarMap (B := B) N a hN).app (op n) x) i j hij
  have hval (t : SimplexCategory.toTop₀.obj n) : ∃ L ∈ S (k i) (k j),
      ∀ v : E, e.homeomorph (t, v) = (t, L v) := by
    have hi := cech_indices_eq_at U z i t t₀
    have hj := cech_indices_eq_at U z j t t₀
    have h₁ := cechNerveBase_mem U n.len i (z t)
    have h₂ := cechNerveBase_mem U n.len j (z t)
    rw [hi] at h₁
    rw [hj] at h₂
    obtain ⟨L, hL, hv⟩ := h (k i) (k j) (cechNerveBase U n.len (z t)) h₁ h₂
    refine ⟨L, hL, fun v => ?_⟩
    have he := chartCechBarSimplex_arrow (B := B) N a hN n x i j hij t v
    refine he.trans ?_
    change (t, ((a (cechNerveComponent U n.len j (z t)).1).chart
      ((a (cechNerveComponent U n.len i (z t)).1).chart.symm
        (cechNerveBase U n.len (z t), v))).2) = (t, L v)
    rw [hi, hj]
    exact Prod.ext rfl (hv v)
  obtain ⟨L, _, hL⟩ := exists_constant_linear_of_finite e _ (hS (k i) (k j)) hval
  exact mem_plSubgroup_of_constant_linear _ e L hL

end Smoothability
