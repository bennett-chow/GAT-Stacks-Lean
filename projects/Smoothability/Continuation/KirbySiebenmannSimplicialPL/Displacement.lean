import Continuation.KirbySiebenmannSimplicialPL.Simplicial
import TauCeti.Geometry.Manifold.PLGroupoid.Basic

/-! The simplex family obtained by moving the origin of a globally defined PL chart change. -/
noncomputable section
open Set TauCeti Convexity
open scoped Manifold
namespace Smoothability.TopologicalHomeomorphismFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At parameter u the original map on the fiber is v ↦ h(u+v)−h(u).
The inverse uses the true inverse of h, including at every finite displacement. -/
def displacementFamily (h : E ≃ₜ E) : TopologicalHomeomorphismFamily E E := by
  let d : E × E ≃ₜ E × E :=
    { toFun := fun z => (z.1, h (z.1 + z.2) - h z.1)
      invFun := fun z => (z.1, h.symm (h z.1 + z.2) - z.1)
      left_inv := by
        rintro ⟨u, v⟩
        change (u, h.symm (h u + (h (u + v) - h u)) - u) = (u, v)
        rw [← add_sub_assoc, add_sub_cancel_left, h.symm_apply_apply, add_sub_cancel_left]
      right_inv := by
        rintro ⟨u, v⟩
        change (u, h (u + (h.symm (h u + v) - u)) - h u) = (u, v)
        rw [← add_sub_assoc, add_sub_cancel_left, h.apply_symm_apply, add_sub_cancel_left]
      continuous_toFun := continuous_fst.prodMk
        ((h.continuous.comp (continuous_fst.add continuous_snd)).sub
          (h.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        ((h.symm.continuous.comp ((h.continuous.comp continuous_fst).add continuous_snd)).sub
          continuous_fst) }
  exact ⟨d, fun _ => rfl, fun p => by change (p, h (p + 0) - h p) = _; simp⟩

private theorem isPLOn_displacement_formula {h : E → E} (hh : IsPLOn h univ)
    {a b : E × E → E} (ha : IsPLOn a univ) (hb : IsPLOn b univ) :
    IsPLOn (fun z : E × E => h (a z + z.2) - b z) univ := by
  let p := ContinuousLinearMap.fst ℝ E E
  let q := ContinuousLinearMap.snd ℝ E E
  have hadd : IsPLOn (fun z : E × E => a z + z.2) univ :=
    (isPLOn_continuousAffineMap (p + q).toContinuousAffineMap univ).comp
      (ha.prodMk (isPLOn_continuousAffineMap q.toContinuousAffineMap univ)) (mapsTo_univ _ _)
  exact (isPLOn_continuousAffineMap (p - q).toContinuousAffineMap univ).comp
    ((hh.comp hadd (mapsTo_univ _ _)).prodMk hb) (mapsTo_univ _ _)

/-- Both moving-origin formulas are jointly PL in the original parameter and fiber,
and define an element of the genuine whole-fiber subgroup. -/
theorem displacementFamily_mem_plSubgroup (h : E ≃ₜ E)
    (hf : IsPLOn h univ) (hi : IsPLOn h.symm univ) :
    displacementFamily h ∈ plSubgroup (id : E → E) := by
  have hp : IsPLOn (Prod.fst : E × E → E) univ := isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap univ
  have hh : IsPLOn (fun z : E × E => h z.1) univ := hf.comp hp (mapsTo_univ _ _)
  constructor
  · exact ⟨_, (isPLOn_displacement_formula hf hp hh).mono (subset_univ _), fun _ _ => rfl⟩
  · exact ⟨_, (isPLOn_displacement_formula hi hh hp).mono (subset_univ _), fun _ _ => rfl⟩

/-- A linear choice of moving center in ordinary barycentric coordinates gives an
actual simplex of the PL subgroup. The model homeomorphism may be nonaffine. -/
theorem simplex_displacement_mem_plSubgroup (n : SimplexCategory)
    (L : (Fin (n.len + 1) → ℝ) →L[ℝ] E) (h : E ≃ₜ E)
    (hf : IsPLOn h univ) (hi : IsPLOn h.symm univ) :
    let c : C(SimplexCategory.toTop₀.obj n, E) := ⟨fun t => L t.weights,
      L.continuous.comp (continuous_pi fun j => StdSimplex.continuous_weights_apply ℝ j)⟩
    pullback c (displacementFamily h) ∈ simplexPLSubgroup E n := by
  intro c
  exact pullback_mem_plSubgroup (f := c) (i := id)
    (j := fun t : StdSimplex ℝ (Fin (n.len + 1)) => (t.weights : Fin (n.len + 1) → ℝ))
    L (fun _ => rfl) (displacementFamily_mem_plSubgroup h hf hi)

end Smoothability.TopologicalHomeomorphismFamily
