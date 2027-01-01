import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport

/-! Descend an orthogonal conjugation to the entire based Euclidean orbit spaces. -/
noncomputable section
open Set Metric Function Manifold
open scoped Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "O" => V ≃ₗᵢ[ℝ] V

/-- Actual conjugacy in the orthogonal group induces a based isometry on metric quotients.
The action may have fixed points. -/
theorem exists_orbit_isometry_of_orthogonal_conjugation (G H : Subgroup O) [Fintype G]
    [Fintype H] (A : O) (h : G.map (MulAut.conj A).toMonoidHom = H) :
    ∃ F : euclideanOrbitSpace G ≃ᵢ euclideanOrbitSpace H,
      ∀ x, F (orbitProjection G x) = orbitProjection H (A x) := by
  have conj (t : O) (w : V) : (MulAut.conj A t) (A w) = A (t w) := by
    change A (t (A.symm (A w))) = A (t w)
    rw [A.symm_apply_apply]
  have hd (x y : V) : dist (orbitProjection H (A x)) (orbitProjection H (A y)) =
      dist (orbitProjection G x) (orbitProjection G y) := by
    apply le_antisymm
    · obtain ⟨t,ht⟩ := exists_dist_orbitProjection_eq G x y
      let s : H := ⟨MulAut.conj A t.val,h ▸ ⟨t.val,t.property,rfl⟩⟩
      rw [ht,← orbitProjection_map H s (A y)]
      exact (dist_orbitProjection_le H _ _).trans_eq
        ((congrArg (dist (A x)) (conj t.val y)).trans (A.dist_map x (t.val y)))
    · obtain ⟨s,hs⟩ := exists_dist_orbitProjection_eq H (A x) (A y)
      obtain ⟨t,ht,he⟩ := (show s.val ∈ G.map (MulAut.conj A).toMonoidHom from h ▸ s.property)
      rw [hs,← orbitProjection_map G ⟨t,ht⟩ y]
      refine (dist_orbitProjection_le G x (t y)).trans_eq ?_
      rw [← A.dist_map x (t y),← conj t y]
      exact congrArg (fun T : O => dist (A x) (T (A y))) he
  let f (z : euclideanOrbitSpace G) :=
    orbitProjection H (A (orbitProjection_surjective G z).choose)
  have hf (x : V) : f (orbitProjection G x) = orbitProjection H (A x) := by
    apply dist_eq_zero.mp
    dsimp only [f]
    rw [hd,(orbitProjection_surjective G _).choose_spec,dist_self]
  have hi : Isometry f := Isometry.of_dist_eq (fun x y => by
    obtain ⟨x,rfl⟩ := orbitProjection_surjective G x
    obtain ⟨y,rfl⟩ := orbitProjection_surjective G y
    rw [hf,hf,hd])
  have hsur : Surjective f := by
    intro y
    obtain ⟨w,rfl⟩ := orbitProjection_surjective H y
    exact ⟨orbitProjection G (A.symm w),(hf _).trans (congrArg _ (A.apply_symm_apply w))⟩
  let F : euclideanOrbitSpace G ≃ᵢ euclideanOrbitSpace H :=
    ⟨Equiv.ofBijective f ⟨hi.injective,hsur⟩,hi⟩
  exact ⟨F,hf⟩

end DifferentialGeometry.FourManifold
