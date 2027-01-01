import DifferentialGeometry.Analysis.Convex.PiecewiseAffine
import DifferentialGeometry.Analysis.Convex.PolyhedralSimplex
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isLocallyPiecewiseAffineOn_of_affine_on_locally_finite_faces
    (K : Geometry.SimplicialComplex ℝ E)
    (hlocal : LocallyFinite (fun s : K.faces =>
      ((↑) : K.space → E) ⁻¹' convexHull ℝ (s.val : Set E))) {f : E → F}
    (hf : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, Set.EqOn f a (convexHull ℝ (s : Set E))) :
    IsLocallyPiecewiseAffineOn f K.space := by
  classical
  choose a ha using fun s : K.faces => hf s s.prop
  let A (s : K.faces) : E →ᴬ[ℝ] F := ⟨a s, (a s).continuous_of_finiteDimensional⟩
  apply IsLocallyPiecewiseAffineOn.of_locally_finite_polyhedral_cover
    (fun s : K.faces => convexHull ℝ (s.val : Set E)) A
    (fun s => isConvexPolyhedron_convexHull_of_affineIndependent (K.indep s.prop))
    ?_ hlocal (fun s _ hx => ha s hx.2)
  intro x hx
  obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩

theorem isLocallyPiecewiseAffineOn_of_affine_on_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hf : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, Set.EqOn f a (convexHull ℝ (s : Set E))) :
    IsLocallyPiecewiseAffineOn f K.space :=
  isLocallyPiecewiseAffineOn_of_affine_on_locally_finite_faces K (locallyFinite_of_finite _) hf

end DifferentialGeometry.Topology.SimplicialComplex
