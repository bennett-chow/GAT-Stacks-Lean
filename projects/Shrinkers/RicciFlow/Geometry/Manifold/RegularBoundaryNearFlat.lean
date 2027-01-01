/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundaryVolume
import RicciFlow.Analysis.Calculus.Inverse.IdentityScalarFlattening

/-! # Almost isometric flattening of actual C1 regular domains -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Geometry.Manifold

/-- At every C1 regular frontier point, a common neighborhood is carried to a
linear half-space with arbitrarily small metric distortion in both directions.
The defining linear functional is nonzero and the actual frontier maps into
its kernel. No smooth signed distance or positive reach is assumed. -/
theorem HasRegularBoundary.exists_almost_isometric_flattening {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier S)
    {K : ℝ≥0} (hK : 1 < K) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (V : Set (EuclideanSpace ℝ (Fin n))),
      L ≠ 0 ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      LipschitzOnWith K e V ∧ LipschitzOnWith K e.symm (e '' V) ∧
      (∀ y ∈ V, y ∈ S ↔ L (e y) < 0) ∧
      (∀ y ∈ frontier S ∩ V, L (e y) = 0) := by
  obtain ⟨U, f, hU, hxU, hf, _, hdf, hside⟩ := hS x hx
  have hfc : ContDiffOn ℝ 1 f U := contMDiffOn_iff_contDiffOn.mp hf
  have hdf' : fderiv ℝ f x ≠ 0 := by
    intro hz
    apply hdf
    rw [mfderiv_eq_fderiv, hz]
    simp
  obtain ⟨e, hxe, heU, he, hei, hd, heq⟩ :=
    RicciFlow.Analysis.exists_identity_derivative_scalar_flattening hfc hU hxU hdf'
  obtain ⟨V, hV, hxV, hVe, hLip, hLipi⟩ :=
    RicciFlow.Analysis.exists_common_neighborhood_almost_isometric e hxe he hei hd hK
  refine ⟨e, fderiv ℝ f x, V, hdf', hV, hxV, hVe, he, hei, hLip, hLipi, ?_, ?_⟩
  · intro y hy
    rw [heq]
    exact hside y (heU (hVe hy))
  · intro y hy
    rw [heq]
    exact definingFunction_eq_zero_on_frontier hU hfc.continuousOn hside hy.1
      (heU (hVe hy.2))

end RicciFlow.Geometry.Manifold
