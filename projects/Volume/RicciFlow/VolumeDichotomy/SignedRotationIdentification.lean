/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopFieldCoercivity
import RicciFlow.VolumeDichotomy.SignedNormalFrame

/-! # Identification of the four-direction rotation with the induced top-line derivative -/

noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- For any smooth local unit top representative in the ordered gauge, the rotation
appearing in the reaction rows is exactly the weighted sum of the actual induced
covariant derivatives in all four directions, as in the manuscript definition of K. -/
theorem signed_rotation_eq_induced_top_field_energy
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    (x : M) (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hd : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hg : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (hu : ∀ j, u j x = if j = k then 1 else 0)
    (he : ∀ᶠ y in 𝓝 x, g.inner y (topCoefficientsField G.horizontal u y)
      (topCoefficientsField G.horizontal u y) = 1 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) • (fun j => u j y)) :
    let e := signedDifferentiationFrame g hdim x
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let n := topCoefficientsField G.horizontal u
    (∑ i, ∑ j ∈ Finset.univ.erase k, (mvfderiv I (fun y => A y j k) x (e i x))^2 / (μ k-μ j)) =
      ∑ i, ∑ j ∈ Finset.univ.erase k, (μ k-μ j) *
        (g.inner x (normalComplementCov g (fun y => G.normal y) (fun y => n y) x (e i x))
          (G.horizontal j x))^2 := by
  intro e A n
  have he' : ∀ᶠ y in 𝓝 x, (∑ j, (u j y)^2) = 1 ∧ A y *ᵥ (fun j => u j y) =
      Matrix.trace (A y * topLineProjection (A y)) • (fun j => u j y) := by
    filter_upwards [he,G.orthonormal_germ] with y hy hON
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y hON.2.2).symm.trans hy.1,hy.2⟩
  apply Finset.sum_congr rfl
  intro i _
  have h := horizontal_unit_top_coefficients_directional_gap
    g G.horizontal x μ k hd hg hdom u hu he' (e i x)
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Finset.ne_of_mem_erase hj
  rw [topCoefficientsField_induced_derivative_inner g f x b G u (e i x) j]
  change (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k) x (e i x))^2 /
    (μ k-μ j) = _
  rw [← h.2 j hjk]
  field_simp [(sub_pos.mpr (hg j hjk)).ne']

end RicciFlow.VolumeDichotomy
