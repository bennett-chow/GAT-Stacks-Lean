/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopFieldRotation

/-! # Actual curvature rotation controls the constructed unit top field -/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A genuine local unit top eigenfield has its induced derivative controlled
by the actual off-diagonal curvature derivative rotation sum. -/
theorem horizontal_unit_top_field_directional_coercive
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ : ℝ} (hδ : 0 < δ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (hu0 : ∀ j, u j x = if j = k then 1 else 0)
    (he : ∀ᶠ y in 𝓝 x, (∑ j, (u j y) ^ 2) = 1 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
            (fun j => u j y)) (V : TangentSpace I x) :
    δ * g.inner x
      (normalComplementCov g (fun y => G.normal y)
        (fun y => topCoefficientsField G.horizontal u y) x V)
      (normalComplementCov g (fun y => G.normal y)
        (fun y => topCoefficientsField G.horizontal u y) x V) ≤
    ∑ j ∈ Finset.univ.erase k,
      (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k) x V) ^ 2 /
        (μ k - μ j) := by
  classical
  have hg : ∀ j, j ≠ k → μ j < μ k := fun j hj => by
    have := hgap j hj
    linarith
  obtain ⟨hzero, hrot⟩ := horizontal_unit_top_coefficients_directional_gap
    g G.horizontal x μ k hdiag hg hdom u hu0 he V
  rw [topCoefficientsField_induced_derivative_normSq g f x hdim b G u V]
  have hs : (∑ j, (mvfderiv I (u j) x V) ^ 2) =
      ∑ j ∈ Finset.univ.erase k, (mvfderiv I (u j) x V) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hzero]
    simp
  rw [hs]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (mvfderiv I (u j) x V) ^ 2 :=
      rotation_sum_coercive _ _ _ δ fun j hj => hgap j (Finset.mem_erase.mp hj).1
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk := (Finset.mem_erase.mp hj).1
      rw [← hrot j hjk]
      field_simp [(sub_pos.mpr (hg j hjk)).ne']

/-- One constructed local unit top field satisfies the directional estimate
in every ambient tangent direction. The witness is chosen before directions. -/
theorem exists_horizontal_unit_top_field_coercive
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ : ℝ} (hδ : 0 < δ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) :
    ∃ u : Fin 3 → C^∞⟮I, M; ℝ⟯,
      topCoefficientsField G.horizontal u x = b k ∧
      (∀ j, u j x = if j = k then 1 else 0) ∧
      (∀ᶠ y in 𝓝 x,
        g.inner y (topCoefficientsField G.horizontal u y)
          (topCoefficientsField G.horizontal u y) = 1 ∧
        g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
        horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
          Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
            topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
              (fun j => u j y)) ∧
      ∀ V : TangentSpace I x,
        δ * g.inner x
          (normalComplementCov g (fun y => G.normal y)
            (fun y => topCoefficientsField G.horizontal u y) x V)
          (normalComplementCov g (fun y => G.normal y)
            (fun y => topCoefficientsField G.horizontal u y) x V) ≤
        ∑ j ∈ Finset.univ.erase k,
          (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k) x V) ^ 2 /
            (μ k - μ j) := by
  have hg : ∀ j, j ≠ k → μ j < μ k := fun j hj => by
    have := hgap j hj
    linarith
  obtain ⟨u, hn0, hu0, hue⟩ := exists_horizontal_unit_top_field g f x b G μ k hdiag hg hdom
  have he : ∀ᶠ y in 𝓝 x, (∑ j, (u j y) ^ 2) = 1 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
            (fun j => u j y) := by
    filter_upwards [hue, G.orthonormal_germ] with y hy hON
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y hON.2.2).symm.trans hy.1,
      hy.2.2⟩
  exact ⟨u, hn0, hu0, hue, fun V =>
    horizontal_unit_top_field_directional_coercive g f hdim x b G μ k hδ
      hdiag hgap hdom u hu0 he V⟩

end RicciFlow.VolumeDichotomy
