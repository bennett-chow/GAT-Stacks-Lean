/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopFieldRadialCoercivity
import RicciFlow.VolumeDichotomy.SignedNormalFrame

/-! # Four-direction ambient coercivity of the actual axial field -/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Summing over the signed orthonormal four-frame gives the manuscript
rotation bound for the same produced local unit top eigenfield. -/
theorem exists_signed_axial_four_frame_coercive
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hF : 11 ≤ f x) (hS : metricScalarAt g x ≤ 5)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (frame : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (frame i) (frame j) = if i = j then 1 else 0)
    (hnrm : frame 0 = potentialUnitNormal g f x)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R) :
    ∃ u : Fin 3 → C^∞⟮I, M; ℝ⟯,
      topCoefficientsField G.horizontal u x = b k ∧
      (∀ᶠ y in 𝓝 x,
        g.inner y (topCoefficientsField G.horizontal u y)
          (topCoefficientsField G.horizontal u y) = 1 ∧
        g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
        horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
          Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
            topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
              (fun j => u j y)) ∧
      let e := signedDifferentiationFrame g hdim x
      δ * (∑ i, g.inner x
        (metricCov g (fun y => topCoefficientsField G.horizontal u y) x (e i x))
        (metricCov g (fun y => topCoefficientsField G.horizontal u y) x (e i x))) -
      4*δ*(4*(1/2+4*R)*signedBandError (f x)) ^ 2 ≤
      ∑ i, ∑ j ∈ Finset.univ.erase k,
        (mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y j k)
          x (e i x)) ^ 2 / (μ k - μ j) := by
  obtain ⟨u, hn0, hue, hdir⟩ := exists_horizontal_unit_top_field_ambient_coercive
    hn hdim x hF hS b G frame hON hnrm μ k hδ hR hdiag hgap hdom hRm
  refine ⟨u, hn0, hue, ?_⟩
  intro e
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun i _ => hdir (e i x) (by
      simpa only [ite_true] using signedDifferentiationFrame_orthonormal g hdim x i i))
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [← Finset.mul_sum] at hs
  nlinarith

end RicciFlow.VolumeDichotomy
