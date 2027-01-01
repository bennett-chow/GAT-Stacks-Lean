/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Conjugacy
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport

/-! Orthogonal conjugacy of spherical quotients marking the same original two-ball. -/
noncomputable section
open Metric Set Manifold
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev observationMetric (g : SmoothRiemannianMetric (𝓡 4) M) : MetricSpace M :=
  letI := Manifold.metrizableSpace (𝓡 4) M
  letI := g.toPseudoMetricSpace
  MetricSpace.ofT0PseudoMetricSpace M

private def twoBallRelation {g : SmoothRiemannianMetric (𝓡 4) M}
    {hg : RiemannianMetricComplete g} {p : M} {Q : RoundSphereQuotient.{0, 0} E 3}
    {ε : ℝ} (hε : 0 ≤ ε) (H : HasRoundQuotientApproximation g hg p Q 2 ε) :
    letI := observationMetric g
    letI := deckFintype Q
    BallCorrespondence p (orbitProjection Q.ρ.range 0) 2 (3*ε) :=
  letI := observationMetric g
  letI := deckFintype Q
  let f := H.2.choose
  let hf := H.2.choose_spec
  BallCorrespondence.ofBallMap (by norm_num) hε f hf.center hf.distortion hf.dense

/-- One tolerance for a finite family of spherical quotients. Any two of them which
give marked approximations of the same original two-ball at that tolerance have
orthogonally conjugate deck groups. -/
theorem exists_unique_marked_quotient_in_catalogue
    (models : Finset (RoundSphereQuotient.{0, 0} E 3)) : ∃ θ > (0:ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M)
      (Q D : RoundSphereQuotient E 3), Q ∈ models → D ∈ models →
      HasRoundQuotientApproximation g hg p Q 2 θ → HasRoundQuotientApproximation g hg p D 2 θ →
      ∃ U : E ≃ₗᵢ[ℝ] E, Q.ρ.range.map (MulAut.conj U).toMonoidHom = D.ρ.range := by
  obtain ⟨η,hη,H⟩ := exists_finite_quotient_ball_rigidity models 1
  let θ := min (1/4) (η/6)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have h₁ : θ ≤ 1/4 := min_le_left ..
  have h₂ : θ ≤ η/6 := min_le_right ..
  refine ⟨θ,hθ,?_⟩
  intro M _ _ _ _ _ _ g hg p Q D hQ hD hfirst hsecond
  let := deckFintype Q
  let := deckFintype D
  let := observationMetric g
  let C := twoBallRelation hθ.le hfirst
  let F := twoBallRelation hθ.le hsecond
  let T := C.symm.compOn F (r := 1) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have h := H Q hQ D hD ⟨T.weaken (by norm_num) (by linarith)⟩
  obtain ⟨U,hU,_⟩ := (h.global (by norm_num)).exists_conjugacy
  exact ⟨U,hU⟩

end DifferentialGeometry.FourManifold
