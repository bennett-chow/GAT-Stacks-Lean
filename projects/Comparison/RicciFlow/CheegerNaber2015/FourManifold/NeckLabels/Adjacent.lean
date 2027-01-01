/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Separation

/-! Adjacent dyadic original comparisons determine exactly the same marked quotient ball. -/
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

private def observationRelation {g : SmoothRiemannianMetric (𝓡 4) M}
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

/-- If successive normalized original two-balls at the same point compare to members of
one finite catalogue, the corresponding marked quotient half-balls are exactly isometric.
The common threshold precedes the manifold, center and scale. -/
theorem exists_adjacent_quotient_label_threshold
    (models : Finset (RoundSphereQuotient.{0, 0} E 3)) :
    ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
      (p : M) (s : ℝ) (hs : 0 < s) (Q D : RoundSphereQuotient E 3), Q ∈ models → D ∈ models →
      HasRoundQuotientApproximation (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
        (hg.scaleMetric _ _) p Q 2 ε →
      HasRoundQuotientApproximation (scaleMetric ((s/2)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) (hg.scaleMetric _ _) p D 2 ε →
      HasMarkedQuotientBallIsometry Q D (1/2) := by
  obtain ⟨η,hη,H⟩ := exists_finite_quotient_ball_rigidity models (1/2)
  let ε := min (1/16) (η/6)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro M _ _ _ _ _ _ g hg p s hs Q D hQ hD hfirst hsecond
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let J := scaleMetric ((s/2)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g
  let := deckFintype Q
  let := deckFintype D
  let C := observationRelation hε.le hfirst
  let F := observationRelation hε.le hsecond
  let := observationMetric G
  have hsim (u v : M) : dist u v = (1/2)*@dist M (observationMetric J).toDist u v := by
    change (riemannianEDistOf G u v).toReal = (1/2)*(riemannianEDistOf J u v).toReal
    rw [edistOf_scale,edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le), Real.sqrt_sq (inv_nonneg.mpr (half_pos hs).le)]
    field_simp
  let e := orbitDilationEquiv D.ρ.range (1/2) (by norm_num)
  let F' := @BallCorrespondence.mapSimilarities M _ M _ (observationMetric J) _
    (observationMetric G) _ _ _ p (orbitProjection D.ρ.range 0) _ _ (1/2) F (Equiv.refl M) e
    (by norm_num) hsim (dist_orbitDilationEquiv _ _ _) rfl (orbitDilationEquiv_origin ..)
  have hsmall : ε ≤ 1/16 := min_le_left ..
  have hη' : ε ≤ η/6 := min_le_right ..
  let T := C.symm.compOn F' (r := 1/2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  exact H Q hQ D hD ⟨T.weaken (by norm_num) (by linarith)⟩
end DifferentialGeometry.FourManifold
