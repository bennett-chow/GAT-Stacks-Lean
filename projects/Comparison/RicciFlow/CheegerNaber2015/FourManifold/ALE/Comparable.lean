/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Global

/-! Stability of original marked quotient balls at any pair of comparable physical radii. -/
noncomputable section
open Metric Set Manifold
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

abbrev roundObservationMetric (g : SmoothRiemannianMetric (𝓡 4) M) : MetricSpace M :=
  letI := Manifold.metrizableSpace (𝓡 4) M
  letI := g.toPseudoMetricSpace
  MetricSpace.ofT0PseudoMetricSpace M

def HasRoundQuotientApproximation.toTwoBallCorrespondence {g : SmoothRiemannianMetric (𝓡 4) M}
    {hg : RiemannianMetricComplete g} {p : M} {Q : RoundSphereQuotient.{0, 0} E 3}
    {ε : ℝ} (hε : 0 ≤ ε) (H : HasRoundQuotientApproximation g hg p Q 2 ε) :
    letI := roundObservationMetric g
    letI := deckFintype Q
    BallCorrespondence p (orbitProjection Q.ρ.range 0) 2 (3*ε) :=
  letI := roundObservationMetric g
  letI := deckFintype Q
  let f := H.2.choose
  let hf := H.2.choose_spec
  BallCorrespondence.ofBallMap (by norm_num) hε f hf.center hf.distortion hf.dense

/-- The marked two-balls of the same original metric at any pair of radii within a
factor two determine the same spherical quotient up to based global isometry. -/
theorem exists_comparable_original_ball_threshold
    (models : Finset (RoundSphereQuotient.{0, 0} E 3)) :
    ∃ ε > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M)
      (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (Q D : RoundSphereQuotient E 3),
      Q ∈ models → D ∈ models → t ≤ 2*s → s ≤ 2*t →
      HasRoundQuotientApproximation (scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
        (hg.scaleMetric _ _) p Q 2 ε →
      HasRoundQuotientApproximation (scaleMetric (t⁻¹^2) (sq_pos_of_pos (inv_pos.mpr ht)) g)
        (hg.scaleMetric _ _) p D 2 ε → HasMarkedQuotientIsometry Q D := by
  obtain ⟨η,hη,H⟩ := exists_finite_quotient_ball_rigidity models (1/2)
  let ε := min (1/16) (η/9)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro M _ _ _ _ _ _ g hg p s t hs ht Q D hQ hD hts hst hfirst hsecond
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let J := scaleMetric (t⁻¹^2) (sq_pos_of_pos (inv_pos.mpr ht)) g
  let k := t/s
  have hk : 0 < k := div_pos ht hs
  have hk₁ : 1/2 ≤ k := (le_div_iff₀ hs).mpr (by linarith)
  have hk₂ : k ≤ 2 := (div_le_iff₀ hs).mpr hts
  let := deckFintype Q
  let := deckFintype D
  let C := hfirst.toTwoBallCorrespondence hε.le
  let F := hsecond.toTwoBallCorrespondence hε.le
  let := roundObservationMetric G
  have hsim (u v : M) : dist u v = k*@dist M (roundObservationMetric J).toDist u v := by
    change (riemannianEDistOf G u v).toReal = k*(riemannianEDistOf J u v).toReal
    rw [edistOf_scale,edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le),Real.sqrt_sq (inv_nonneg.mpr ht.le)]
    dsimp only [k]; field_simp
  let e := orbitDilationEquiv D.ρ.range k hk
  let F' := @BallCorrespondence.mapSimilarities M _ M _ (roundObservationMetric J) _
    (roundObservationMetric G) _ _ _ p (orbitProjection D.ρ.range 0) _ _ k F (Equiv.refl M) e
    hk hsim (dist_orbitDilationEquiv _ _ _) rfl (orbitDilationEquiv_origin ..)
  have he' : k*(3*ε) ≤ 2*(3*ε) := mul_le_mul_of_nonneg_right hk₂ (by positivity)
  have hsmall : ε ≤ 1/16 := min_le_left ..
  have hη' : ε ≤ η/9 := min_le_right ..
  let T := C.symm.compOn F' (r := 1/2) (by norm_num) (by linarith) (by linarith) (by linarith)
  exact (H Q hQ D hD ⟨T.weaken (by norm_num) (by linarith)⟩).global (by norm_num)

end DifferentialGeometry.FourManifold
