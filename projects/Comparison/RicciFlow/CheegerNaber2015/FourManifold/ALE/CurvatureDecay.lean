/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.CurvatureCriterion
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Stable

/-! Intrinsic curvature on the original Ricci-flat end is o(distance⁻²). -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [T2Space (TangentBundle (𝓡 4) M)] in
private theorem native_scaled_correspondence {g : SmoothRiemannianMetric (𝓡 4) M}
    {Q : RoundSphereQuotient.{0, 0} V 3} {s R ε : ℝ} (hs : 0 < s) {p : M}
    (H : letI := roundObservationMetric g
         HasQuotientScaleObservation p ⟨s, hs⟩ Q R ε) :
    let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
    letI := roundObservationMetric G
    letI := deckFintype Q
    Nonempty (BallCorrespondence p (orbitProjection Q.ρ.range 0) R ε) := by
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let := deckFintype Q
  let := roundObservationMetric g
  let a : Ioi (0:ℝ) := ⟨s⁻¹,inv_pos.mpr hs⟩
  let f := (RescaledSpace.equiv a M).symm
  have he (u v : RescaledSpace a M) : @dist M (roundObservationMetric G).toDist (f u) (f v) =
      1*dist u v := by
    change (riemannianEDistOf G (f u) (f v)).toReal =
      1*(s⁻¹*(riemannianEDistOf g (f u) (f v)).toReal)
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le),one_mul]
  let C := @BallCorrespondence.mapSimilarities (RescaledSpace a M) _ M _ _ _
    (roundObservationMetric G) _ _ _ p (orbitProjection Q.ρ.range 0) _ _ 1 H.some f (Equiv.refl _)
    zero_lt_one he (fun _ _ => (one_mul _).symm) rfl rfl
  let := roundObservationMetric G
  exact ⟨C.weaken (by simp) (by simp)⟩

/-- Uniform little-o curvature decay for the original complete Ricci-flat four-manifold
with Euclidean volume growth. The radius and the curvature are intrinsic. -/
theorem curvature_decays_faster_than_inverse_square (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∀ θ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : M,
      R ≤ (riemannianEDistOf g x p).toReal →
      (riemannianEDistOf g x p).toReal ^ 2 * riemannCurvatureNorm g x < θ := by
  obtain ⟨Q,_,H⟩ := exists_stable_round_model_at_infinity g hg p hflat hV
  let := roundObservationMetric g
  let := deckFintype Q
  let K := 8*(Fintype.card Q.ρ.range : ℝ)+2
  have hK : 0 < K := by dsimp [K]; positivity
  intro θ hθ
  obtain ⟨ε,hε,Hε⟩ := exists_curvature_tolerance_of_quotient_ball Q (θ/K^2) (by positivity)
  have hobs := large_ball_observations_of_two_ball_markings (hg := hg) (p := p) (Q := Q)
    (fun t ht => (H (a := 1) (b := 2) zero_lt_one (by norm_num) (by norm_num) ht).mono
      (fun _ h hs => (h hs).1)) (show 0 ≤ K+5 by linarith) hε
  obtain ⟨c,hc⟩ := eventually_atTop.mp hobs
  let L := max 1 c
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨L*K,mul_pos hL hK,?_⟩
  intro x hx
  let r := (riemannianEDistOf g x p).toReal
  let s := r/K
  have hsL : L ≤ s := (le_div_iff₀ hK).mpr hx
  have hs : 0 < s := hL.trans_le hsL
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hRK : r = s*K := (div_mul_cancel₀ r hK.ne').symm
  have hd : @dist M (roundObservationMetric G).toDist x p = K := by
    change (riemannianEDistOf G x p).toReal = K
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    change s⁻¹*r = K
    rw [hRK,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have hB := native_scaled_correspondence (g := g) hs (hc s ((le_max_right ..).trans hsL) hs)
  have hzero (z : M) : metricRicciAt G z = 0 := by rw [metricRicciAt_scaleMetric,hflat]
  have hcurv := Hε M G (hg.scaleMetric _ _) p x hzero hd hB.some
  rw [riemannCurvatureNorm_scaleMetric g s⁻¹ (inv_pos.mpr hs),inv_inv,
    lt_div_iff₀ (sq_pos_of_pos hK)] at hcurv
  change r^2*riemannCurvatureNorm g x < θ
  rw [hRK]; nlinarith only [hcurv]

end DifferentialGeometry.FourManifold
