/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Comparable
import RicciFlow.CheegerNaber2015.FourManifold.TangentUniqueness.ScaleComparison

/-! Observations on arbitrarily large balls of the original metric blowdown. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem HasRoundQuotientApproximation.toScaleObservation
    {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {p : M}
    {Q : RoundSphereQuotient.{0, 0} V 3} {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (h : HasRoundQuotientApproximation
      (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) (hg.scaleMetric _ _) p Q 2 ε) :
    letI := roundObservationMetric g
    HasQuotientScaleObservation p ⟨s,hs⟩ Q 2 (3*ε) := by
  let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let := deckFintype Q
  let := roundObservationMetric g
  let a : Ioi (0 : ℝ) := ⟨s⁻¹,inv_pos.mpr hs⟩
  let f := RescaledSpace.equiv a M
  have hd (u v : M) : dist (f u) (f v) = 1*@dist M (roundObservationMetric G).toDist u v := by
    change s⁻¹*(riemannianEDistOf g u v).toReal = 1*(riemannianEDistOf G u v).toReal
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le),one_mul]
  let C := h.toTwoBallCorrespondence hε
  let F := @BallCorrespondence.mapSimilarities M _ (RescaledSpace a M) _ (roundObservationMetric G)
    _ _ _ _ _ (f p) (orbitProjection Q.ρ.range 0) _ _ 1 C f (Equiv.refl _) zero_lt_one hd
    (fun u v => (one_mul _).symm) rfl rfl
  exact ⟨F.weaken (by norm_num) (by simp)⟩

/-- Two-ball markings at all sufficiently large physical scales give arbitrarily accurate
pointed correspondences on each prescribed ball of the metric blowdowns. -/
theorem large_ball_observations_of_two_ball_markings {g : SmoothRiemannianMetric (𝓡 4) M}
    {hg : RiemannianMetricComplete g} {p : M} {Q : RoundSphereQuotient.{0, 0} V 3}
    (H : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s, HasRoundQuotientApproximation
      (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) (hg.scaleMetric _ _) p Q 2 ε)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    letI := roundObservationMetric g
    ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s, HasQuotientScaleObservation p ⟨s,hs⟩ Q R ε := by
  let K := R+1
  have hK : 0 < K := by dsimp [K]; linarith
  let d := ε/(3*K)
  have hd : 0 < d := div_pos hε (by positivity)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (H d hd)
  filter_upwards [eventually_ge_atTop (a/K)] with s hs
  intro hpos
  have ht := mul_pos hK hpos
  have hmark := (ha (K*s) (by simpa [mul_comm] using (div_le_iff₀ hK).mp hs) ht)
  let := roundObservationMetric g
  let := deckFintype Q
  have hobs := (hmark.toScaleObservation (hg := hg) ht hd.le).change_scale (t := ⟨s,hpos⟩)
  have hrat : K*s/s = K := mul_div_cancel_right₀ K hpos.ne'
  exact ⟨hobs.some.weaken (by change R ≤ K*s/s*2; rw [hrat]; dsimp [K]; linarith)
    (by change K*s/s*(3*d) ≤ ε; rw [hrat]; dsimp [d]; field_simp; linarith)⟩

end DifferentialGeometry.FourManifold
