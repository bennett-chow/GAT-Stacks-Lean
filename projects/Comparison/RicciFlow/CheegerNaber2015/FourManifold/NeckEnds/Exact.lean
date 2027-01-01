/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Transfer
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Pinched

/-! The exact model annulus, original target and scale-by-scale C¹ norm of a pinched neck. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ

/-- Sum of the two supremum norms in (8.40), using whole bilinear operator coefficients
and their full derivative on the open lifted annulus between s/2 and 2s. -/
def dyadicCartesianMetricError (G : V → Forms) (s : ℝ) : ℝ :=
  let U := {x : V | ‖x‖ ∈ Ioo (s/2) (2*s)}
  sSup ((fun x => ‖G x - cartesianFlatMetric‖) '' U) + s * sSup ((fun x => ‖fderiv ℝ G x‖) '' U)

private theorem dyadicCartesianMetricError_le (G : V → Forms) {a b s τ : ℝ}
    (hs : 0 < s) (hτ : 0 ≤ τ) (hl : a ≤ s / 2) (hr : 2 * s ≤ b)
    (h : ∀ x : V, ‖x‖ ∈ Ioo a b →
      ‖G x - cartesianFlatMetric‖ + 2 * ‖x‖ * ‖fderiv ℝ G x‖ ≤ τ) :
    dyadicCartesianMetricError G s ≤ 2 * τ := by
  let U := {x : V | ‖x‖ ∈ Ioo (s/2) (2*s)}
  have hb (x : V) (hx : x ∈ U) := h x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩
  have hv : sSup ((fun x => ‖G x-cartesianFlatMetric‖) '' U) ≤ τ := by
    apply Real.sSup_le _ hτ
    rintro _ ⟨x,hx,rfl⟩
    linarith [hb x hx,mul_nonneg (norm_nonneg x) (norm_nonneg (fderiv ℝ G x))]
  have hd : sSup ((fun x => ‖fderiv ℝ G x‖) '' U) ≤ τ/s := by
    apply Real.sSup_le _ (div_nonneg hτ hs.le)
    rintro _ ⟨x,hx,rfl⟩
    apply (le_div_iff₀ hs).mpr
    have hxs : s ≤ 2*‖x‖ := by linarith [hx.1]
    linarith [hb x hx,mul_le_mul_of_nonneg_right hxs (norm_nonneg (fderiv ℝ G x)),
      norm_nonneg (G x-cartesianFlatMetric)]
  have hD := mul_le_mul_of_nonneg_left hd hs.le
  rw [mul_div_cancel₀ _ hs.ne'] at hD
  change _ + s*sSup ((fun x => ‖fderiv ℝ G x‖) '' U) ≤ _
  linarith

/-- A single broad pinching window gives the exact model and target boundary conventions
and the supremum estimate of Lemma 8.39. The constants precede the manifold, radius
indices and number of shells. -/
theorem exists_exact_C1_quotient_neck_of_pinched_dyadic_interval {v ε : ℝ} (hv : 0 < v)
    (hε : 0 < ε) : ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ q ∈ riemannianBallOf g p 1, ∀ α N : ℕ, dyadicRadius α ≤ t →
      logVolumeRatio g 1 q (L * dyadicRadius α) -
        logVolumeRatio g 1 q (dyadicRadius (α + N) / L) ≤ η →
      ∃ (Q : RoundSphereQuotient.{0, 0} V 3)
        (E : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
        let a := dyadicRadius (α+N)/2
        let b := 2*dyadicRadius α
        let ρ := fun z : positiveRadius × Q.Q => z.1.val
        let d := fun y : M => (riemannianEDistOf g y q).toReal
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4 ∧
        E.source = ρ ⁻¹' Ioo a b ∧ d ⁻¹' Ioo a b ⊆ E.target ∧
        E.target ⊆ d ⁻¹' Ioo ((1-ε)*a) ((1+ε)*b) ∧
        ∀ i : Fin (N + 1), dyadicCartesianMetricError
          (pullbackMetricCoefficients g (E ∘ roundShellCover Q)) (dyadicRadius (α+i)) < ε := by
  obtain ⟨K,hK,hwarp⟩ := exists_exact_end_reparameterization
  let s := min ε 1 / (8*(K+1))
  have hden : 0 < 8*(K+1) := by linarith
  have hs : 0 < s := div_pos (lt_min hε zero_lt_one) hden
  have heq : s*(8*(K+1)) = min ε 1 := div_mul_cancel₀ _ hden.ne'
  have heps := heq.le.trans (min_le_left ..)
  have hone := heq.le.trans (min_le_right ..)
  obtain ⟨L,η,t,w,hL,hη,ht,hw,hw',hw'',hneck⟩ := exists_C1_neck_on_pinched_dyadic_interval hv hs
  have hk : s+K*w ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hw' (show 0 ≤ K by linarith),
      mul_pos (zero_lt_one.trans_le hK) hs]
  have he : 2*(K*(s+w)) < ε := by
    linarith [mul_le_mul_of_nonneg_left hw' (show 0 ≤ K by linarith),
      mul_pos (zero_lt_one.trans_le hK) hs]
  have hsmall : 4*w ≤ ε := by linarith [mul_le_mul_of_nonneg_right hK hs.le]
  refine ⟨L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol q hq α N hα hpin
  obtain ⟨Q,P,hord,hS,hin,hout,hmetric⟩ := hneck M g hg hRic p hvol q hq α N hα hpin
  let a := dyadicRadius (α+N)/2
  let b := 2*dyadicRadius α
  let ρ := fun z : positiveRadius × Q.Q => z.1.val
  let d := fun y : M => (riemannianEDistOf g y q).toReal
  have ha : 0 < a := half_pos (dyadicRadius_pos _)
  have hb : 4*a ≤ b := by dsimp [a,b]; linarith [dyadicRadius_antitone (Nat.le_add_right α N)]
  have hlo : (1-2*w)*a = (1/2-w)*dyadicRadius (α+N) := by dsimp [a]; ring
  have hhi : (1+w/2)*b = (2+w)*dyadicRadius α := by dsimp [b]; ring
  obtain ⟨E,hE,hT,hend⟩ := hwarp M g Q P a b w s ha hb hw.le hw'' hs.le hk
    (by simpa only [hlo,hhi] using hS) (fun y hy =>
      (hmetric y (hlo ▸ hy.1) (hhi ▸ hy.2)).le)
  refine ⟨Q,E,hord,hE,?_,?_,?_⟩
  · rw [hT]
    simpa only [a,b,one_div,div_eq_inv_mul,mul_one] using hin
  · rw [hT]
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := hout hy
    change (1-ε)*a < d y ∧ d y < (1+ε)*b
    have hA := mul_le_mul_of_nonneg_right hsmall (dyadicRadius_pos (α+N)).le
    have hB := mul_le_mul_of_nonneg_right (show w ≤ ε by linarith) (dyadicRadius_pos α).le
    dsimp only [a,b]
    constructor <;> linarith
  · intro i
    apply lt_of_le_of_lt _ he
    apply dyadicCartesianMetricError_le _ (dyadicRadius_pos _) (by positivity) _ _ hend
    · dsimp only [a]
      gcongr
      exact dyadicRadius_antitone (show α+i ≤ α+N by omega)
    · dsimp only [b]
      gcongr
      exact dyadicRadius_antitone (Nat.le_add_right α i)

end DifferentialGeometry.FourManifold
