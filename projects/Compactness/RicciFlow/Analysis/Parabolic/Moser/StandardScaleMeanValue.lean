/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.NonnegativeBallL1MeanValue
import RicciFlow.Analysis.Parabolic.Moser.ReferenceMovingMoment
import RicciFlow.Analysis.Parabolic.Moser.StandardScaleCoefficients
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization
import RicciFlow.Analysis.Parabolic.Moser.RegularizationBounds
import RicciFlow.Analysis.Parabolic.Subsolution.Damping
import RicciFlow.Analysis.Parabolic.Moser.CompactL1Absorption
import RicciFlow.Analysis.Parabolic.Moser.AbsorptionCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.NormalizedNestedIteration
import RicciFlow.Analysis.Parabolic.Moser.NormalizedCylinderGain
import RicciFlow.Analysis.Parabolic.Moser.CompactCylinderMoments
import RicciFlow.Analysis.Parabolic.Moser.DyadicCylinderCosts
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual damped-power energy in the fixed reference geometry -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The actual standard-scale mean-value estimate, conditional only on the
displayed scale-normalized smooth-test Sobolev input in addition to its actual
PDE and geometry hypotheses. The denominator is the actual reference-ball
volume, the outer integral uses the evolving volume on the original open ball,
and the constant is independent of radius, volume and metric derivatives. -/
theorem standard_scale_nonnegative_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) (o : M) {r b Λ θ Q S H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (hK : IsCompact (riemannianClosedBallOf q o (2 * r)))
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo (b - 4 * r ^ 2) b ×ˢ univ))
    (hd : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x, 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, q.inner x v v ≤ Λ * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, (g t).inner x v v ≤ Λ * q.inner x v v)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    u b o ≤ (Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
        (∫ t in (b - 4 * r ^ 2)..b, ∫ x in riemannianBallOf q o (2 * r), u t x
          ∂riemannianVolumeMeasure I M (g t)) := by
  dsimp only
  let V := (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)
  let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
    (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
  let B := max 1 ((9 / 2 : ℝ) * S)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  have hV : 0 < V := riemannian_ball_volume_pos_of_compact_enclosure q o hr (by linarith) hK
  have hT : 0 < r ^ 2 := sq_pos_of_pos hr
  have hN : 0 < r ^ 2 * V := mul_pos hT hV
  have hab : b - 4 * r ^ 2 ≤ b := by nlinarith [hT]
  have hU : IsOpen (riemannianBallOf q o (2 * r)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  have hsmall : riemannianClosedBallOf q o (3 * r / 2) ⊆ riemannianBallOf q o (2 * r) :=
    fun _ hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * r)).mpr
      (by linarith : 3 * r / 2 < 2 * r))
  have hopenclosed : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (2 * r) := by
    intro x hx
    change riemannianEDistOf q o x ≤ ENNReal.ofReal (2 * r)
    exact hx.le
  have hsmallK : IsCompact (riemannianClosedBallOf q o (3 * r / 2)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (3 * r / 2))
      (hsmall.trans hopenclosed)
  have hp := nonnegative_ball_l1_mean_value q g n hn hN hT
    (by nlinarith [hT] : b - 4 * r ^ 2 < b - r ^ 2) (by nlinarith [hT] : b - r ^ 2 < b)
    hg (zero_lt_one.trans_le hΛ) hΛ hθ hQ
    (div_nonneg (mul_nonneg hS hT.le) (Real.rpow_nonneg hV.le _)) (inv_nonneg.mpr hT.le)
    hU hsob o hr.le (by linarith : r < 3 * r / 2) hsmallK hsmall
    u du hu hdu hd hu0
    (fun t ht x hx => hlower t ht x (hsmall hx))
    (fun t ht x hx => hupper t ht x (hsmall hx))
    (fun t ht x hx => hheat t ht x (hsmall hx))
    (fun t ht x hx => hvol t ht x (hsmall hx)) b ⟨by nlinarith [hT], le_rfl⟩ o
    (by
      change riemannianEDistOf q o o ≤ ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact bot_le)
  dsimp only [parabolicMoserGain] at hp
  rw [standard_scale_energy_coefficient hr, standard_scale_sobolev_coefficient hr hV] at hp
  have hm := reference_cylinder_mass_le_moving q hab hg (zero_lt_one.trans_le hΛ)
    hsmallK hU.measurableSet hK hsmall hopenclosed
    (hu.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun t ht x _ => hu0 t ht x) (fun t ht x hx => hlower t ht x (hsmall hx))
  have hcoef : 0 ≤ Real.exp ((Q + θ) * (b - (b - 4 * r ^ 2))) * D ^ 2 * F ^ 2 :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
  have hmass := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hN.le) hcoef
  have hpre := hp.trans hmass
  have hexp : Real.exp ((Q + θ) * (b - (b - 4 * r ^ 2))) ≤
      Real.exp (4 * (Q + θ) * H₀) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hscale (add_nonneg hQ hθ)]
  have hmass0 : 0 ≤ ∫ t in (b - 4 * r ^ 2)..b,
      ∫ x in riemannianBallOf q o (2 * r), u t x ∂riemannianVolumeMeasure I M (g t) := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    exact setIntegral_nonneg hU.measurableSet (fun x _ => hu0 t ht x)
  have houter : 0 ≤ (Real.sqrt (Λ ^ Module.finrank ℝ E) *
      (∫ t in (b - 4 * r ^ 2)..b, ∫ x in riemannianBallOf q o (2 * r), u t x
        ∂riemannianVolumeMeasure I M (g t))) / (r ^ 2 * V) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hmass0) hN.le
  have hlast := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg D))
      (sq_nonneg F)) houter
  have h := hpre.trans hlast
  convert h using 1
  dsimp only [A, B, D, F, V]
  ring_nf

end RicciFlow.Analysis.Parabolic
