/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.ModelLimit
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.PinchedLimits
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse

import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.TipVolume
import RicciFlow.CheegerNaber2015.FourManifold.VolumeGap.LogLimit

/-! Finite spherical quotient models on original pinched four-dimensional Bishop–Gromov windows. -/
noncomputable section
open Manifold Filter Set Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)

private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A finite list of round spherical quotients depends only on the original unit-volume
lower bound. At every sufficiently small scale satisfying a fixed broad-window volume
pinching condition, the actual rescaled closed R-ball admits a based ε-approximation
to a listed Euclidean quotient and has compact GH distance less than ε to that ball.
Its logarithmic volume ratio approximates the log of the order of that very same group. -/
theorem exists_finite_measured_quotient_approximations {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} E 3),
      (∀ Q ∈ models,
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∀ k : ℝ, 0 ≤ k → ∀ R : ℝ≥0, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ (s : ℝ) (hs : 0 < s), s ≤ t →
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x (s/L) ≤ η →
      ∃ Q ∈ models, HasRoundQuotientApproximation
        (scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g) (hg.scaleMetric _ _) x Q R ε ∧
          |logVolumeRatio g k x s - Real.log (Nat.card Q.Γ)| < ε := by
  classical
  let v' := Real.exp (-6) / 4^4 * v
  have hv' : 0 < v' := by dsimp [v']; positivity
  obtain ⟨models,hm,hcov⟩ := exists_catalogued_orbit_limit hv'
  refine ⟨models,hm,?_⟩
  intro k hk R hR ε hε
  by_contra! hbad
  let L (i : ℕ) := (i : ℝ) + 1
  let d (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hL i : 1 ≤ L i := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd₁ i : d i ≤ 1 := by
    dsimp [d]; rw [div_le_one (by positivity)]; exact hL i
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hL' : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose M top ch sm sep sepT sig conn g hg hRic p hvol x hx s hs hsd hpin hfail using
    fun i => hbad (L i) (d i) (d i) (hL i) (hd i) (hd i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace E (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 4) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let G i := scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
  have hG i : RiemannianMetricComplete (G i) := (hg i).scaleMetric _ _
  have hs₁ i : s i ≤ 1 := (hsd i).trans (hd₁ i)
  have hs₀ : Tendsto s atTop (𝓝 0) := squeeze_zero (fun i => (hs i).le) hsd hd₀
  have hl i := ricciBoundedBelow_of_metricRicci_norm_le _ 3 (hRic i)
  obtain ⟨φ, Z, mZ, cZ, hφ, H⟩ := exists_conical_blowup_of_pinched_volume_windows
    M g hg hl x hs hs₁ hs₀ hL' hd₀ hpin
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
  have hGric i z : Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤ s i^2*3 := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg (s i))
  have hVG i : ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 4) (M i) (G i)
      (riemannianBallOf (G i) (x i) 1) := by
    have hvi := (ENNReal.ofReal_le_ofReal (hvol i)).trans ENNReal.ofReal_toReal_le
    have hvG := rescaled_volume_ball_lower_of_moving_center (g i) (hg i) (p i)
      hvi (by simpa using hl i) (hx i) (hs i) zero_lt_one (by linarith [hs₁ i])
    norm_num [v', G, movingCenterVolumeConstant] at hvG ⊢
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-6) / 256)]
  have hκ : Tendsto (fun i => s i ^ 2 * 3) atTop (𝓝 0) := by simpa using (hs₀.pow 2).mul_const 3
  obtain ⟨D,hD,hlim⟩ := hcov (fun i => M (φ i)) (fun i => G (φ i)) (fun i => hG _)
    (fun i => x (φ i)) (hκ.comp hφ.tendsto_atTop) (.of_forall (fun i => hGric _))
    (.of_forall (fun i => hVG _)) H
  let := deckFintype D
  have hlower (d : ℝ) (hd : 0 < d) : ∀ᶠ i in atTop,
      RicciBoundedBelow (G (φ i)) ((4 - 1 : ℕ) * (-d)) := by
    filter_upwards [(hκ.comp hφ.tendsto_atTop).eventually_lt_const (by positivity : 0 < 3*d)]
      with i hi
    have ha := ricciBoundedBelow_of_metricRicci_norm_le (G (φ i)) (3*d)
      (fun z => (hGric _ z).trans hi.le)
    convert ha using 1
    norm_num
  have hdens := tendsto_volume_at_flat_orbit_tip D.ρ.range (round_action_range_free D)
    (fun i => M (φ i)) (fun i => G (φ i)) (fun i => hG _) (fun i => x (φ i)) hlower hlim
  have hlog := tendsto_logVolumeRatio_of_blowup_volume (fun i => M (φ i)) (fun i => g (φ i))
    (fun i => x (φ i)) hk (fun i => hs _) (hs₀.comp hφ.tendsto_atTop) Fintype.card_pos hdens
  have horder : Nat.card D.Γ = Fintype.card D.ρ.range :=
    (round_action_card_range D).trans Nat.card_eq_fintype_card
  rw [← horder] at hlog
  have hevent := eventually_roundQuotientApproximation (fun i => M (φ i)) (fun i => G (φ i))
    (fun i => hG _) (fun i => x (φ i)) D hR hε hlim
  obtain ⟨i,hi,hi'⟩ := (hevent.and (Metric.tendsto_nhds.mp hlog ε hε)).exists
  exact (not_lt_of_ge (hfail (φ i) D hD hi)) (by simpa only [Real.dist_eq] using hi')

end DifferentialGeometry.FourManifold
