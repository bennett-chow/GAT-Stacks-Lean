/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedDistance
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RelativeMass
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.SharpMass
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ScaledMetric
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ScaledMean
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialPairs

/-! Forward and reverse approximate cone rays directly from two pinched Bishop ratios. -/
noncomputable section

open Manifold Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩


/-- On every fixed rescaled ball the original pinched sequence has nearly exact radial
pairs passing arbitrarily near every specified endpoint in both directions. A single pair
works for all test points of the smaller ball. -/
theorem exists_uniform_radial_pairs_of_pinched_window (hn : 2 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (o i) (L i * t i) -
      logVolumeRatio (g i) 1 (o i) (t i / L i) ≤ δ i) :
    letI : ∀ i, MetricSpace (M i) := fun i => (g i).metricSpaceAtScale (t i) (ht i)
    ∃ P : ∀ i, ℝ → M i → M i,
      (∀ i a, a ∈ Ioc (0 : ℝ) 1 → ∀ x, dist (o i) (P i a x) = a * dist (o i) x) ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ R > 0, ∀ τ > 0, ∀ᶠ i in atTop, ∀ z ∈ ball (o i) (a*R),
        let good := fun x : M i => ∀ y ∈ ball (o i) R,
          |quadraticContractionError dist (o i) a (P i a) y x| ≤ τ
        (∃ x, dist x z < τ ∧ good x) ∧ (∃ x, dist (P i a x) z < τ ∧ good x) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  obtain ⟨P, hP, hPr, hpush, havg⟩ := exists_radial_contractions_of_pinched_window M hn g hg hRic o
    ht htlim hL hδlim hpin
  let : ∀ i, MetricSpace (M i) := fun i => (g i).metricSpaceAtScale (t i) (ht i)
  let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
  have hd (i : ℕ) (x y : M i) : dist x y = (t i)⁻¹ * (riemannianEDistOf (g i) x y).toReal := rfl
  have hball (i : ℕ) (x : M i) (r : ℝ) : ball x r = riemannianBallOf (g i) x (t i * r) :=
    (g i).metricSpaceAtScale_ball (ht i) x r
  have hrad i a (ha : a ∈ Ioc (0 : ℝ) 1) (x : M i) :
      dist (o i) (P i a x) = a * dist (o i) x := by
    have H : (riemannianEDistOf (g i) (o i) (P i a x)).toReal =
        a * (riemannianEDistOf (g i) (o i) x).toReal := hPr i a ⟨ha.1.le, ha.2⟩ x
    rw [hd, H, hd]; ring
  refine ⟨P, hrad, ?_⟩
  intro a ha R hR τ hτ
  let ρ := min (a*R) (min τ (τ / (40*R)))
  have hρ : 0 < ρ := lt_min (mul_pos ha.1 hR) (lt_min hτ (by positivity))
  have hρa : ρ ≤ a*R := min_le_left _ _
  have haR : a*R ≤ R := mul_le_of_le_one_left hR.le ha.2
  have hρτ : ρ ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hρe : ρ * (40*R) ≤ τ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _) : ρ ≤ τ/(40*R))
  obtain ⟨κ, hκ, hmass⟩ := eventually_shifted_ball_relative_volume M (by omega) g hg hRic o ht htlim
    hR hρ (hρa.trans (haR.trans (by linarith)))
  let b := τ * κ^2 / 8
  have hb : 0 < b := by dsimp [b]; positivity
  have H := havg a ha (2*R) (by positivity) b hb
  have sharp := eventually_sharp_radial_mass M (by omega) g hg hRic o ht htlim hL hδlim hpin
    ha.1 (show 0 < 2*R by positivity) (half_pos hκ)
  filter_upwards [hmass, H, sharp] with i hmass hi hsharp
  let : SecondCountableTopology (M i) := ChartedSpace.secondCountable_of_sigmaCompact (Euc n) (M i)
  let : SigmaFinite (μ i) := riemannianVolumeMeasure_sigmaFinite (g i)
  let S := ball (o i) (2*R)
  let V := (μ i).real S
  let C := a⁻¹^n * Real.exp (((n-1 : ℕ) : ℝ) * (t i * (2*R)))
  have hV : 0 < V := by
    change 0 < (μ i).real (ball (o i) (2*R))
    rw [hball]; exact riemannianBall_volume_real_pos _ (hg i) _ (by positivity [ht i])
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ((one_le_inv₀ ha.1).mpr ha.2)) (Real.one_le_exp (by positivity [ht i]))
  have hbound := lintegral_quadraticContractionError_inv_scale (μ i)
    (riemannianBallOf (g i) (o i) (t i * (2*R))) _ _ _ (ht i) hi
  have hsmall : (∫⁻ p in S ×ˢ S, ‖quadraticContractionError dist (o i) a (P i a) p.1 p.2‖ₑ
      ∂(μ i).prod (μ i)) < ENNReal.ofReal ((τ/2) * (κ*V) * (κ/2*V)) := by
    rw [← hball] at hbound
    apply hbound.trans_lt
    have hμ : μ i S = ENNReal.ofReal V :=
      (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hV).2.ne).symm
    change ENNReal.ofReal b * (μ i S)^2 < _
    rw [hμ, ← ENNReal.ofReal_pow hV.le, ← ENNReal.ofReal_mul hb.le]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    dsimp only [b]
    nlinarith [mul_pos (mul_pos hτ (sq_pos_of_pos hκ)) (sq_pos_of_pos hV)]
  have Hp := exists_forward_reverse_radial_pairs (μ i) (o i) ha hR hρa (half_pos hτ).le hκ.le
    hC (P i a) (hP i a) (hrad i a ha) hV (by simpa only [S, hball] using hmass)
    (by
      intro e he
      simp only [hball]
      convert hpush i a ha (t i * (2*R)) e he using 2
      congr 3
      ring)
    (by simpa only [hball, C] using hsharp) hsmall
  intro z hz
  obtain ⟨⟨x, hx, _, hgood⟩, ⟨w, hw, _, hwgood⟩⟩ := Hp z hz
  have he : τ/2 + 20*R*ρ ≤ τ := by linarith
  exact ⟨⟨x, hx.trans_le hρτ, fun y hy => (hgood y hy).trans he⟩,
    ⟨w, hw.trans_le hρτ, fun y hy => (hwgood y hy).trans he⟩⟩

end DifferentialGeometry
