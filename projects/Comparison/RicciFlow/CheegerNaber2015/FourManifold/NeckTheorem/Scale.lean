/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LabelledNeck.Body
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse

/-! One-scale marked quotient, finite density accuracy, and their original dyadic scaling. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Metric.SplitCone
  DifferentialGeometry.Geometry VolumeScales
local notation "V" => Coordinates 4
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The finite, same-group, normalized approximation of Theorem 8.6 and (8.54).
The scaled comparison curvature and the dimensionless volume drop are both small. -/
def HasMeasuredFixedWindowCatalogue (v : ℝ) (models : Finset (RoundSphereQuotient.{0, 0} V 3)) :
    Prop := ∀ ε > (0:ℝ), ∃ t > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (x : M) (κ : ℝ), 0 ≤ κ → κ ≤ t →
    (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * κ) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g x 1) →
    annularVolumeDrop g κ x 1 < t → ∃ Q ∈ models,
      HasRoundQuotientApproximation g hg x Q 2 ε ∧
      |logVolumeRatio g κ x 1 - Real.log (Nat.card Q.Γ)| < ε ∧
      ∃ e, IsMarkedC1RoundShellApproximation Q g x (1 / 4) 3 ε e

/-- A corresponding model at this original good scale has its based two-ball, Bishop
density and smooth shell all marked by exactly the same quotient. -/
structure IsMeasuredDyadicModel {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ : ℝ) (x : M) (α : ℕ) (Q : RoundSphereQuotient V 3) (ε : ℝ) : Prop where
  based : HasRoundQuotientApproximation (scaleMetric ((dyadicRadius α)⁻¹^2)
    (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) (hg.scaleMetric _ _) x Q 2 ε
  density : |logVolumeRatio g δ x (dyadicRadius α) - Real.log (Nat.card Q.Γ)| < ε
  shell : HasMarkedDyadicShell g x α ε Q

theorem HasMeasuredFixedWindowCatalogue.dyadic {v : ℝ}
    {models : Finset (RoundSphereQuotient.{0, 0} V 3)}
    (H : HasMeasuredFixedWindowCatalogue (Real.exp (-6) / 4 ^ 4 * v) models) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M)
      (δ : ℝ), 0 ≤ δ → δ ≤ t →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ α : ℕ, annularVolumeDrop g δ x (dyadicRadius α) < t →
        ∃ Q ∈ models, IsMeasuredDyadicModel g hg δ x α Q ε := by
  obtain ⟨t,ht,Ht⟩ := H ε hε
  refine ⟨min 1 t,lt_min zero_lt_one ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg p δ hδ hδt hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp x hx α hd
  let s := dyadicRadius α
  have hs : 0 < s := dyadicRadius_pos _
  have hs' : s ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let κ := s^2*δ
  have hk : 0 ≤ κ := mul_nonneg (sq_nonneg s) hδ
  have hkd : κ ≤ δ := mul_le_of_le_one_left hδ (pow_le_one₀ hs.le hs')
  have hcur z : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*κ := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv]
    dsimp only [κ]; linarith [mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg s)]
  have hl := ricciBoundedBelow_of_metricRicci_norm_le g 3
    (fun z => (hRic z).trans (by linarith [hδt.trans (min_le_left ..)]))
  have hvG := rescaled_volume_ball_lower_of_moving_center g hg p hvp (by simpa using hl) hx
    hs zero_lt_one (by linarith)
  have hVG : ENNReal.ofReal (Real.exp (-6) / 4 ^ 4 * v) ≤
      riemannianVolumeMeasure (𝓡 4) M G (riemannianBallOf G x 1) := by
    norm_num [G,movingCenterVolumeConstant] at hvG ⊢
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-6) / 256)]
  have hdrop : annularVolumeDrop G κ x 1 < t :=
    (annularVolumeDrop_blowup g x (by simp) hs hδ).trans_lt (hd.trans_le (min_le_right ..))
  obtain ⟨Q,hQ,hG,hV,e,he⟩ := Ht M G (hg.scaleMetric _ _) x κ hk
    (hkd.trans (hδt.trans (min_le_right ..))) hcur hVG hdrop
  refine ⟨Q,hQ,hG,?_,e,he⟩
  have hB := logVolumeRatio_blowup g x (by simp) hs hδ 1
  change |logVolumeRatio G κ x 1 - Real.log (Nat.card Q.Γ)| < ε at hV
  rw [show logVolumeRatio G κ x 1 = logVolumeRatio g δ x s by simpa only [mul_one] using hB] at hV
  exact hV

end DifferentialGeometry.FourManifold
