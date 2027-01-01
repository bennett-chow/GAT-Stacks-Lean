/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.GoodBallCover
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.EulerBound
import Mathlib.MeasureTheory.Integral.Average

/-! # The normalized estimate (1.13) from finite-type good domains and Chern–Gauss–Bonnet -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle VolumeScales
universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Explicit remaining local geometric input: a compact domain between the two balls,
one of the prescribed topological models, and Chern–Gauss–Bonnet with bounded signed
boundary integral. No curvature energy occurs as a hypothesis. -/
def HasGoodChernDomain (k : Type u) [Field k] {n : ℕ} (models : Fin n → TopCat.{u})
    (D : ℝ) (g : SmoothRiemannianMetric I M) (p : M) : Prop :=
  ∃ U : Set M, IsCompact U ∧ riemannianBallOf g p 1 ⊆ U ∧ U ⊆ riemannianBallOf g p 2 ∧
    (∃ i, Nonempty (TopCat.of U ≃ₜ models i)) ∧ ∃ b : ℝ, |b| ≤ D ∧
    (Homology.eulerChar k (TopCat.of U) : ℝ) =
      (∫ x in U, riemannCurvatureNorm g x ^ 2 - 4 * normSq0S g x 2 (metricRicciAt g x) +
        metricScalarAt g x ^ 2 ∂riemannianVolumeMeasure I M g) / (32 * Real.pi^2) + b

/-- The normalized L² estimate on the original unrescaled unit ball, with the constant
chosen before the manifold. The remaining input concerns only its pinched good blowups. -/
theorem exists_curvature_average_bound_of_good_chern_domains (k : Type u) [Field k]
    {n : ℕ} (models : Fin n → TopCat.{u}) {v η : ℝ} (hv : 0 < v) (hη : 0 < η)
    (D : ℝ) (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
      [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M],
      Module.finrank ℝ E = 4 → ∀ (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ p : M, v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1) →
      (∀ y : M, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 3) →
      (∀ (G : SmoothRiemannianMetric I M), RiemannianMetricComplete G →
        ∀ x : M, ∀ t : ℝ, 0 < t → t ≤ dyadicRadius J ^ 2 →
        (∀ y : M, Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ 3*t) →
        v/(3^4*Real.exp 9) ≤ (riemannianVolumeMeasure I M G).real (riemannianBallOf G x 1) →
        annularVolumeDrop G t x 1 < η → HasGoodChernDomain k models D G x) →
      (⨍ y in riemannianBallOf g p 1, riemannCurvatureNorm g y ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ C := by
  let T := ∑ i, |(Homology.eulerChar k (models i) : ℝ)|
  let V := modelVolume (-1) 4 2
  have hV : 0 < V := modelVolume_pos (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩
  let K := 32*Real.pi^2*(T+|D|) + 4*3^2*V
  have hK : 0 ≤ K := by
    dsimp [K,T]; positivity
  let L := goodCoverCount v η J
  refine ⟨L*K/v,by positivity,?_⟩
  intro M _ _ _ _ _ _ _ hn g hg p hvol hRic hlocal
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g p 1
  have hc := curvatureEnergy_le_of_good_blowup_balls g hg hn p hv hη hvol hRic (K := K) J
    (fun G hG x t ht htJ hR hvG hdrop => by
      obtain ⟨U,hU,hBU,hUB,hmodel,b,hb,hGB⟩ := hlocal G hG x t ht htJ hR hvG hdrop
      have hd : dyadicRadius J ≤ 1 := dyadicRadius_antitone (Nat.zero_le J)
      have ht1 : t ≤ 1 := by nlinarith [dyadicRadius_pos J]
      have hR3 (y : M) := (hR y).trans (show 3*t ≤ 3 by linarith)
      have hlow := ricciBoundedBelow_of_metricRicci_norm_le G 3 hR3
      have hvolume := (riemannianBallOf_volume_model_comparison G hG (-1)
        (by simpa [hn] using hlow) x (by norm_num : (0:ℝ) < 2) le_rfl (by norm_num)).2
      rw [hn] at hvolume
      have huvol : (riemannianVolumeMeasure I M G).real U ≤ V := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hUB).trans hvolume)
        rwa [ENNReal.toReal_ofReal hV.le] at h
      have hchi := abs_eulerChar_le_of_finite_models k models (TopCat.of U) hmodel
      have he := curvatureEnergy_le_of_chernGaussBonnet k G U hU (fun y _ => hR3 y) hGB
      exact (measure_mono hBU).trans (he.trans (ENNReal.ofReal_le_ofReal
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hchi (hb.trans (le_abs_self D)))
          (by positivity)) (mul_le_mul_of_nonneg_left huvol (by norm_num))))))
  have hBB : B ⊆ riemannianClosedBallOf g p 1 := by
    intro y hy
    exact (show riemannianEDistOf g p y < ENNReal.ofReal 1 from hy).le
  have hclosed : IsCompact (riemannianClosedBallOf g p 1) := hg.closedEBall_isCompact _ _
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hI : IntegrableOn (fun y => riemannCurvatureNorm g y ^ 2) B μ :=
    (((continuous_riemannCurvatureNorm g).pow 2).continuousOn.integrableOn_compact
      hclosed).mono_set hBB
  have hBmeas : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hE := (measure_mono (μ := curvatureEnergy g) hBB).trans hc
  rw [curvatureEnergy_apply g hBmeas,← ofReal_integral_eq_lintegral_ofReal hI
    (.of_forall fun y => sq_nonneg _)] at hE
  have hnum : (∫ y in B, riemannCurvatureNorm g y^2 ∂μ) ≤ L*K := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (L:ℝ)*K)).mp
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg L),ENNReal.ofReal_natCast] using hE
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul]
  exact div_le_div₀ (by positivity) hnum hv hvol

end DifferentialGeometry.FourManifold
