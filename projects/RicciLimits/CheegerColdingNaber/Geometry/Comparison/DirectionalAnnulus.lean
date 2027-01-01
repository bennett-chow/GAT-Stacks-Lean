/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.CrossIntegral
import CheegerColdingNaber.Geometry.Comparison.DirectionalJacobian
import CheegerColdingNaber.Geometry.Comparison.HyperbolicAnnulus
import CheegerColdingNaber.Geometry.Comparison.PolarAnnulus

/-! Directional comparison for separated annuli and inward-closed radial sets.
The factor is outer model annulus over inner model annulus. Source: CC I
AppendixA.2, printed p473, with the two formula corrections documented in
the project notes. No division by a set mass is used. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Integral.Measure
open scoped Manifold ContDiff _root_.Topology ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrate exact Jacobian comparison along a minimizing ray,
allowing a nonnegative measurable weight that decreases inward-to-outward. -/
theorem lintegral_directional_annulus_ray_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (u : Metric.sphere (0 : E) 1)
    {q a b c d R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hbc : b ≤ c) (hdR : d < R)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e)
    (heanti : AntitoneOn (fun t => e (normalPolarMap g hEnorm p (u, t)))
      (normalPolarRayDomain g hEnorm p u ∩ Iio R)) :
    (∫⁻ s in normalPolarRayDomain g hEnorm p u ∩ Ioc c d,
      e (normalPolarMap g hEnorm p (u, s)) *
        ENNReal.ofReal (normalPolarJacobian g hEnorm p s u)) *
      (∫⁻ t in Ioc a b, ENNReal.ofReal (hyperbolicDensity q (Module.finrank ℝ E - 1) t)) ≤
    (∫⁻ s in Ioc c d, ENNReal.ofReal (hyperbolicDensity q (Module.finrank ℝ E - 1) s)) *
      (∫⁻ t in normalPolarRayDomain g hEnorm p u ∩ Ioc a b,
        e (normalPolarMap g hEnorm p (u, t)) *
          ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)) := by
  let D := normalPolarRayDomain g hEnorm p u
  let F : ℝ → ℝ≥0∞ := D.indicator fun t => e (normalPolarMap g hEnorm p (u, t)) *
    ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
  let G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (hyperbolicDensity q (Module.finrank ℝ E - 1) t)
  have hD : MeasurableSet D := measurableSet_normalPolarRayDomain g hEnorm p u
  have hF : Measurable F := ((he.comp ((normalPolarMap_measurable g hEnorm p).comp
    (measurable_const.prodMk measurable_id))).mul
      ((normalPolarJacobian_measurable g hEnorm p).comp
        (measurable_const.prodMk measurable_id))).indicator hD
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (hyperbolicDen_continuous q _).measurable
  have hcross : ∀ s ∈ Ioc c d, ∀ t ∈ Ioc a b, F s * G t ≤ F t * G s := by
    intro s hs t ht
    by_cases hsD : s ∈ D
    · have htpos : 0 < t := ha.trans_lt ht.1
      have hts : t ≤ s := ht.2.trans (hbc.trans hs.1.le)
      have hspos : 0 < s := htpos.trans_le hts
      have hsR : s < R := hs.2.trans_lt hdR
      have htD : t ∈ D := by
        dsimp only [D] at hsD ⊢
        rw [normalPolarRayDomain_eq_cutTime] at hsD ⊢
        exact ⟨htpos, (ENNReal.ofReal_le_ofReal hts).trans_lt hsD.2⟩
      have hc := normalPolarJacobian_model_cross_le g hEnorm hn p u hq htpos hts hsR hsD hRic
      have hc' : ENNReal.ofReal (normalPolarJacobian g hEnorm p s u) * G t ≤
          ENNReal.ofReal (normalPolarJacobian g hEnorm p t u) * G s := by
        dsimp [G]
        rw [← ENNReal.ofReal_mul (normalPolarJacobian_pos g hEnorm p s u hspos hsD.2).le,
          ← ENNReal.ofReal_mul (normalPolarJacobian_pos g hEnorm p t u htpos htD.2).le]
        exact ENNReal.ofReal_le_ofReal hc
      have hec := heanti ⟨htD, hts.trans_lt hsR⟩ ⟨hsD, hsR⟩ hts
      dsimp only [F]
      rw [Set.indicator_of_mem hsD, Set.indicator_of_mem htD, mul_assoc, mul_assoc]
      exact mul_le_mul' hec hc'
    · simp only [F, Set.indicator_of_notMem hsD, zero_mul, zero_le]
  have hh := setLIntegral_mul_setLIntegral_le_of_cross (volume : Measure ℝ)
    measurableSet_Ioc measurableSet_Ioc F G hF hG hcross
  simpa only [F, G, setLIntegral_indicator hD, inter_comm] using hh

/-- Exact separated-annulus comparison for directionally nonincreasing weights. -/
theorem lintegral_directional_annulus_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {q a b c d R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hdR : d < R)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e)
    (heanti : ∀ u : Metric.sphere (0 : E) 1,
      AntitoneOn (fun t => e (normalPolarMap g hEnorm p (u, t)))
        (normalPolarRayDomain g hEnorm p u ∩ Iio R)) :
    (∫⁻ y in {y : M | ENNReal.ofReal c < riemannianEDist I p y ∧
        riemannianEDist I p y ≤ ENNReal.ofReal d}, e y ∂riemannianVolumeMeasure I M g) *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
    ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
      (∫⁻ y in {y : M | ENNReal.ofReal a < riemannianEDist I p y ∧
          riemannianEDist I p y ≤ ENNReal.ofReal b}, e y ∂riemannianVolumeMeasure I M g) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  rw [lintegral_annulus_eq_normalPolar g hEnorm p hc hd e he,
    lintegral_annulus_eq_normalPolar g hEnorm p ha hb e he,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  have hh := lintegral_directional_annulus_ray_le g hEnorm hn p u hq ha hbc hdR hRic e he (heanti u)
  rwa [lintegral_hyperbolicDensity_Ioc _ hq ha hab,
    lintegral_hyperbolicDensity_Ioc _ hq hc hcd] at hh


/-- Exact separated-annulus comparison for measurable inward radial sets. -/
theorem volume_directional_annulus_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {q a b c d R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hdR : d < R)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (C : Set M) (hC : MeasurableSet C)
    (hstar : ∀ u : Metric.sphere (0 : E) 1, ∀ s ∈ normalPolarRayDomain g hEnorm p u,
      s < R → ∀ t : ℝ, 0 < t → t ≤ s → normalPolarMap g hEnorm p (u, s) ∈ C →
        normalPolarMap g hEnorm p (u, t) ∈ C) :
    riemannianVolumeMeasure I M g (C ∩ {y : M | ENNReal.ofReal c < riemannianEDist I p y ∧
        riemannianEDist I p y ≤ ENNReal.ofReal d}) *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
    ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
      riemannianVolumeMeasure I M g (C ∩ {y : M | ENNReal.ofReal a < riemannianEDist I p y ∧
        riemannianEDist I p y ≤ ENNReal.ofReal b}) := by
  have hanti (u : Metric.sphere (0 : E) 1) :
      AntitoneOn (fun t => C.indicator (fun _ => (1 : ℝ≥0∞)) (normalPolarMap g hEnorm p (u, t)))
        (normalPolarRayDomain g hEnorm p u ∩ Iio R) := by
    intro t ht s hs hts
    dsimp only
    by_cases hmem : normalPolarMap g hEnorm p (u, s) ∈ C
    · rw [Set.indicator_of_mem hmem,
        Set.indicator_of_mem (hstar u s hs.1 hs.2 t ht.1.1 hts hmem)]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  have hh := lintegral_directional_annulus_le g hEnorm hn p hq ha hab hbc hcd hdR hRic
    (C.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hC) hanti
  simpa only [setLIntegral_indicator hC, setLIntegral_one, inter_comm] using hh

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
