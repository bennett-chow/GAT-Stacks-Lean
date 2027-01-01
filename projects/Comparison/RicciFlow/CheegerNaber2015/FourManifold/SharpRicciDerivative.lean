/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.SharpTube
import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Tube

/-! The sharp curvature-radius tube estimate with bounded first covariant derivative of Ricci. -/
noncomputable section
open Manifold Set Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Remark 1.16. A uniform bound on the covariant derivative of Ricci gives the sharp
fourth-power tube estimate for the original curvature regularity scale. -/
theorem exists_sharp_regularityScale_tube_of_nablaRic {v : ℝ} (hv : 0 < v) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      (∀ z, Real.sqrt (normSq0S g z 3 (metricNablaRic g z)) ≤ D) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 4) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r^4) := by
  obtain ⟨A, hA, H⟩ := exists_sharp_ellipticHarmonicRadius_tube_constant hv
  obtain ⟨C, hC, HC⟩ := exists_ricciJet_regularityScale_tube_of_ellipticHarmonicRadius.{0}
    (by decide : 0 < 4) D (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : 0 < (2 : ℝ))
    (by norm_num : 0 ≤ (4 : ℝ)) hA.le
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic hD
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol r hr hr₁
  have HH := HC g hg p ⟨fun y _ => (hRic y).trans (by norm_num), fun y _ => hD y⟩
    (fun t ht ht₁ => by simpa using H M g hg p hRic hvol t ht ht₁) r hr hr₁
  simpa using HH

end DifferentialGeometry.FourManifold
