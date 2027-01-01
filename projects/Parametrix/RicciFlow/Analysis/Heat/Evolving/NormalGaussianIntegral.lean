/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixIntegral

/-!
# Supported geometric Gaussian amplitudes in actual normal coordinates

The phase is the actual later metric distance. Continuity is needed only on
its compact normal image; neither global distance smoothness nor connectedness
is assumed. Genuine integrability and the coordinate formula are conclusions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual coordinate amplitude associated to a scalar kernel amplitude:
Gram density times earlier/later volume ratio times its actual normal pullback. -/
def normalCoordinateScalarAmplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ × (M × M) → ℝ)
    (s : ℝ) (p : ℝ × M) (v : E) : ℝ :=
  normalCoordinateDensity b e g p v * riemannianVolumeDensity (g p.1) (g s)
    (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
    a s (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v), p.2)

/-- A supported continuous amplitude with the actual distance Gaussian is
integrable against the earlier volume and has its exact normalized normal
coordinate representation. The actual inverse proves phase continuity on the
compact image, including when the manifold is disconnected. -/
theorem normalGaussian_integrable_and_representation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ × (M × M) → ℝ)
    (s : ℝ) (p : ℝ × M) (hs : s < p.1)
    {r R : ℝ} (hR : 0 ≤ R) (hRr : R < r)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball 0 r)
    (htgt : Ψ.target = riemannianBallOf (g p.1) p.2 r)
    (hY : Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (ha : ContinuousOn (fun y => a s (p.1, y, p.2))
      (riemannianClosedBallOf (g p.1) p.2 R))
    (hzero : ∀ y, y ∉ riemannianClosedBallOf (g p.1) p.2 R → a s (p.1, y, p.2) = 0)
    (φ : M → ℝ) (hφ : Continuous φ) :
    Integrable (fun y => gaussianPhase (Module.finrank ℝ E) (p.1 - s)
      ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2) * a s (p.1, y, p.2) * φ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) ∧
    IntegrableOn (fun v => Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) *
      (normalCoordinateScalarAmplitude b e g a s p v *
        φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))))
      (Metric.closedBall (0 : E) R) ∧
    (∫ y, gaussianPhase (Module.finrank ℝ E) (p.1 - s)
      ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2) * a s (p.1, y, p.2) * φ y
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
      gaussianSpatialAverage (p.1 - s) ((Metric.closedBall (0 : E) R).indicator
        (fun v => normalCoordinateScalarAmplitude b e g a s p v *
          φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) := by
  let Y (v : E) := expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let K := Metric.closedBall (0 : E) R
  let f (y : M) := gaussianPhase (Module.finrank ℝ E) (p.1 - s)
    ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2) * a s (p.1, y, p.2) * φ y
  let A (v : E) := normalCoordinateScalarAmplitude b e g a s p v * φ (Y v)
  let c : ℝ := (4 * Real.pi * (p.1 - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKr : K ⊆ Metric.ball (0 : E) r := Metric.closedBall_subset_ball hRr
  have himage : Y '' K = riemannianClosedBallOf (g p.1) p.2 R :=
    normalCoordinate_image_closedBall b e g p hR hRr Ψ hsrc htgt hY hd
  have hYs : ContMDiffOn 𝓘(ℝ, E) I 1 Y (Metric.ball 0 r) := by
    have h := Ψ.contMDiffOn_toFun.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by decide)
    rwa [hsrc, hY] at h
  have hinj : InjOn Y K := by
    have h := Ψ.toPartialEquiv.injOn
    change InjOn Ψ.toFun Ψ.source at h
    rw [hsrc, hY] at h
    exact h.mono hKr
  have htarget : Y '' K ⊆ Ψ.target := by
    rintro _ ⟨v, hv, rfl⟩
    have hm := Ψ.toPartialEquiv.map_source (hsrc.symm ▸ hKr hv)
    change Ψ.toFun v ∈ Ψ.target at hm
    rwa [hY] at hm
  have hback (v : E) (hv : v ∈ K) : Ψ.symm (Y v) = v := by
    have hh := Ψ.toPartialEquiv.left_inv (hsrc.symm ▸ hKr hv)
    change Ψ.symm (Ψ.toFun v) = v at hh
    rwa [hY] at hh
  have hphase : ContinuousOn
      (fun y => gaussianPhase (Module.finrank ℝ E) (p.1 - s)
        ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2)) (Y '' K) := by
    have hh := (((Ψ.symm.contMDiffOn_toFun.continuousOn.norm.pow 2).neg.div_const
      (4 * (p.1 - s))).rexp.const_mul c).mono htarget
    apply hh.congr
    rintro _ ⟨v, hv, rfl⟩
    change gaussianPhase (Module.finrank ℝ E) (p.1 - s)
      ((riemannianEDistOf (g p.1) (Y v) p.2).toReal ^ 2) =
        c * Real.exp (-‖Ψ.symm (Y v)‖ ^ 2 / (4 * (p.1 - s)))
    rw [riemannianEDistOf_comm, hd v (hKr hv), ENNReal.toReal_ofReal (norm_nonneg _)]
    simp only [gaussianPhase, hback v hv, c]
  have hfc : ContinuousOn f (Y '' K) :=
    (hphase.mul (himage.symm ▸ ha)).mul hφ.continuousOn
  have hsupport : ∀ y, y ∉ Y '' K → f y = 0 := by
    intro y hy
    have hz := hzero y (himage ▸ hy)
    simp only [f, hz, mul_zero, zero_mul]
  have hi := actual_normal_integral b e g p s hK hKr hYs hinj f hfc hsupport
  have heq (v : E) (hv : v ∈ K) :
      normalCoordinateDensity b e g p v * riemannianVolumeDensity (g p.1) (g s) (Y v) *
        f (Y v) = c * (Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) * A v) := by
    have hdv : (riemannianEDistOf (g p.1) (Y v) p.2).toReal ^ 2 = ‖v‖ ^ 2 := by
      rw [riemannianEDistOf_comm, hd v (hKr hv), ENNReal.toReal_ofReal (norm_nonneg _)]
    dsimp only [f]
    rw [hdv]
    dsimp only [A, c, normalCoordinateScalarAmplitude, gaussianPhase, Y]
    ring
  have heqae := (ae_restrict_mem (μ := volume) hK.measurableSet).mono heq
  have hig : IntegrableOn (fun v => Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) * A v) K := by
    have hh := hi.2.1.congr heqae
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (ne_of_gt hc)) _).mp hh
  refine ⟨hi.1, hig, ?_⟩
  rw [gaussianSpatialAverage_indicator_eq_setIntegral hK.measurableSet (sub_pos.mpr hs)]
  change (∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
    c * ∫ v in K, Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) * A v
  rw [hi.2.2, ← integral_const_mul]
  exact integral_congr_ae heqae

end HeatParametrix
