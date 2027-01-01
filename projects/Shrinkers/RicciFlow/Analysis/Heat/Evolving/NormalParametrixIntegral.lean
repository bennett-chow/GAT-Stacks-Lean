/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes
import RicciFlow.Analysis.Integration.Measure.NormalCoordinates
import RicciFlow.Geometry.Metric.Family.NormalCoordinateBalls
import RicciFlow.Analysis.Heat.GaussianLocalJets

/-!
# The actual finite parametrix in output-centered Gaussian coordinates

The integrated earlier point is the normal-coordinate variable about the later
output point. The actual Gram density and the actual earlier/later volume ratio
are retained. Compact metric support and genuine integrability are derived;
the Gaussian integral identity is a conclusion, not an input fixture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal BigOperators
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

/-- The actual output-centered amplitude: Gram Jacobian times dg_s/dg_t times
the actual cutoff polynomial, evaluated with the earlier point as its pole. -/
def normalCoordinateParametrixAmplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (s : ℝ) (p : ℝ × M) (v : E) : ℝ :=
  normalCoordinateDensity b e g p v *
    riemannianVolumeDensity (g p.1) (g s)
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
    normalParametrixAmplitude g ψ D ρ N s
      (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v), p.2)

/-- The actual finite parametrix acting on a continuous input is integrable
against the earlier volume and equals its localized normalized Gaussian average
in later-output-centered normal coordinates. Both genuine integrability laws
and the exact coordinate representation are conclusions. -/
theorem normalParametrix_integrable_and_gaussian_representation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ}
    (hρ : 0 < ρ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (s : ℝ) (p : ℝ × M) (hs : s < p.1) (hbase : ∀ y : M, (p.1, y) ∈ V)
    {r R : ℝ} (hRr : R < r) (hρR : 2 * ρ ≤ R)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball 0 r)
    (htgt : Ψ.target = riemannianBallOf (g p.1) p.2 r)
    (hY : Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (φ : M → ℝ) (hφ : Continuous φ) :
    Integrable (fun y => normalParametrix g ψ D ρ N s (p.1, y, p.2) * φ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) ∧
    IntegrableOn (fun v => Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) *
      (normalCoordinateParametrixAmplitude b e g ψ D ρ N s p v *
        φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) (Metric.closedBall 0 R) ∧
    (∫ y, normalParametrix g ψ D ρ N s (p.1, y, p.2) * φ y
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
      gaussianSpatialAverage (p.1 - s) ((Metric.closedBall 0 R).indicator
        (fun v => normalCoordinateParametrixAmplitude b e g ψ D ρ N s p v *
          φ (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) := by
  let Y (v : E) := expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let K := Metric.closedBall (0 : E) R
  let f (y : M) := normalParametrix g ψ D ρ N s (p.1, y, p.2) * φ y
  let A (v : E) := normalCoordinateParametrixAmplitude b e g ψ D ρ N s p v * φ (Y v)
  let c : ℝ := (4 * Real.pi * (p.1 - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKr : K ⊆ Metric.ball (0 : E) r := Metric.closedBall_subset_ball hRr
  have hR : 0 ≤ R := le_trans (by positivity) hρR
  have himage : Y '' K = riemannianClosedBallOf (g p.1) p.2 R :=
    normalCoordinate_image_closedBall b e g p hR hRr Ψ hsrc htgt hY hd
  have hmap : Continuous (fun y : M => (s, p.1, y, p.2)) := by fun_prop
  have hPc : Continuous (fun y : M => normalParametrix g ψ D ρ N s (p.1, y, p.2)) :=
    (contMDiffOn_normalParametrix g ψ hD V ρ N hS hψ hzero).continuousOn.comp_continuous
      hmap (fun y => ⟨hs, hbase y⟩)
  have hfc : Continuous f := hPc.mul hφ
  have hsupport : ∀ y, y ∉ Y '' K → f y = 0 := by
    intro y hy
    have hout : y ∉ riemannianClosedBallOf (g p.1) p.2 (2 * ρ) := by
      intro hin
      apply hy
      rw [himage]
      exact riemannianClosedBallOf_mono (g p.1) p.2 hρR hin
    dsimp only [f]
    rw [normalParametrix_eq_zero_of_notMem_closedBall g ψ hfinite hρ N s p.1 p.2 y hout,
      zero_mul]
  have hYs : ContMDiffOn 𝓘(ℝ, E) I 1 Y (Metric.ball 0 r) := by
    have h := Ψ.contMDiffOn_toFun.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by decide)
    rwa [hsrc, hY] at h
  have hinj : InjOn Y K := by
    have h := Ψ.toPartialEquiv.injOn
    change InjOn Ψ.toFun Ψ.source at h
    rw [hsrc, hY] at h
    exact h.mono hKr
  have hi := actual_normal_integral b e g p s hK hKr hYs hinj f hfc.continuousOn hsupport
  have heq (v : E) (hv : v ∈ K) :
      normalCoordinateDensity b e g p v * riemannianVolumeDensity (g p.1) (g s) (Y v) *
        f (Y v) = c * (Real.exp (-‖v‖ ^ 2 / (4 * (p.1 - s))) * A v) := by
    have hdv : (riemannianEDistOf (g p.1) (Y v) p.2).toReal ^ 2 = ‖v‖ ^ 2 := by
      rw [riemannianEDistOf_comm, hd v (hKr hv), ENNReal.toReal_ofReal (norm_nonneg _)]
    dsimp only [f]
    rw [normalParametrix_eq_gaussian_mul_amplitude, hdv]
    dsimp only [A, c, normalCoordinateParametrixAmplitude, gaussianPhase, Y]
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
