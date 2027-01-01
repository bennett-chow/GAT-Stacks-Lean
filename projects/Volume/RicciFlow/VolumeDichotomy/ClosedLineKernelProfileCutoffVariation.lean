/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineEntropyTransport
import RicciFlow.VolumeDichotomy.ClosedLineKernelVelocityByParts
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative

/-! # Variation of a compactly tested entropy profile along the pole

For a fixed earlier time, moving the later pole in the signed direction
differentiates the density. Integration by parts transfers this derivative
to the cutoff, with the positive sign in Bamler III, `eq_fsetaefs`. Only a
continuous first directional derivative on the two-point domain is needed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiating an arbitrary smooth profile of the signed two-point
kernel against a compact spatial cutoff gives its actual cutoff flux. -/
theorem closedLine_compact_kernel_profile_pairing_hasDerivAt
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u)
    (harm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    (K : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hK : ContinuousOn (fun z : ℝ × M => K z.1 z.2) (J ×ˢ univ))
    (hKs : ∀ q ∈ J, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (K q))
    (hvel : ContinuousOn (fun z : ℝ × M => mvfderiv (𝓡 d) (K z.1) z.2 (gradientFun g u z.2))
      (J ×ˢ univ))
    (ht : ∀ q ∈ J, ∀ x, HasDerivAt (fun a => K a x)
      (-mvfderiv (𝓡 d) (K q) x (gradientFun g u x)) q)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (χ : M → ℝ)
    (hχ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) {a : ℝ} (ha : a ∈ J) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    HasDerivAt (fun q => ∫ x, χ x * Φ (K q x) ∂μ)
      (∫ x in tsupport χ, Φ (K a x) * g.inner x (gradientFun g u x) (gradientFun g χ x) ∂μ) a := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D (q : ℝ) (x : M) := -mvfderiv (𝓡 d) (K q) x (gradientFun g u x)
  let f (q : ℝ) (x : M) := χ x * Φ (K q x)
  let f' (q : ℝ) (x : M) := χ x * (deriv Φ (K q x) * D q x)
  have profile (q : ℝ) (hq : q ∈ J) (x : M) :
      HasDerivAt (fun t => Φ (K t x)) (deriv Φ (K q x) * D q x) q :=
    ((hΦ.differentiable (by simp) _).hasDerivAt.comp q (ht q hq x))
  have test := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    (μ := μ) (f := f) (f' := f') hJ hc
    (fun q x _ hx => by simp only [f, image_eq_zero_of_notMem_tsupport hx, zero_mul])
    ((hχ.continuous.comp continuous_snd).continuousOn.mul (hΦ.continuous.comp_continuousOn hK))
    ((hχ.continuous.comp continuous_snd).continuousOn.mul
      (((hΦ.continuous_deriv (by simp)).comp_continuousOn hK).mul hvel.neg))
    (fun q hq x => (profile q hq x).const_mul (χ x)) ha
  apply test.congr_deriv
  have green := closedLine_kernel_test_of_harmonic_direction g u (fun x => Φ (K a x)) χ hu
    (hΦ.contMDiff.comp (hKs a ha)) hχ hc harm
  rw [green]
  apply integral_congr_ae
  exact ae_of_all _ fun x => congrArg (fun v => χ x * v) <|
    (profile a ha x).unique (closedLine_transport_scalar_kernel_profile K (gradientFun g u x)
      (hΦ.differentiable (by simp) _) ((hKs a ha).mdifferentiable (by simp) x) (ht a ha x))

end RicciFlow.VolumeDichotomy
