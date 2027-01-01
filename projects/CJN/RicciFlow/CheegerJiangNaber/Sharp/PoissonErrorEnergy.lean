/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.InteriorBochner
import RicciFlow.CheegerJiangNaber.Sharp.LaplacianForcing

/-! The full interior error energy of an actual constant-Laplacian correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For an actual solution Delta h=2n, the squared Laplacian of h-f is precisely
the input forcing. The full interior error energy therefore needs only the
already controlled gradient error and input sharp energy. -/
theorem integral_halfBall_poissonErrorEnergy_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R))
    (hΔ : ∀ x ∈ riemannianBallOf g o R,
      laplacian (LeviCivita g) g h x = 2 * (Module.finrank ℝ E : ℝ))
    (hGi : IntegrableOn (normGradSqFun g (fun x => h x - f x))
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g)) :
    (∫ x in riemannianBallOf g o (R / 2),
      sharpScalarEnergy g (Module.finrank ℝ E) δ (fun y => h y - f y) x
        ∂riemannianVolumeMeasure I M g) ≤
      2 * (Module.finrank ℝ E : ℝ) *
        (∫ x in riemannianBallOf g o R, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
          ∂riemannianVolumeMeasure I M g) +
      interiorBochnerConstant (Module.finrank ℝ E) / R ^ 2 *
        (∫ x in riemannianBallOf g o R, normGradSqFun g (fun y => h y - f y) x
          ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : Ω ⊆ {x | riemannianEDistOf g o x ≤ ENNReal.ofReal R} := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  have hΩc : IsCompact (closure Ω) := (hg.closedEBall_isCompact o R).of_isClosed_subset
    isClosed_closure (closure_minimal hsub
      (isClosed_le (continuous_riemannianEDist g o) continuous_const))
  have hF0 : IntegrableOn (fun x =>
      (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2) Ω μ :=
    (((contMDiff_laplacian_leviCivita g hf).continuous.sub continuous_const).pow 2).continuousOn
      |>.integrableOn_compact hΩc |>.mono_set subset_closure
  have hforce (x : M) (hx : x ∈ Ω) :
      (laplacian (LeviCivita g) g (fun y => h y - f y) x) ^ 2 =
        (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2 := by
    have he := laplacian_affine_two_on g 1 (-1) 0 hΩ hh hf.contMDiffOn hx
    simp only [one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg] at he
    rw [he, hΔ x hx]
    ring
  have hFi : IntegrableOn (fun x =>
      (laplacian (LeviCivita g) g (fun y => h y - f y) x) ^ 2) Ω μ := by
    apply hF0.congr
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (hforce x hx).symm
  have hforceInt : (∫ x in Ω, (laplacian (LeviCivita g) g (fun y => h y - f y) x) ^ 2 ∂μ) =
      ∫ x in Ω, (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2 ∂μ :=
    setIntegral_congr_fun hΩ.measurableSet hforce
  have hb := integral_halfBall_sharpScalarEnergy_le g hg hn o hδ hR hscale hRic
    (hh.sub hf.contMDiffOn) hFi hGi
  have ht := integral_laplacianDefect_sq_le_sharpPoissonEnergy g (by omega) δ hRic hf hΩc
  dsimp only [μ, Ω] at hforceInt
  rw [hforceInt] at hb
  dsimp only [Ω] at ht
  nlinarith only [hb, ht]

end CheegerJiangNaber
