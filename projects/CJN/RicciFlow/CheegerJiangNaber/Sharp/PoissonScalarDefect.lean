/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonGradient
import RicciFlow.Geometry.Comparison.RealBallAverages

/-! Scalar-defect transfer to the actual constant-Poisson correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Elliptic RicciFlow.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual input scalar defect and correction energies control the corrected
scalar defect. The output gradient bound is derived geometrically, and the
half-ball averaging loss is retained. -/
theorem poissonCorrection_scalarDefect_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R F G W P : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g h x = c)
    (hF : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g f x ≤ F)
    (hgi : IntegrableOn (normGradSqFun g (fun x => h x - f x)) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g))
    (hwi : IntegrableOn (fun x => (h x - f x) ^ 2) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g))
    (hG : (∫ x, normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤ G)
    (hW : (∫ x, (h x - f x) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤ W)
    (hP : (∫ x, squaredDistanceDefect g f x ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤ P) :
    let μ := riemannianVolumeMeasure I M g
    let Ω := riemannianBallOf g o R
    let A := riemannianBallOf g o (R / 2)
    let Hgrad := 2 * constantPoissonGradientBound (Module.finrank ℝ E) * (F + G)
    let D := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
    IntegrableOn (normGradSqFun g h) Ω μ ∧
      (∀ x ∈ A, normGradSqFun g h x ≤ Hgrad) ∧
      IntegrableOn (fun x => squaredDistanceDefect g h x ^ 2) A μ ∧
      (∫ x, squaredDistanceDefect g h x ^ 2 ∂μ[|A]) ≤
        D * (2 * P + 8 * (Hgrad + F) * G + 64 * W) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let A := riemannianBallOf g o (R / 2)
  let Hgrad := 2 * constantPoissonGradientBound (Module.finrank ℝ E) * (F + G)
  let D := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hAΩ : A ⊆ Ω := riemannianBallOf_mono g o (by linarith : R / 2 ≤ R)
  obtain ⟨hhi, hpoint⟩ := poissonCorrection_gradient_le g hg hn o hδ hR hscale hRic
    hf hh c hΔ hF hgi hG
  have hqi : IntegrableOn (fun x => squaredDistanceDefect g f x ^ 2) Ω μ :=
    ((squaredDistanceDefect_smooth g hf).continuous.pow 2).continuousOn
      |>.integrableOn_compact (hg.closedEBall_isCompact o R)
      |>.mono_set (by
        intro x hx
        exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le)
  obtain ⟨hqiOut, hraw⟩ := average_squaredDistanceDefect_le_input_error g hA hf.contMDiffOn
    (hh.mono hAΩ) (fun x hx => hF x (hAΩ hx)) hpoint (hqi.mono_set hAΩ)
    (hgi.mono_set hAΩ) (hwi.mono_set hAΩ)
  have htransfer {q : M → ℝ} {L : ℝ} (hq0 : ∀ x, 0 ≤ q x) (hqi : IntegrableOn q Ω μ)
      (hq : (∫ x, q x ∂μ[|Ω]) ≤ L) : (∫ x, q x ∂μ[|A]) ≤ D * L := by
    have hb := real_ball_average_le_of_curvature_scale g hg hδ hRic o
      (by positivity : 0 < R / 2) (by linarith : R / 2 ≤ R) hscale hq0 hqi
    have hr : R / (R / 2) = 2 := by field_simp
    rw [hr] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hqA := htransfer (fun x => sq_nonneg _) hqi hP
  have hgA := htransfer (normGradSqFun_nonneg g (fun x => h x - f x)) hgi hG
  have hwA := htransfer (fun x => sq_nonneg _) hwi hW
  have ho : o ∈ Ω := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hF0 : 0 ≤ F := (normGradSqFun_nonneg g f o).trans (hF o ho)
  have hG0 : 0 ≤ G := (integral_nonneg (normGradSqFun_nonneg g (fun x => h x - f x))).trans hG
  have hH0 : 0 ≤ Hgrad := by
    have hC := constantPoissonGradientBound_pos (Module.finrank ℝ E)
    dsimp only [Hgrad]
    positivity
  refine ⟨hhi, hpoint, hqiOut, ?_⟩
  have hb := hraw.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hqA (by norm_num))
      (mul_le_mul_of_nonneg_left hgA (show 0 ≤ 8 * (Hgrad + F) by positivity)))
    (mul_le_mul_of_nonneg_left hwA (by norm_num)))
  dsimp only [μ, Ω, A, D, Hgrad] at hb
  convert hb using 1
  ring

end CheegerJiangNaber
