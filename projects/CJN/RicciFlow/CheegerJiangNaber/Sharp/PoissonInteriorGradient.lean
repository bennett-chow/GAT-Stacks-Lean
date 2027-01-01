/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.InteriorPoissonGradient
import RicciFlow.Analysis.Integration.PotentialDifference

/-! Buffered gradient control for the same actual Poisson correction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure
open RicciFlow.Analysis.Elliptic RicciFlow.Analysis.Integration
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original Poisson function, without choosing a new witness, has actual
gradient bounds on the three-quarter ball. The second bound controls the
gradient of its difference from the input and supplies the needed C0 buffer. -/
theorem poissonCorrection_threeQuarter_gradient_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R F G η : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hG0 : 0 ≤ G) (hη : η ≤ 1)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o (4 * R)))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g h x = c)
    (hF : ∀ x ∈ riemannianBallOf g o (4 * R), normGradSqFun g f x ≤ F * R ^ 2)
    (hgi : IntegrableOn (normGradSqFun g (fun x => h x - f x))
      (riemannianBallOf g o (4 * R)) (riemannianVolumeMeasure I M g))
    (hG : (∫ x, normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)]) ≤ G * R ^ 2 * η) :
    let CH := 2 * interiorPoissonGradientBound (Module.finrank ℝ E) * (F + G)
    IntegrableOn (normGradSqFun g h) (riemannianBallOf g o (4 * R))
        (riemannianVolumeMeasure I M g) ∧
      (∀ x ∈ riemannianBallOf g o (3 * R), normGradSqFun g h x ≤ CH * R ^ 2) ∧
      ∀ x ∈ riemannianBallOf g o (3 * R),
        Real.sqrt (normGradSqFun g (fun y => h y - f y) x) ≤ Real.sqrt (2 * (CH + F)) * R := by
  dsimp only
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o (4 * R)
  let CH := 2 * interiorPoissonGradientBound (Module.finrank ℝ E) * (F + G)
  have hcenter : o ∈ riemannianBallOf g o (4 * R) := by
    change riemannianEDistOf g o o < ENNReal.ofReal (4 * R)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hF0 : 0 ≤ F := by
    nlinarith only [normGradSqFun_nonneg g f o, hF o hcenter, sq_pos_of_pos hR]
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsProbabilityMeasure μ[|Ω] :=
    isProbabilityMeasure_cond_riemannianBall g hg o (by positivity : 0 < 4 * R)
  have hfi : IntegrableOn (normGradSqFun g f) Ω μ :=
    (normGradSqFun_contMDiff g hf).continuous.continuousOn
      |>.integrableOn_compact (hg.closedEBall_isCompact o (4 * R))
      |>.mono_set (by
        intro x hx
        exact (show riemannianEDistOf g o x < ENNReal.ofReal (4 * R) from hx).le)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 4 * R)
  have hficond : Integrable (normGradSqFun g f) μ[|Ω] := by
    unfold ProbabilityTheory.cond
    exact hfi.smul_measure (by simpa using hm.1)
  have hFavg : (∫ x, normGradSqFun g f x ∂μ[|Ω]) ≤ F * R ^ 2 := by
    have hb := integral_mono_ae hficond (integrable_const (F * R ^ 2))
      (ProbabilityTheory.ae_cond_of_forall_mem hΩ.measurableSet hF)
    simpa using hb
  obtain ⟨hhi, havg⟩ := average_normGradSq_le_input_add_difference g hΩ hf.contMDiffOn hh hfi hgi
  have hG' : G * R ^ 2 * η ≤ G * R ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hη (mul_nonneg hG0 (sq_nonneg R))
  have havg' : (∫ x, normGradSqFun g h x ∂μ[|Ω]) ≤ 2 * (F + G) * R ^ 2 := by
    dsimp only [μ, Ω] at hFavg ⊢
    nlinarith only [havg, hFavg, hG, hG']
  have hH : ∀ x ∈ riemannianBallOf g o (3 * R), normGradSqFun g h x ≤ CH * R ^ 2 := by
    intro x hx
    have hb := normGradSq_threeQuarterBall_le_average_of_constant_laplacian
      g hg hn o hδ hR hscale hRic hh c hΔ hhi hx
    have hfinal := hb.trans (mul_le_mul_of_nonneg_left havg'
      (interiorPoissonGradientBound_pos _).le)
    dsimp only [CH]
    convert hfinal using 1
    ring
  refine ⟨hhi, hH, ?_⟩
  intro x hx
  have hxΩ : x ∈ Ω := riemannianBallOf_mono g o (by linarith : 3 * R ≤ 4 * R) hx
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hhd := (hh.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt (by simp)
  have he := gradFun_affine_two g 1 (-1) 0 hhd hfd
  simp only [one_mul, neg_one_mul, add_zero, one_smul, neg_one_smul, ← sub_eq_add_neg] at he
  have hdiff : normGradSqFun g (fun y => h y - f y) x ≤
      2 * normGradSqFun g h x + 2 * normGradSqFun g f x := by
    have hp := metric_inner_self_nonneg g x (gradFun g h x + gradFun g f x)
    unfold normGradSqFun
    rw [he]
    simp only [map_add, add_apply, map_sub, sub_apply] at hp ⊢
    linarith only [hp]
  have hsq : normGradSqFun g (fun y => h y - f y) x ≤ 2 * (CH + F) * R ^ 2 := by
    nlinarith only [hdiff, hH x hx, hF x hxΩ]
  have hCH : 0 ≤ CH := by
    have hC := (interiorPoissonGradientBound_pos (Module.finrank ℝ E)).le
    dsimp only [CH]
    positivity
  calc
    _ ≤ Real.sqrt (2 * (CH + F) * R ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * (CH + F)) * R := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]

end CheegerJiangNaber
