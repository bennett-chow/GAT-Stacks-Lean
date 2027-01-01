/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.IntegralAverageTransfer
import RicciFlow.Analysis.Estimates.GradientEnergyDifference
import RicciFlow.Analysis.Elliptic.L2InteriorEnergy
import RicciFlow.Analysis.Elliptic.NormalizedInteriorEnergy
import RicciFlow.Geometry.Operator.LocalAffineJets

/-! Interior energy stability for two locally smooth functions with equal actual
Laplacians. Scalar L2 errors control actual gradient errors, including the
inner ball's own probability normalization. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers DifferentialGeometry.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Estimates
open scoped ProbabilityTheory

/-- Equal actual Laplacians give a quantitative interior gradient-error estimate
from only the scalar L2 error, with local smoothness on the buffered ball. -/
theorem normGradSq_sub_halfBall_integral_cond_le_of_laplacian_eq
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R))
    (hΔ : ∀ x ∈ riemannianBallOf g o R,
      laplacian (LeviCivita g) g h x = laplacian (LeviCivita g) g f x)
    (hw2 : MemLp (fun x => h x - f x) 2
      ((riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R))) :
    (∫ x in riemannianBallOf g o (R / 2), normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
      (16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2) *
        ∫ x, (h x - f x) ^ 2 ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let w := fun x => h x - f x
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hzero (x : M) (hx : x ∈ Ω) : laplacian (LeviCivita g) g w x = 0 := by
    have he := laplacian_affine_two_on g 1 (-1) 0 hΩ hh hf hx
    simpa only [one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg, hΔ x hx, sub_self] using he
  have hD2 : MemLp (laplacian (LeviCivita g) g w) 2 (μ.restrict Ω) := by
    have heq : (fun _x : M => (0 : ℝ)) =ᵐ[μ.restrict Ω] laplacian (LeviCivita g) g w :=
      (ae_restrict_mem hΩ.measurableSet).mono (fun x hx => (hzero x hx).symm)
    exact MemLp.ae_eq heq MemLp.zero'
  have hDavg : (∫ x, laplacian (LeviCivita g) g w x ^ 2 ∂μ[|Ω]) = 0 := by
    calc
      _ = ∫ _x : M, (0 : ℝ) ∂μ[|Ω] := integral_congr_ae
        (ProbabilityTheory.ae_cond_of_forall_mem hΩ.measurableSet (fun x hx => by
          rw [hzero x hx, zero_pow (by decide : 2 ≠ 0)]))
      _ = 0 := integral_zero _ _
  have hb := normGradSq_halfBall_integral_cond_le_of_memLp_two g hg hn o hδ hR hscale
    hRic (hh.sub hf) hw2 hD2
  change (∫ x in riemannianBallOf g o (R / 2), normGradSqFun g w x ∂μ[|Ω]) ≤ _ at hb ⊢
  rw [hDavg, Real.sqrt_zero, mul_zero, zero_add] at hb
  exact hb

/-- Equal local Laplacians turn scalar L2 convergence into actual interior
strong gradient convergence, uniformly in the varying smooth members. -/
theorem tendsto_normGradSq_sub_halfBall_integral_cond_zero_of_laplacian_eq
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = laplacian (LeviCivita (g i)) (g i) (f i) x)
    {l : Filter ι} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, MemLp (fun x => h i x - f i x) 2
      ((riemannianVolumeMeasure I (N i) (g i)).restrict (riemannianBallOf (g i) (o i) R))) →
    Tendsto (fun i => ∫ x, (h i x - f i x) ^ 2
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (fun y => h i y - f i y) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hw2 hlim
  have hbound := hlim.const_mul (16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2)
  simp only [mul_zero] at hbound
  apply squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg (g i) _)) _ hbound
  intro i
  exact normGradSq_sub_halfBall_integral_cond_le_of_laplacian_eq (g i) (hg i) hn (o i)
    hδ hR hscale (hRic i) (hf i) (hh i) (hΔ i) (hw2 i)

/-- Two local solutions with the same actual Laplacian have the same limiting
interior energy if their scalar L2 error vanishes. The known input energy is
retained, and all interior gradient integrability is derived from the buffer. -/
theorem tendsto_halfBall_energy_of_laplacian_eq_of_scalar_l2
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = laplacian (LeviCivita (g i)) (g i) (f i) x)
    {l : Filter ι} {a : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, MemLp (fun x => h i x - f i x) 2
      ((riemannianVolumeMeasure I (N i) (g i)).restrict (riemannianBallOf (g i) (o i) R))) →
    Tendsto (fun i => ∫ x, (h i x - f i x) ^ 2
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 a) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (h i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 a) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hw2 hscalar hknown
  let μ (i : ι) := riemannianVolumeMeasure I (N i) (g i)
  let Ω (i : ι) := riemannianBallOf (g i) (o i) R
  let B (i : ι) := riemannianBallOf (g i) (o i) (R / 2)
  have hB (i : ι) : IsOpen (B i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hsub (i : ι) : B i ⊆ Ω i := riemannianBallOf_mono (g i) (o i) (by linarith)
  have hlocalInt (i : ι) {v : N i → ℝ}
      (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (Ω i)) :
      IntegrableOn (normGradSqFun (g i) v) (B i) (μ i)[|Ω i] := by
    have hi := integrableOn_normGradSq_innerBall_of_contMDiffOn (g i) (hg i) (o i)
      (r := R / 2) (R := R) (by positivity) (by linarith) hv
    have hm := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
    change Integrable (normGradSqFun (g i) v) (((μ i)[|Ω i]).restrict (B i))
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict_of_subset (hsub i)]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr hm.1)
  have herror := tendsto_normGradSq_sub_halfBall_integral_cond_zero_of_laplacian_eq
    N g hg hn o hδ hR hscale hRic f h hf hh hΔ hw2 hscalar
  exact RicciFlow.Analysis.Estimates.tendsto_normGradSq_integral_of_difference_energy_zero
    N g (fun i => (μ i)[|Ω i]) B hB h f (fun i => (hh i).mono (hsub i))
    (fun i => (hf i).mono (hsub i)) (fun i => hlocalInt i (hh i))
    (fun i => hlocalInt i (hf i)) hknown herror

/-- Relative volume comparison transfers both actual scalar and gradient errors
to the inner ball's own probability normalization. -/
theorem halfBall_scalar_and_gradient_error_average_le_of_laplacian_eq
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R))
    (hΔ : ∀ x ∈ riemannianBallOf g o R,
      laplacian (LeviCivita g) g h x = laplacian (LeviCivita g) g f x)
    (hw2 : MemLp (fun x => h x - f x) 2
      ((riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R))) :
    let V := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
    let K := 16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2
    let S := ∫ x, (h x - f x) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]
    (∫ x, (h x - f x) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R / 2)]) ≤ V * S ∧
    (∫ x, normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R / 2)]) ≤ V * K * S := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g o (R / 2)
  let w := fun x => h x - f x
  let V := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E
  let K := 16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o (by linarith)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hm0 : 0 < μ.real Ω := ENNReal.toReal_pos hm.1 hm.2
  have hratio : μ.real Ω / μ.real B ≤ V := by
    have hb := ball_volume_ratio_le_of_curvature_scale g hg hδ hRic o
      (show 0 < R / 2 by positivity) (show R / 2 ≤ R by linarith) hscale
    have hr : R / (R / 2) = 2 := by field_simp
    simpa only [hr] using hb
  have hscalar : (∫ x, w x ^ 2 ∂μ[|B]) ≤ V * ∫ x, w x ^ 2 ∂μ[|Ω] := by
    have hraw : (∫ x in B, w x ^ 2 ∂μ) ≤ 1 * ∫ x in Ω, w x ^ 2 ∂μ := by
      rw [one_mul]
      exact integral_mono_measure (Measure.restrict_mono_set μ hsub)
        (Eventually.of_forall (fun x => sq_nonneg (w x))) hw2.integrable_sq
    have hb := ProbabilityTheory.integral_cond_le_of_integral_le_of_volume_ratio
      hm0 (by norm_num : (0 : ℝ) ≤ 1) (integral_nonneg (fun x => sq_nonneg (w x))) hratio hraw
    simpa only [mul_one] using hb
  have hnorm : (∫ x, normGradSqFun g w x ∂μ[|B]) =
      (μ.real Ω / μ.real B) * ∫ x in B, normGradSqFun g w x ∂μ[|Ω] := by
    simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, Measure.restrict_restrict_of_subset hsub]
    dsimp only [Measure.real] at hm0 ⊢
    field_simp
  have herror := normGradSq_sub_halfBall_integral_cond_le_of_laplacian_eq
    g hg hn o hδ hR hscale hRic hf hh hΔ hw2
  dsimp only
  refine ⟨hscalar, ?_⟩
  change (∫ x, normGradSqFun g w x ∂μ[|B]) ≤ V * K * ∫ x, w x ^ 2 ∂μ[|Ω]
  rw [hnorm]
  have hb := (mul_le_mul_of_nonneg_right hratio
    (integral_nonneg (normGradSqFun_nonneg g w))).trans (mul_le_mul_of_nonneg_left herror hV)
  simpa only [mul_assoc] using hb

end RicciFlow.Analysis.Elliptic
