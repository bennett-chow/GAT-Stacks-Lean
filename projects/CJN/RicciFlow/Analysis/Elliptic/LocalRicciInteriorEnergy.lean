/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RicciInteriorEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import RicciFlow.Geometry.Comparison.InteriorCutoff
import RicciFlow.MeasureTheory.SupportedWeight
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Interior energy convergence with smoothness only on the working open ball.
A smooth representative is constructed near the compact cutoff support.  All
conclusions and forcing integrals refer to the original function. -/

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
open scoped ProbabilityTheory

/-- A locally smooth function with integrable absolute Laplacian satisfies the
same interior estimate.  The global smooth representative near the constructed
cutoff support is produced inside the proof; no extension is a caller premise. -/
theorem normGradSq_halfBall_integral_cond_le_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R ε : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (hDi : IntegrableOn (fun x => |laplacian (LeviCivita g) g u x|)
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hε : ∀ x ∈ riemannianBallOf g o R, |u x| ≤ ε) :
    (∫ x in riemannianBallOf g o (R / 2), normGradSqFun g u x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
      2 * ε * (∫ x, |laplacian (LeviCivita g) g u x|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε ^ 2 / R ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g o (R / 2)
  let K := 4 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hmpos : 0 < μ.real Ω := ENNReal.toReal_pos hmass.1 hmass.2
  have ho : o ∈ Ω := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hε0 : 0 ≤ ε := (abs_nonneg (u o)).trans (hε o ho)
  obtain ⟨φ, hφ, hc, hsupp, hrange, hone, hgrad, _⟩ :=
    exists_smooth_interior_ricci_cutoff g hg hn o hδ hR hscale hRic
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hΩ hsupp hu
  have hFeq (x : M) (hx : x ∈ tsupport φ) : F x = u x := (hFu x hx).eq_of_nhds
  have hFgrad (x : M) (hx : x ∈ tsupport φ) : gradFun g F x = gradFun g u x := by
    simp only [gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hFlap (x : M) (hx : x ∈ tsupport φ) :
      laplacian (LeviCivita g) g F x = laplacian (LeviCivita g) g u x :=
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hΩ.mem_nhds (hsupp hx))) (hFu x hx)
  have hAeq : (fun x => φ x ^ 2 * normGradSqFun g F x) =
      fun x => φ x ^ 2 * normGradSqFun g u x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp only [normGradSqFun, hFgrad x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hDeq : (fun x => φ x ^ 2 * |laplacian (LeviCivita g) g F x|) =
      fun x => φ x ^ 2 * |laplacian (LeviCivita g) g u x| := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hFlap x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hcsq : HasCompactSupport (fun x => φ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := φ)
  have hs₂ : Function.support (fun x => φ x ^ 2) ⊆ Ω := by
    intro x hx
    apply hsupp
    apply subset_tsupport φ
    intro hz
    exact hx (by simp only [hz, zero_pow (by decide : 2 ≠ 0)])
  have hsG : Function.support (normGradSqFun g φ) ⊆ Ω :=
    ((subset_tsupport _).trans (tsupport_normGradSqFun_subset g φ)).trans hsupp
  have hAi : Integrable (fun x => φ x ^ 2 * normGradSqFun g u x) μ := by
    rw [← hAeq]
    exact ((hφ.continuous.pow 2).mul (normGradSqFun_contMDiff g hF).continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hDweighted : Integrable (fun x => φ x ^ 2 * |laplacian (LeviCivita g) g u x|) μ := by
    rw [← hDeq]
    exact ((hφ.continuous.pow 2).mul (contMDiff_laplacian_leviCivita g hF).continuous.abs)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hGi : Integrable (normGradSqFun g φ) μ :=
    (normGradSqFun_contMDiff g hφ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc)
  have hweight : (∫ x, φ x ^ 2 * |laplacian (LeviCivita g) g u x| ∂μ) ≤
      ∫ x in Ω, |laplacian (LeviCivita g) g u x| ∂μ := by
    simpa only [one_mul] using integral_mul_le_of_support_bound hΩ.measurableSet hs₂
      hDweighted hDi (fun x _ => abs_nonneg _) (C := 1)
      (fun x _ => by nlinarith only [(hrange x).1, (hrange x).2])
  have hconst : IntegrableOn (fun _x : M => (1 : ℝ)) Ω μ :=
    integrableOn_const hmass.2
  have hcutoff : (∫ x, normGradSqFun g φ x ∂μ) ≤ K * μ.real Ω := by
    have hb := integral_mul_le_of_support_bound hΩ.measurableSet hsG
      (by simpa only [mul_one] using hGi) hconst (fun _ _ => zero_le_one)
      (fun x _ => hgrad x)
    simpa only [mul_one, integral_const, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one, Measure.real] using hb
  have hinner : (∫ x in B, normGradSqFun g u x ∂μ) ≤
      ∫ x, φ x ^ 2 * normGradSqFun g u x ∂μ := by
    calc
      _ = ∫ x in B, φ x ^ 2 * normGradSqFun g u x ∂μ := by
        apply setIntegral_congr_fun hB.measurableSet
        intro x hx
        change normGradSqFun g u x = φ x ^ 2 * normGradSqFun g u x
        rw [hone hx, one_pow, one_mul]
      _ ≤ _ := setIntegral_le_integral hAi (Eventually.of_forall (fun x =>
        mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg g u x)))
  have hb := integral_sq_mul_normGradSq_le_of_abs_le g hF hφ hc
    (fun x hx => by rw [hFeq x hx]; exact hε x (hsupp hx))
  rw [hAeq, hDeq] at hb
  have hraw : (∫ x in B, normGradSqFun g u x ∂μ) ≤
      2 * ε * (∫ x in Ω, |laplacian (LeviCivita g) g u x| ∂μ) +
      4 * ε ^ 2 * (K * μ.real Ω) := by
    exact hinner.trans (hb.trans (add_le_add
      (mul_le_mul_of_nonneg_left hweight (by positivity))
      (mul_le_mul_of_nonneg_left hcutoff (by positivity))))
  have hnorm := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hmpos.le)
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o (by linarith)
  change (∫ x in B, normGradSqFun g u x ∂μ[|Ω]) ≤
    2 * ε * (∫ x, |laplacian (LeviCivita g) g u x| ∂μ[|Ω]) +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε ^ 2 / R ^ 2
  simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  rw [Measure.restrict_restrict_of_subset hsub]
  dsimp only [Measure.real, μ, Ω, B, K] at hmpos hnorm ⊢
  convert hnorm using 1
  field_simp
  ring

/-- Local smoothness, vanishing scalar error and uniformly bounded average
absolute Laplacian imply vanishing interior gradient energy.  The manifolds may
vary, and neither a gradient bound nor a limit-space identification is assumed. -/
theorem tendsto_normGradSq_halfBall_integral_cond_zero_of_contMDiffOn
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (u : ∀ i, N i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) R))
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |u i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, IntegrableOn (fun x => |laplacian (LeviCivita (g i)) (g i) (u i) x|)
      (riemannianBallOf (g i) (o i) R) (riemannianVolumeMeasure I (N i) (g i))) →
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (u i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (u i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hDi hD
  have hlim : Tendsto (fun i => 2 * ε i * D +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε i ^ 2 / R ^ 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using
      ((hεlim.const_mul 2).mul_const D).add
        (((hεlim.pow 2).const_mul (16 * ricciCutoffBound (Module.finrank ℝ E))).div_const (R ^ 2))
  apply squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg (g i) (u i))) _ hlim
  intro i
  have ho : o i ∈ riemannianBallOf (g i) (o i) R := by
    change riemannianEDistOf (g i) (o i) (o i) < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hε0 : 0 ≤ ε i := (abs_nonneg (u i (o i))).trans (hε i (o i) ho)
  have hb := normGradSq_halfBall_integral_cond_le_of_contMDiffOn (g i) (hg i) hn (o i)
    hδ hR hscale (hRic i) (hu i) (hDi i) (hε i)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hD i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0)) le_rfl)

end RicciFlow.Analysis.Elliptic
