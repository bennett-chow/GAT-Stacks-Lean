/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.LocalRicciInteriorEnergy
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Local Caccioppoli estimates from actual scalar and Laplacian L2 data.
A compact cutoff and a locally agreeing smooth representative are constructed
inside the proof. The resulting interior energy convergence allows varying
manifolds and needs no assumed pointwise scalar or gradient bound. -/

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

/-- Local scalar L2 size and L2 Laplacian size control the actual interior
Dirichlet energy. Smoothness is needed only on the ambient buffered open ball. -/
theorem normGradSq_halfBall_integral_cond_le_of_memLp_two
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (hU2 : MemLp u 2 ((riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R)))
    (hD2 : MemLp (laplacian (LeviCivita g) g u) 2
      ((riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R))) :
    (∫ x in riemannianBallOf g o (R / 2), normGradSqFun g u x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
      2 * Real.sqrt (∫ x, u x ^ 2
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) *
        Real.sqrt (∫ x, laplacian (LeviCivita g) g u x ^ 2
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) +
      (16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2) *
        ∫ x, u x ^ 2 ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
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
  have hDeq : (fun x => φ x ^ 2 * |F x * laplacian (LeviCivita g) g F x|) =
      fun x => φ x ^ 2 * |u x * laplacian (LeviCivita g) g u x| := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hFeq x hx, hFlap x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hCeq : (fun x => F x ^ 2 * normGradSqFun g φ x) =
      fun x => u x ^ 2 * normGradSqFun g φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hFeq x hx]
    · have hz : normGradSqFun g φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hx (tsupport_normGradSqFun_subset g φ hh))
      simp only [hz, mul_zero]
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
  have hDweighted : Integrable (fun x => φ x ^ 2 * |u x * laplacian (LeviCivita g) g u x|) μ := by
    rw [← hDeq]
    exact ((hφ.continuous.pow 2).mul
      (hF.continuous.mul (contMDiff_laplacian_leviCivita g hF).continuous).abs)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hCweighted : Integrable (fun x => u x ^ 2 * normGradSqFun g φ x) μ := by
    rw [← hCeq]
    exact ((hF.continuous.pow 2).mul (normGradSqFun_contMDiff g hφ).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_normGradSqFun g hc).mul_left
  have hproduct : IntegrableOn (fun x => |u x * laplacian (LeviCivita g) g u x|) Ω μ :=
    (memLp_one_iff_integrable.mp (hU2.mul hD2)).abs
  have hweight : (∫ x, φ x ^ 2 * |u x * laplacian (LeviCivita g) g u x| ∂μ) ≤
      ∫ x in Ω, |u x * laplacian (LeviCivita g) g u x| ∂μ := by
    simpa only [one_mul] using integral_mul_le_of_support_bound hΩ.measurableSet hs₂
      hDweighted hproduct (fun x _ => abs_nonneg _) (C := 1)
      (fun x _ => by nlinarith only [(hrange x).1, (hrange x).2])
  have hcutoff : (∫ x, u x ^ 2 * normGradSqFun g φ x ∂μ) ≤
      K * ∫ x in Ω, u x ^ 2 ∂μ := by
    have hb := integral_mul_le_of_support_bound hΩ.measurableSet hsG
      (by simpa only [mul_comm] using hCweighted) hU2.integrable_sq
      (fun x _ => sq_nonneg (u x)) (fun x _ => hgrad x)
    simpa only [mul_comm] using hb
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
  have hb := integral_sq_mul_normGradSq_le g hF hφ hc
  rw [hAeq, hDeq, hCeq] at hb
  have hraw : (∫ x in B, normGradSqFun g u x ∂μ) ≤
      2 * (∫ x in Ω, |u x * laplacian (LeviCivita g) g u x| ∂μ) +
      4 * (K * ∫ x in Ω, u x ^ 2 ∂μ) := by
    exact hinner.trans (hb.trans (add_le_add
      (mul_le_mul_of_nonneg_left hweight (by norm_num))
      (mul_le_mul_of_nonneg_left hcutoff (by norm_num))))
  have hnorm := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hmpos.le)
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o (by linarith)
  have hnormalized : (∫ x in B, normGradSqFun g u x ∂μ[|Ω]) ≤
      2 * (∫ x, |u x * laplacian (LeviCivita g) g u x| ∂μ[|Ω]) +
        4 * K * ∫ x, u x ^ 2 ∂μ[|Ω] := by
    simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
    rw [Measure.restrict_restrict_of_subset hsub]
    dsimp only [Measure.real] at hnorm
    convert hnorm using 1
    ring
  have hcs := integral_abs_mul_le_sqrt_integral_sq
    (hU2.smul_measure (ENNReal.inv_ne_top.mpr hmass.1))
    (hD2.smul_measure (ENNReal.inv_ne_top.mpr hmass.1))
  change (∫ x, |u x * laplacian (LeviCivita g) g u x| ∂μ[|Ω]) ≤ _ at hcs
  have hfinal := hnormalized.trans (add_le_add
    (mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  change (∫ x in B, normGradSqFun g u x ∂μ[|Ω]) ≤ _
  convert hfinal using 1
  dsimp only [K, μ, Ω, ProbabilityTheory.cond]
  ring

/-- Scalar L2 convergence and uniformly bounded actual L2 Laplacians imply
interior gradient-energy convergence on varying smooth manifolds. -/
theorem tendsto_normGradSq_halfBall_integral_cond_zero_of_l2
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
    {l : Filter ι} {D : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, MemLp (u i) 2
      ((riemannianVolumeMeasure I (N i) (g i)).restrict (riemannianBallOf (g i) (o i) R))) →
    (∀ i, MemLp (laplacian (LeviCivita (g i)) (g i) (u i)) 2
      ((riemannianVolumeMeasure I (N i) (g i)).restrict (riemannianBallOf (g i) (o i) R))) →
    Tendsto (fun i => ∫ x, u i x ^ 2
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) →
    (∀ i, (∫ x, laplacian (LeviCivita (g i)) (g i) (u i) x ^ 2
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (u i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hU2 hD2 hUlim hD
  let A (i : ι) := ∫ x, u i x ^ 2
    ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]
  have hsqrt : Tendsto (fun i => Real.sqrt (A i)) l (𝓝 0) := by
    have hh := (Real.continuous_sqrt.tendsto 0).comp hUlim
    change Tendsto (fun i => Real.sqrt (A i)) l (𝓝 (Real.sqrt 0)) at hh
    simpa only [Real.sqrt_zero] using hh
  have hlim : Tendsto (fun i => 2 * Real.sqrt (A i) * Real.sqrt D +
      (16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2) * A i) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((hsqrt.const_mul 2).mul_const (Real.sqrt D)).add
        (hUlim.const_mul (16 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2))
  apply squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg (g i) (u i))) _ hlim
  intro i
  have hb := normGradSq_halfBall_integral_cond_le_of_memLp_two (g i) (hg i) hn (o i)
    hδ hR hscale (hRic i) (hu i) (hU2 i) (hD2 i)
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hD i))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))) le_rfl)

end RicciFlow.Analysis.Elliptic
