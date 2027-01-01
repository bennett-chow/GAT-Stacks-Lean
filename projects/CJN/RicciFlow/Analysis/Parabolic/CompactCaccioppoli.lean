/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.CompactSmoothFamily
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.CompactProductEnergy
import RicciFlow.Geometry.Operator.CompactGreen
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff

/-!
# Local heat energy on arbitrary manifolds

Only spatial cutoffs have compact support. Joint smoothness on an open time
domain justifies differentiation under the integral. Compact-product Green
identities give differential, integrated, and time-weighted Caccioppoli estimates.
The inner-cylinder estimate has explicit cost `D + 4K` from the cutoffs.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "μ" => riemannianVolumeMeasure I M g

omit [I.Boundaryless] in
theorem hasDerivAt_compact_localized_heat_mass
    {u : ℝ → M → ℝ} {φ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, φ x ^ 2 * u s x ^ 2 ∂μ)
      (2 * ∫ x, φ x ^ 2 * u t x * deriv (fun s => u s x) t ∂μ) t := by
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => φ p.2 ^ 2 * u p.1 p.2 ^ 2) (J ×ˢ univ) :=
    ((hφ.comp contMDiff_snd).pow 2).contMDiffOn.mul (hu.pow 2)
  have H := RicciFlow.Analysis.hasDerivAt_integral_of_joint_smooth_compact_support
    (I := I) (F := fun s x => φ x ^ 2 * u s x ^ 2) μ hJ hc hj
    (fun s _ x hx => by
      apply subset_tsupport φ
      intro hz
      change φ x ^ 2 * u s x ^ 2 ≠ 0 at hx
      simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, ne_eq, not_true_eq_false] at hx) ht
  apply H.congr_deriv
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have huat := hu.contMDiffAt (x := (t, x)) ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have htime : DifferentiableAt ℝ (fun s => u s x) t :=
    ((huat.comp (x := t) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)).differentiableAt
  change deriv (fun s => φ x ^ 2 * u s x ^ 2) t =
    2 * (φ x ^ 2 * u t x * deriv (fun s => u s x) t)
  rw [((htime.hasDerivAt.fun_pow 2).const_mul (φ x ^ 2)).deriv]
  ring

theorem compact_caccioppoli_differential
    {u : ℝ → M → ℝ} {φ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ J) (hnonneg : ∀ x, 0 ≤ u t x)
    (hheat : ∀ x, deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    deriv (fun s => ∫ x, φ x ^ 2 * u s x ^ 2 ∂μ) t +
      (∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ) ≤
        4 * ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ := by
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hds : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => deriv (fun s => u s x) t) := by
    rw [← contMDiffOn_univ]
    exact (RicciFlow.Analysis.timeDeriv_joint_smooth hJ hu).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hcsq : HasCompactSupport (fun x => φ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := φ)
  have hAi : Integrable (fun x => φ x ^ 2 * normGradSqFun g (u t) x) μ :=
    ((hφ.continuous.pow 2).mul (normGradSqFun_contMDiff g hs).continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hBi : Integrable (fun x => u t x ^ 2 * normGradSqFun g φ x) μ :=
    ((hs.continuous.pow 2).mul (normGradSqFun_contMDiff g hφ).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_normGradSqFun g hc).mul_left
  have hPi : Integrable (fun x => normGradSqFun g (fun y => φ y * u t y) x) μ :=
    (normGradSqFun_contMDiff g (hφ.mul hs)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc.mul_right)
  have hCi : Integrable (fun x => φ x ^ 2 * u t x * laplacian (LeviCivita g) g (u t) x) μ :=
    (((hφ.continuous.pow 2).mul hs.continuous).mul (laplacian_continuous g hs))
      |>.integrable_of_hasCompactSupport hcsq.mul_right.mul_right
  have hDi : Integrable (fun x => φ x ^ 2 * u t x * deriv (fun s => u s x) t) μ :=
    (((hφ.continuous.pow 2).mul hs.continuous).mul hds.continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right.mul_right
  have hpoint (x : M) : φ x ^ 2 * normGradSqFun g (u t) x ≤
      2 * normGradSqFun g (fun y => φ y * u t y) x +
        2 * (u t x ^ 2 * normGradSqFun g φ x) := by
    have hprod := gradientFun_mul g (hφ.mdifferentiableAt (by simp) (x := x))
      (hs.mdifferentiableAt (by simp) (x := x))
    simp only [gradient_eq_gradFun] at hprod
    have hp := metric_inner_self_nonneg g x
      (φ x • gradFun g (u t) x + (2 * u t x) • gradFun g φ x)
    simp only [normGradSqFun_def, hprod, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul] at hp ⊢
    nlinarith only [hp]
  have hi := integral_mono hAi ((hPi.const_mul 2).add (hBi.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hPi.const_mul 2) (hBi.const_mul 2), integral_const_mul,
    integral_const_mul] at hi
  have he := integral_normGradSq_mul_eq g hs hφ hc
  simp_rw [← laplacian_levi_eq g hs] at he
  have hd := (hasDerivAt_compact_localized_heat_mass g hJ hu hφ hc ht).deriv
  have hle := integral_mono hDi hCi (fun x =>
    mul_le_mul_of_nonneg_left (hheat x) (mul_nonneg (sq_nonneg _) (hnonneg x)))
  rw [hd]
  linarith only [hi, he, hle]
theorem continuousOn_compact_localized_heat_energy
    {u : ℝ → M → ℝ} {φ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ) J ∧
    ContinuousOn (fun t => ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ) J := by
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (I := I) g x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    exact (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g x₀ i j).comp
      contMDiffOn_snd (fun p hp => hp.2)
  have hgrad := gradSq_joint (fun _ : ℝ => g) hJ hgram u hu
  have hA : ContinuousOn (fun p : ℝ × M => φ p.2 ^ 2 * normGradSqFun g (u p.1) p.2)
      (J ×ˢ univ) :=
    (((hφ.comp contMDiff_snd).pow 2).contMDiffOn.mul hgrad).continuousOn
  have hB : ContinuousOn (fun p : ℝ × M => u p.1 p.2 ^ 2 * normGradSqFun g φ p.2)
      (J ×ˢ univ) :=
    ((hu.pow 2).mul ((normGradSqFun_contMDiff g hφ).comp contMDiff_snd).contMDiffOn).continuousOn
  constructor
  · apply continuousOn_integral_of_compact_support hc hA
    intro s x _ hx
    simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
  · apply continuousOn_integral_of_compact_support hc hB
    intro s x _ hx
    have hz : normGradSqFun g φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hx (tsupport_normGradSqFun_subset g φ hh))
    simp only [hz, mul_zero]

theorem compact_caccioppoli_integrated
    {u : ℝ → M → ℝ} {φ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {a b : ℝ} (hab : a ≤ b) (hJab : Icc a b ⊆ J)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    (∫ x, φ x ^ 2 * u b x ^ 2 ∂μ) +
      (∫ t in a..b, ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ) ≤
        (∫ x, φ x ^ 2 * u a x ^ 2 ∂μ) +
          4 * ∫ t in a..b, ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ := by
  let F := fun t => ∫ x, φ x ^ 2 * u t x ^ 2 ∂μ
  let A := fun t => ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ
  let B := fun t => ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivAt F (deriv F t) t :=
    (hasDerivAt_compact_localized_heat_mass g hJ hu hφ hc ht).differentiableAt.hasDerivAt
  have hF : ContinuousOn F (Icc a b) := fun t ht => (hd t (hJab ht)).continuousAt.continuousWithinAt
  obtain ⟨hA, hB⟩ := continuousOn_compact_localized_heat_energy g hJ hu hφ hc
  have hAc : ContinuousOn A (Icc a b) := hA.mono hJab
  have hBc : ContinuousOn B (Icc a b) := hB.mono hJab
  have H := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hF
    (fun t ht => (hd t (hJab (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (((hBc.const_mul 4).sub hAc).integrableOn_compact isCompact_Icc)
    (fun t ht => by
      have h := compact_caccioppoli_differential g hJ hu hφ hc
        (hJab (Ioo_subset_Icc_self ht)) (hnonneg t (Ioo_subset_Icc_self ht))
        (hheat t (Ioo_subset_Icc_self ht))
      change deriv F t + A t ≤ 4 * B t at h
      change deriv F t ≤ 4 * B t - A t
      linarith)
  simp only [Pi.sub_apply] at H
  rw [intervalIntegral.integral_sub
    ((hBc.const_mul 4).intervalIntegrable_of_Icc hab) (hAc.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul] at H
  exact (by linarith : F b + (∫ t in a..b, A t) ≤ F a + 4 * ∫ t in a..b, B t)

theorem compact_caccioppoli_weighted
    {u : ℝ → M → ℝ} {φ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {a b : ℝ} (hab : a ≤ b) (hJab : Icc a b ⊆ J)
    {η η' : ℝ → ℝ} (hη' : ContinuousOn η' (Icc a b))
    (hη : ∀ t ∈ Icc a b, HasDerivAt η (η' t) t)
    (hη0 : ∀ t ∈ Icc a b, 0 ≤ η t)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    η b * (∫ x, φ x ^ 2 * u b x ^ 2 ∂μ) - η a * (∫ x, φ x ^ 2 * u a x ^ 2 ∂μ) +
      (∫ t in a..b, η t * ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ) ≤
        ∫ t in a..b, η' t * (∫ x, φ x ^ 2 * u t x ^ 2 ∂μ) +
          η t * (4 * ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ) := by
  let F := fun t => ∫ x, φ x ^ 2 * u t x ^ 2 ∂μ
  let A := fun t => ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ
  let B := fun t => ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivAt F (deriv F t) t :=
    (hasDerivAt_compact_localized_heat_mass g hJ hu hφ hc ht).differentiableAt.hasDerivAt
  have hF : ContinuousOn F (Icc a b) := fun t ht => (hd t (hJab ht)).continuousAt.continuousWithinAt
  have hηc : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  obtain ⟨hA, hB⟩ := continuousOn_compact_localized_heat_energy g hJ hu hφ hc
  have hAc : ContinuousOn A (Icc a b) := hA.mono hJab
  have hBc : ContinuousOn B (Icc a b) := hB.mono hJab
  have hR := (hη'.mul hF).add (hηc.mul (hBc.const_mul 4))
  have hD := hηc.mul hAc
  have H := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab (hηc.mul hF)
    (fun t ht => ((hη t (Ioo_subset_Icc_self ht)).mul
      (hd t (hJab (Ioo_subset_Icc_self ht)))).hasDerivWithinAt)
    ((hR.sub hD).integrableOn_compact isCompact_Icc)
    (fun t ht => by
      have h := mul_le_mul_of_nonneg_left (compact_caccioppoli_differential g hJ hu hφ hc
        (hJab (Ioo_subset_Icc_self ht)) (hnonneg t (Ioo_subset_Icc_self ht))
        (hheat t (Ioo_subset_Icc_self ht))) (hη0 t (Ioo_subset_Icc_self ht))
      change η t * (deriv F t + A t) ≤ η t * (4 * B t) at h
      change η' t * F t + η t * deriv F t ≤
        (η' t * F t + η t * (4 * B t)) - η t * A t
      nlinarith only [h])
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply] at H
  change ContinuousOn (fun t => η' t * F t + η t * (4 * B t)) (Icc a b) at hR
  change ContinuousOn (fun t => η t * A t) (Icc a b) at hD
  rw [intervalIntegral.integral_sub (hR.intervalIntegrable_of_Icc hab)
    (hD.intervalIntegrable_of_Icc hab)] at H
  change η b * F b - η a * F a + (∫ t in a..b, η t * A t) ≤ _
  linarith only [H]

theorem compact_caccioppoli_inner_energy
    {u : ℝ → M → ℝ} {φ ψ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ)
    {K : ℝ} (hK : 0 ≤ K) (hle : ∀ x, φ x ^ 2 ≤ ψ x ^ 2)
    (hgrad : ∀ x, normGradSqFun g φ x ≤ K * ψ x ^ 2)
    {a c b : ℝ} (hac : a < c) (hcb : c ≤ b) (hJab : Icc a b ⊆ J)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    let C := Energy.timeCutoffDerivConstant / (c - a) + 4 * K
    let L := ∫ t in a..b, ∫ x, ψ x ^ 2 * u t x ^ 2 ∂μ
    (∀ t ∈ Icc c b, (∫ x, φ x ^ 2 * u t x ^ 2 ∂μ) ≤ C * L) ∧
      (∫ t in c..b, ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ) ≤ C * L := by
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let F := fun t => ∫ x, φ x ^ 2 * u t x ^ 2 ∂μ
  let A := fun t => ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ
  let B := fun t => ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ
  let O := fun t => ∫ x, ψ x ^ 2 * u t x ^ 2 ∂μ
  have hFc : ContinuousOn F (Icc a b) := fun t ht =>
    (hasDerivAt_compact_localized_heat_mass g hJ hu hφ hcφ
      (hJab ht)).continuousAt.continuousWithinAt
  have hOc : ContinuousOn O (Icc a b) := fun t ht =>
    (hasDerivAt_compact_localized_heat_mass g hJ hu hψ hcψ
      (hJab ht)).continuousAt.continuousWithinAt
  obtain ⟨hA, hB⟩ := continuousOn_compact_localized_heat_energy g hJ hu hφ hcφ
  have hAc : ContinuousOn A (Icc a b) := hA.mono hJab
  have hBc : ContinuousOn B (Icc a b) := hB.mono hJab
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hO0 (t : ℝ) : 0 ≤ O t := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA0 (t : ℝ) : 0 ≤ A t := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg g (u t) x)
  have hB0 (t : ℝ) : 0 ≤ B t := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg g φ x)
  have hbnd (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ O t ∧ B t ≤ K * O t := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
      rw [← contMDiffOn_univ]
      exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hJab ht, trivial⟩)
    have hcsq : HasCompactSupport (fun x => ψ x ^ 2) := by
      simpa only [pow_two, Pi.mul_apply] using! hcψ.mul_right (f' := ψ)
    have hOi : Integrable (fun x => ψ x ^ 2 * u t x ^ 2) μ :=
      ((hψ.continuous.pow 2).mul (hs.continuous.pow 2))
        |>.integrable_of_hasCompactSupport hcsq.mul_right
    constructor
    · exact integral_mono_of_nonneg
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hOi
        (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _))
    · change (∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ) ≤ K * ∫ x, ψ x ^ 2 * u t x ^ 2 ∂μ
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg g φ x))
        (hOi.const_mul K)
      exact Eventually.of_forall fun x => by
        have h := mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg (u t x))
        nlinarith only [h]
  have hD : 0 ≤ Energy.timeCutoffDerivConstant / (c - a) :=
    div_nonneg Energy.timeCutoffDerivConstant_nonneg (sub_pos.mpr hac).le
  apply Energy.inner_mass_and_dissipation_le hac.le hcb
    (Energy.contDiff_timeCutoff a c).continuous.continuousOn hAc
    (fun t _ => (Energy.timeCutoff_mem_Icc a c t).1) (fun t _ => hA0 t)
    (Energy.timeCutoff_eq_zero a hac)
    (fun t ht => Energy.timeCutoff_eq_one_of_le hac ht.1) (fun t _ => hF0 t)
  · intro t ht
    exact Energy.timeCutoff_mass_error_intervalIntegral_le hac ht.1 ht.2 hD hK
      hFc hBc hOc (fun t _ => hF0 t) (fun t _ => hB0 t) (fun t _ => hO0 t)
      (fun t ht => (hbnd t ht).1) (fun t ht => (hbnd t ht).2)
      (fun t _ => Energy.timeCutoffDeriv_le hac t) le_rfl
  · intro t ht
    have hsub : Icc a t ⊆ Icc a b := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    exact compact_caccioppoli_weighted g hJ hu hφ hcφ (hac.le.trans ht.1)
      (hsub.trans hJab) (Energy.contDiff_timeCutoffDeriv a c).continuous.continuousOn
      (fun s _ => Energy.hasDerivAt_timeCutoff a c s)
      (fun s _ => (Energy.timeCutoff_mem_Icc a c s).1)
      (fun s hs => hnonneg s (hsub hs)) (fun s hs => hheat s (hsub hs))

end DifferentialGeometry.Analysis.Parabolic
