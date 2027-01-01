/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.CompactCaccioppoli
import RicciFlow.Analysis.Parabolic.RicciParabolicSobolev
import RicciFlow.Analysis.Parabolic.HeatSubsolutionPowers

/-!
# Quantitative local Moser gain

Compact Caccioppoli energy and the actual Ricci Sobolev inequality give a
spacetime exponent gain with effective dimension `dim + 2`. The powered estimate
holds for every positive smooth heat subsolution and every input exponent at
least two. Its coefficient retains the actual half-ball volume. No compactness
of the ambient manifold or assumed parabolic mean-value bound is used.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem compact_product_gradient_energy_le
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, normGradSqFun g (fun y => φ y * u y) x ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x, φ x ^ 2 * normGradSqFun g u x ∂riemannianVolumeMeasure I M g) +
        2 * ∫ x, u x ^ 2 * normGradSqFun g φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hcsq : HasCompactSupport (fun x => φ x ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using! hc.mul_right (f' := φ)
  have hAi : Integrable (fun x => φ x ^ 2 * normGradSqFun g u x) μ :=
    ((hφ.continuous.pow 2).mul (normGradSqFun_contMDiff g hu).continuous)
      |>.integrable_of_hasCompactSupport hcsq.mul_right
  have hBi : Integrable (fun x => u x ^ 2 * normGradSqFun g φ x) μ :=
    ((hu.continuous.pow 2).mul (normGradSqFun_contMDiff g hφ).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_normGradSqFun g hc).mul_left
  have H := integral_mono_of_nonneg
    (Eventually.of_forall (normGradSqFun_nonneg g (fun y => φ y * u y)))
    ((hAi.const_mul 2).add (hBi.const_mul 2)) (Eventually.of_forall fun x => ?_)
  · simpa only [Pi.add_apply, integral_add (hAi.const_mul 2) (hBi.const_mul 2),
      integral_const_mul] using H
  · change normGradSqFun g (fun y => φ y * u y) x ≤
      2 * (φ x ^ 2 * normGradSqFun g u x) + 2 * (u x ^ 2 * normGradSqFun g φ x)
    unfold normGradSqFun
    change g.inner x (gradientFun g (fun y => φ y * u y) x)
      (gradientFun g (fun y => φ y * u y) x) ≤ _
    rw [gradientFun_mul g (hφ.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)]
    have hnonneg := metric_inner_self_nonneg g x
      (φ x • gradientFun g u x - u x • gradientFun g φ x)
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hnonneg
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    simp only [gradient_eq_gradFun] at hnonneg ⊢
    nlinarith only [hnonneg]

theorem local_ricci_moser_step
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : ℝ → M → ℝ} {φ ψ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport φ ⊆ riemannianBallOf g o (1 / 2))
    {K : ℝ} (hK : 0 ≤ K) (hle : ∀ x, φ x ^ 2 ≤ ψ x ^ 2)
    (hgrad : ∀ x, normGradSqFun g φ x ≤ K * ψ x ^ 2)
    {a c b : ℝ} (hac : a < c) (hcb : c ≤ b) (hJab : Icc a b ⊆ J)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    let n : ℝ := Module.finrank ℝ E
    let q := 2 + 4 / n
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let A := Energy.timeCutoffDerivConstant / (c - a) + 4 * K
    let L := ∫ t in a..b, ∫ x, ψ x ^ 2 * u t x ^ 2 ∂μ
    (∫ t in c..b, ∫ x, |φ x * u t x| ^ (2 + 4 / (n + 2)) ∂μ) ≤
      (2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        (A * L) ^ (2 / (n + 2)) * ((2 * A + 2 * K + 1) * L) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let A := Energy.timeCutoffDerivConstant / (c - a) + 4 * K
  let F := fun t => ∫ x, φ x ^ 2 * u t x ^ 2 ∂μ
  let G := fun t => ∫ x, φ x ^ 2 * normGradSqFun g (u t) x ∂μ
  let B := fun t => ∫ x, u t x ^ 2 * normGradSqFun g φ x ∂μ
  let O := fun t => ∫ x, ψ x ^ 2 * u t x ^ 2 ∂μ
  let P := fun t => ∫ x, normGradSqFun g (fun y => φ y * u t y) x ∂μ
  let L := ∫ t in a..b, O t
  have hab : a ≤ b := hac.le.trans hcb
  have hsub : Icc c b ⊆ Icc a b := fun _ ht => ⟨hac.le.trans ht.1, ht.2⟩
  have hs (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hOc : ContinuousOn O (Icc a b) := fun t ht =>
    (hasDerivAt_compact_localized_heat_mass g hJ hu hψ hcψ
      (hJab ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (Icc a b) := fun t ht =>
    (hasDerivAt_compact_localized_heat_mass g hJ hu hφ hcφ
      (hJab ht)).continuousAt.continuousWithinAt
  obtain ⟨hGc, hBc⟩ := continuousOn_compact_localized_heat_energy g hJ hu hφ hcφ
  have hFbound (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ O t ∧ B t ≤ K * O t := by
    have hcsq : HasCompactSupport (fun x => ψ x ^ 2) := by
      simpa only [pow_two, Pi.mul_apply] using! hcψ.mul_right (f' := ψ)
    have hOi : Integrable (fun x => ψ x ^ 2 * u t x ^ 2) μ :=
      ((hψ.continuous.pow 2).mul ((hs t (hJab ht)).continuous.pow 2))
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
  have hOint := hOc.intervalIntegrable_of_Icc (μ := volume) hab
  have hOsub : (∫ t in c..b, O t) ≤ L :=
    intervalIntegral.integral_mono_interval hac.le hcb le_rfl
      (Eventually.of_forall fun t =>
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hOint
  have hFint : (∫ t in c..b, F t) ≤ L :=
    (intervalIntegral.integral_mono_on hcb ((hFc.mono hsub).intervalIntegrable_of_Icc hcb)
      ((hOc.mono hsub).intervalIntegrable_of_Icc hcb)
      (fun t ht => (hFbound t (hsub ht)).1)).trans hOsub
  have hBint : (∫ t in c..b, B t) ≤ K * L := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hcb
      ((hBc.mono (hsub.trans hJab)).intervalIntegrable_of_Icc hcb)
      (((hOc.mono hsub).const_mul K).intervalIntegrable_of_Icc hcb)
      (fun t ht => (hFbound t (hsub ht)).2)
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hOsub hK)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => φ p.2 * u p.1 p.2) (J ×ˢ univ) :=
    (hφ.comp contMDiff_snd).contMDiffOn.mul hu
  have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Tensor.Coordinates.chartGramMatrix (I := I) g x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    exact (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g x₀ i j).comp
      contMDiffOn_snd (fun p hp => hp.2)
  have hPc : ContinuousOn P J := by
    apply continuousOn_integral_of_compact_support hcφ
      (gradSq_joint (fun _ : ℝ => g) hJ hgram (fun t x => φ x * u t x) hw).continuousOn
    intro t x _ hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_mul_subset_left
        (tsupport_normGradSqFun_subset g (fun y => φ y * u t y) h)))
  obtain ⟨hSup, hGint⟩ := compact_caccioppoli_inner_energy g hJ hu hφ hcφ hψ hcψ
    hK hle hgrad hac hcb hJab hnonneg hheat
  have hPint : (∫ t in c..b, P t) ≤ (2 * A + 2 * K) * L := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hcb
      ((hPc.mono (hsub.trans hJab)).intervalIntegrable_of_Icc hcb)
      ((((hGc.const_mul 2).add (hBc.const_mul 2)).mono
        (hsub.trans hJab)).intervalIntegrable_of_Icc hcb)
      (fun t ht => compact_product_gradient_energy_le g (hs t (hJab (hsub ht))) hφ hcφ)
    simp only [Pi.add_apply] at h
    rw [intervalIntegral.integral_add
      (((hGc.const_mul 2).mono (hsub.trans hJab)).intervalIntegrable_of_Icc hcb)
      (((hBc.const_mul 2).mono (hsub.trans hJab)).intervalIntegrable_of_Icc hcb),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    change (∫ t in c..b, G t) ≤ A * L at hGint
    linarith only [h, hGint, hBint]
  have hmass (t : ℝ) : (∫ x, (φ x * u t x) ^ 2 ∂μ) = F t := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; ring
  have hSob := local_ricci_parabolic_sobolev g hg hn o hRic hJ hw
    (fun t _ => tsupport_mul_subset_left.trans hsupp) hcb (hsub.trans hJab)
    (fun t ht => by rw [hmass]; exact hSup t ht)
  have hmass' (t : ℝ) : (∫ x, (φ x * u t x) ^ 2 ∂riemannianVolumeMeasure I M g) = F t :=
    hmass t
  simp only [hmass'] at hSob
  have hA : 0 ≤ A := add_nonneg (div_nonneg Energy.timeCutoffDerivConstant_nonneg
    (sub_pos.mpr hac).le) (mul_nonneg (by norm_num) hK)
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hab fun t _ =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  apply hSob.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ t in c..b, P t) + (∫ t in c..b, F t) ≤ (2 * A + 2 * K + 1) * L
  linarith only [hPint, hFint]
theorem local_ricci_moser_power_step
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : ℝ → M → ℝ} {φ ψ : M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport φ ⊆ riemannianBallOf g o (1 / 2))
    {K : ℝ} (hK : 0 ≤ K) (hle : ∀ x, φ x ^ 2 ≤ ψ x ^ 2)
    (hgrad : ∀ x, normGradSqFun g φ x ≤ K * ψ x ^ 2)
    {a c b : ℝ} (hac : a < c) (hcb : c ≤ b) (hJab : Icc a b ⊆ J)
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x)
    (hφ0 : ∀ x, 0 ≤ φ x) {p : ℝ} (hp : 2 ≤ p)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    let n : ℝ := Module.finrank ℝ E
    let q := 2 + 4 / n
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let A := Energy.timeCutoffDerivConstant / (c - a) + 4 * K
    let L := ∫ t in a..b, ∫ x, ψ x ^ 2 * u t x ^ p ∂μ
    (∫ t in c..b, ∫ x, φ x ^ (2 + 4 / (n + 2)) * u t x ^ ((1 + 2 / (n + 2)) * p) ∂μ) ≤
      (2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        (((2 * A + 2 * K + 1) * L) ^ (1 + 2 / (n + 2))) := by
  let μ := riemannianVolumeMeasure I M g
  let n : ℝ := Module.finrank ℝ E
  let θ := 2 / (n + 2)
  let A := Energy.timeCutoffDerivConstant / (c - a) + 4 * K
  let D := 2 * A + 2 * K + 1
  let L := ∫ t in a..b, ∫ x, ψ x ^ 2 * u t x ^ p ∂μ
  have hab : a ≤ b := hac.le.trans hcb
  have hθ : 0 ≤ θ := by dsimp [θ, n]; positivity
  have hA : 0 ≤ A := add_nonneg
    (div_nonneg Energy.timeCutoffDerivConstant_nonneg (sub_pos.mpr hac).le)
    (mul_nonneg (by norm_num) hK)
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hD : 0 ≤ D := hA.trans hAD
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hab fun t _ =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos t (hJab ‹_›) x).le _)
  have hv := contMDiffOn_rpow_of_pos hu hpos (p / 2)
  have hpow (t : ℝ) (ht : t ∈ J) (x : M) : (u t x ^ (p / 2)) ^ 2 = u t x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos t ht x).le]
    congr 1
    norm_num
  have hmass : (∫ t in a..b, ∫ x, ψ x ^ 2 * (u t x ^ (p / 2)) ^ 2 ∂μ) = L := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hpow t (hJab ht) x])
  have hleft :
      (∫ t in c..b, ∫ x, |φ x * u t x ^ (p / 2)| ^ (2 + 4 / (n + 2)) ∂μ) =
      ∫ t in c..b, ∫ x, φ x ^ (2 + 4 / (n + 2)) *
        u t x ^ ((1 + 2 / (n + 2)) * p) ∂μ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcb] at ht
    have htJ := hJab (show t ∈ Icc a b from ⟨hac.le.trans ht.1, ht.2⟩)
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [abs_of_nonneg (mul_nonneg (hφ0 x) (Real.rpow_nonneg (hpos t htJ x).le _)),
        Real.mul_rpow (hφ0 x) (Real.rpow_nonneg (hpos t htJ x).le _),
        ← Real.rpow_mul (hpos t htJ x).le]
      congr 2
      ring
  have H := local_ricci_moser_step g hg hn o hRic hJ hv hφ hcφ hψ hcψ hsupp
    hK hle hgrad hac hcb hJab
    (fun t ht x => (Real.rpow_pos_of_pos (hpos t (hJab ht) x) _).le)
    (fun t ht x => by
      have hh := rpow_heat_subsolution_on g (S := fun _ _ => 0) hJ hu hpos
        (show 1 ≤ p / 2 by linarith) (hJab ht) x (by simpa using hheat t ht x)
      simpa using hh)
  change _ ≤ _ * (A * _) ^ θ * (D * _) at H
  rw [hmass, hleft] at H
  apply H.trans
  have hgain : (A * L) ^ θ * (D * L) ≤ (D * L) ^ (1 + θ) := by
    calc
      (A * L) ^ θ * (D * L) ≤ (D * L) ^ θ * (D * L) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mul_nonneg hA hL) (mul_le_mul_of_nonneg_right hAD hL) hθ)
          (mul_nonneg hD hL)
      _ = (D * L) ^ (1 + θ) := by
        rw [add_comm (1 : ℝ) θ, Real.rpow_add_one' (mul_nonneg hD hL)
          (by linarith : θ + 1 ≠ 0)]
  have hC : 0 ≤ 2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2 *
      (μ.real (riemannianBallOf g o (1 / 2))) ^ (2 / (2 + 4 / n) - 1) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgain hC
end DifferentialGeometry.Analysis.Parabolic
