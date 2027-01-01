/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RicciMoserStep
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Cutoff
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

/-!
# Summed local parabolic Moser iteration

The heat equation and quantitative cutoff bounds imply every recurrence step.
The geometric exponent sequence has effective dimension `dim + 2`; the explicit
iteration cost is summable and gives a uniform bound for all localized moments.
The companion `RicciMoserCutoffs` module constructs the required cutoff sequence
from actual complete Ricci geometry. Pointwise passage to the limit is separate.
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
open Moser
omit [I.Boundaryless] [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem compact_power_moment_regular
    (g : SmoothRiemannianMetric I M) {φ : M → ℝ} {u : ℝ → M → ℝ} {J : Set ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ContinuousOn (fun t => ∫ x, φ x ^ r * u t x ^ p
      ∂riemannianVolumeMeasure I M g) J ∧
    ∀ t ∈ J, Integrable (fun x => φ x ^ r * u t x ^ p)
      (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hφr := hφ.continuous.rpow_const (fun _ => Or.inr hr.le)
  have hcr : HasCompactSupport (fun x => φ x ^ r) :=
    hc.comp_left (g := fun x : ℝ => x ^ r) (by rw [Real.zero_rpow hr.ne'])
  constructor
  · apply continuousOn_integral_of_compact_support hc
      ((hφr.comp continuous_snd).continuousOn.mul
        (hu.continuousOn.rpow_const (fun z hz => Or.inl (hpos z.1 hz.1 z.2).ne')))
    intro t x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hr.ne', zero_mul]
  · intro t ht
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
      rw [← contMDiffOn_univ]
      exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
    exact (hφr.mul (hs.continuous.rpow_const (fun x => Or.inl (hpos t ht x).ne')))
      |>.integrable_of_hasCompactSupport hcr.mul_right

theorem local_ricci_moser_iteration_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {χ : ℕ → M → ℝ} (hχ : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ k))
    (hc : ∀ k, HasCompactSupport (χ k))
    (hsupp : ∀ k, tsupport (χ k) ⊆ riemannianBallOf g o (1 / 2))
    (hrange : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ k x, χ (k + 1) x ^ 2 ≤ χ k x ^ 2)
    (hpower : ∀ k x (p : ℝ), χ (k + 2) x ^ 2 ≤ χ (k + 1) x ^ p)
    {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ k x, normGradSqFun g (χ (k + 1)) x ≤ K * 4 ^ k * χ k x ^ 2)
    {u : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x)
    {a τ b p₀ : ℝ} (haτ : a < τ) (hτb : τ ≤ b) (hp₀ : 2 ≤ p₀)
    (hJab : Icc a b ⊆ J)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    let d := Module.finrank ℝ E + 2
    let μ := riemannianVolumeMeasure I M g
    let n : ℝ := Module.finrank ℝ E
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let C := max 1 (2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2 *
      V ^ (2 / (2 + 4 / n) - 1))
    let D := max 1 (4 * Energy.timeCutoffDerivConstant / (τ - a) + 10 * K + 1)
    let L := fun k => ∫ t in moserTimeLevel a τ k..b,
      ∫ x, χ (2 * k) x ^ 2 * u t x ^ parabolicMoserExponent d p₀ k ∂μ
    ∀ k, L k ^ (1 / parabolicMoserExponent d p₀ k) ≤
      Real.exp (∑' j, moserIterationCost (parabolicMoserDecay d)
        ((parabolicMoserDecay d * Real.log C + Real.log D) / p₀)
        (Real.log 16 / p₀) j) * L 0 ^ (1 / p₀) := by
  let d := Module.finrank ℝ E + 2
  let : NeZero d := ⟨by dsimp [d]; omega⟩
  let μ := riemannianVolumeMeasure I M g
  let n : ℝ := Module.finrank ℝ E
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let C₀ := 2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2 *
    V ^ (2 / (2 + 4 / n) - 1)
  let C := max 1 C₀
  let D := max 1 (4 * Energy.timeCutoffDerivConstant / (τ - a) + 10 * K + 1)
  let p := parabolicMoserExponent d p₀
  let α := parabolicMoserGain d
  let t := moserTimeLevel a τ
  let L := fun k => ∫ s in t k..b, ∫ x, χ (2 * k) x ^ 2 * u s x ^ p k ∂μ
  have hp0 : 0 < p₀ := by linarith
  have ht (k : ℕ) : a ≤ t k ∧ t k < τ :=
    ⟨moserTimeLevel_le haτ k, moserTimeLevel_lt haτ k⟩
  have hJk (k : ℕ) : Icc (t k) b ⊆ J :=
    fun s hs => hJab ⟨(ht k).1.trans hs.1, hs.2⟩
  have hLn (k : ℕ) : 0 ≤ L k := intervalIntegral.integral_nonneg
    ((ht k).2.le.trans hτb) fun s hs => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos s (hJk k hs) x).le _)
  have hC : 1 ≤ C := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hstep (k : ℕ) : L (k + 1) ≤ C * ((D * 16 ^ k) * L k) ^ α := by
    let Kk := K * 4 ^ (2 * k)
    let Ak := Energy.timeCutoffDerivConstant / (t (k + 1) - t k) + 4 * Kk
    let Dk := 2 * Ak + 2 * Kk + 1
    have hp : 2 ≤ p k := hp₀.trans (by
      have h := (parabolicMoserExponent_strictMono d hp0).monotone (Nat.zero_le k)
      simpa only [parabolicMoserExponent_zero] using h)
    have htime : t k < t (k + 1) := moserTimeLevel_lt_succ haτ k
    have hKk : 0 ≤ Kk := mul_nonneg hK (pow_nonneg (by norm_num) _)
    have hAk : 0 ≤ Ak := add_nonneg
      (div_nonneg Energy.timeCutoffDerivConstant_nonneg (sub_pos.mpr htime).le)
      (mul_nonneg (by norm_num) hKk)
    have hDk : 0 ≤ Dk := by dsimp [Dk]; positivity
    have hα : 0 < α := parabolicMoserGain_pos d
    have hde : (d : ℝ) = n + 2 := by simp [d, n]
    have hpe : α * p k = p (k + 1) := (parabolicMoserExponent_succ d p₀ k).symm
    have H := local_ricci_moser_power_step g hg hn o hRic hJ hu
      (hχ (2 * k + 1)) (hc (2 * k + 1)) (hχ (2 * k)) (hc (2 * k))
      (hsupp (2 * k + 1)) hKk (hmono (2 * k)) (hgrad (2 * k))
      htime ((ht (k + 1)).2.le.trans hτb) (hJk k) hpos
      (fun x => (hrange (2 * k + 1) x).1) hp
      (fun s hs => hheat s ⟨(ht k).1.trans hs.1, hs.2⟩)
    change _ ≤ C₀ * (Dk * L k) ^ (1 + 2 / (n + 2)) at H
    have hαeq : 1 + 2 / (n + 2) = α := by dsimp [α, parabolicMoserGain]; rw [hde]
    rw [hαeq, hpe] at H
    have hcmp : L (k + 1) ≤
        ∫ s in t (k + 1)..b, ∫ x, χ (2 * k + 1) x ^ (2 + 4 / (n + 2)) *
          u s x ^ p (k + 1) ∂μ := by
      obtain ⟨hleft, hli⟩ := compact_power_moment_regular g (hχ (2 * (k + 1)))
        (hc (2 * (k + 1))) hu hpos (by norm_num : (0 : ℝ) < 2) (p (k + 1))
      obtain ⟨hright, hri⟩ := compact_power_moment_regular g (hχ (2 * k + 1))
        (hc (2 * k + 1)) hu hpos
        (by dsimp [n]; positivity : 0 < 2 + 4 / (n + 2)) (p (k + 1))
      simp only [Real.rpow_two] at hleft hli
      apply intervalIntegral.integral_mono_on ((ht (k + 1)).2.le.trans hτb)
        ((hleft.mono (hJk (k + 1))).intervalIntegrable_of_Icc
          ((ht (k + 1)).2.le.trans hτb))
        ((hright.mono (hJk (k + 1))).intervalIntegrable_of_Icc
          ((ht (k + 1)).2.le.trans hτb))
      intro s hs
      apply integral_mono (hli s (hJk (k + 1) hs)) (hri s (hJk (k + 1) hs))
      exact fun x => mul_le_mul_of_nonneg_right
        (by simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using
          hpower (2 * k) x (2 + 4 / (n + 2)))
        (Real.rpow_nonneg (hpos s (hJk (k + 1) hs) x).le _)
    have hwidth : Energy.timeCutoffDerivConstant / (t (k + 1) - t k) ≤
        (2 * Energy.timeCutoffDerivConstant / (τ - a)) * 16 ^ k := by
      dsimp only [t]
      rw [moserTimeLevel_succ_sub, div_eq_mul_inv, moserTimeWidth_inv, pow_succ]
      have hpow : (2 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hcoeff : 0 ≤ 2 * Energy.timeCutoffDerivConstant / (τ - a) := by
        exact div_nonneg (mul_nonneg (by norm_num) Energy.timeCutoffDerivConstant_nonneg)
          (sub_pos.mpr haτ).le
      convert mul_le_mul_of_nonneg_left hpow hcoeff using 1; ring
    have hDkle : Dk ≤ D * 16 ^ k := by
      have hk : Kk = K * 16 ^ k := by dsimp [Kk]; norm_num [pow_mul]
      have hpow : 1 ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hDD := mul_le_mul_of_nonneg_right (le_max_right 1
        (4 * Energy.timeCutoffDerivConstant / (τ - a) + 10 * K + 1))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k)
      dsimp only [Dk, Ak]
      rw [hk]
      dsimp only [D] at hDD ⊢
      simp only [div_eq_mul_inv] at hwidth hDD ⊢
      nlinarith only [hwidth, hpow, hDD]
    exact hcmp.trans (H.trans (mul_le_mul (le_max_right 1 C₀)
      (Real.rpow_le_rpow (mul_nonneg hDk (hLn k))
        (mul_le_mul_of_nonneg_right hDkle (hLn k)) hα.le)
      (Real.rpow_nonneg (mul_nonneg hDk (hLn k)) _) (zero_le_one.trans hC)))
  dsimp only at ⊢
  intro k
  have H := moser_iteration_bound (X := fun j => L j ^ (1 / p j))
    (Real.rpow_nonneg (hLn 0) _)
    (parabolicMoserDecay_pos d).le (parabolicMoserDecay_lt_one d)
    (div_nonneg (add_nonneg
      (mul_nonneg (parabolicMoserDecay_pos d).le (Real.log_nonneg hC))
      (Real.log_nonneg hD)) hp0.le)
    (div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num)) hp0.le)
    (fun j => normalized_moser_step d hp0 hC hD (hLn j) (hLn (j + 1)) j (hstep j)) k
  simpa only [L, p, t, d, C, C₀, D, V, n, μ, parabolicMoserExponent_zero] using H
end DifferentialGeometry.Analysis.Parabolic
