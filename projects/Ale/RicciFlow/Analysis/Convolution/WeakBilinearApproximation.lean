/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convolution.WeakDifference
import RicciFlow.Analysis.Convolution.BilinearMollification
import RicciFlow.Analysis.Calculus.CoframeRadialVariation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Actual smooth approximations for an antisymmetric weak bilinear equation

The test equation controls the antisymmetric derivative only. Actual normalized
convolutions produce smooth approximations whose full bilinear defects vanish
uniformly. No individual weak derivative or Lie group is assumed.
-/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology Convolution ContDiff
namespace MeasureTheory
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure P} [μ.IsAddHaarMeasure]

private def defectMap (B : E →L[ℝ] E →L[ℝ] E)
    (omega : P → P →L[ℝ] E) (x : P) : P →L[ℝ] P →L[ℝ] E :=
  fderiv ℝ omega x - (fderiv ℝ omega x).flip + B.bilinearComp (omega x) (omega x)

omit [CompleteSpace E] in
private theorem defectMap_convolution
    (B : E →L[ℝ] E →L[ℝ] E) {omega : P → P →L[ℝ] E}
    (homega : Continuous omega) {U : Set P}
    (hweak : ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
        ∫ y, φ y • B (omega y u) (omega y v) ∂μ)
    {κ : P → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : P)
    (hsupport : ∀ y, x - y ∈ tsupport κ → y ∈ U) :
    defectMap B (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x =
      B.bilinearComp ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x)
        ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x) -
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (fun y => B.bilinearComp (omega y) (omega y))) x := by
  let q : P → P →L[ℝ] P →L[ℝ] E := fun y => B.bilinearComp (omega y) (omega y)
  have hq : Continuous q := B.continuous_bilinearComp_diagonal.comp homega
  ext u v
  have he := fderiv_convolution_alternating_of_weak_equation homega.locallyIntegrable
    (h := fun y => -B (omega y u) (omega y v)) u v
    (fun φ hφ hφc hφU => by
      simpa only [smul_neg, integral_neg, neg_neg] using hweak u v φ hφ hφc hφU)
    hκ hc x hsupport
  change fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u v -
      fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v u + _ =
        B ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u)
          ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v) -
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] q) x u v
  rw [he, convolution_clm_apply hκ.continuous hc hq.locallyIntegrable x u,
    convolution_clm_apply hκ.continuous hc
      (hq.clm_apply continuous_const).locallyIntegrable x v]
  simp only [convolution_lsmul, smul_neg, integral_neg]
  change -(∫ y, κ y • B (omega (x - y) u) (omega (x - y) v) ∂μ) + _ = _
  simp only [q, ContinuousLinearMap.bilinearComp_apply]
  abel

private theorem defectMap_tendsto
    (B : E →L[ℝ] E →L[ℝ] E) {omega : P → P →L[ℝ] E}
    (homega : Continuous omega) (hc : HasCompactSupport omega) {U : Set P}
    (hweak : ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
        ∫ y, φ y • B (omega y u) (omega y v) ∂μ)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : P)}
    (hr : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {K : Set P} (hK : IsCompact K)
    (hsupport : ∀ i, ∀ x ∈ K, ∀ y, x - y ∈ tsupport ((φ i).normed μ) → y ∈ U) :
    TendstoUniformlyOn
      (fun i => defectMap B ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega))
      (fun _ => 0) l K := by
  have h := ContDiffBump.tendstoUniformlyOn_bilinear_commutator (μ := μ) B homega hc hr hK
  apply h.congr
  exact Eventually.of_forall fun i x hx =>
    (defectMap_convolution B homega hweak (φ i).contDiff_normed
      (φ i).hasCompactSupport_normed x (hsupport i x hx)).symm

/-- Continuous compactly supported coefficients satisfying the antisymmetric
weak bilinear equation have genuine globally smooth approximations, a common
coefficient bound, and actual defects at most `(n+1)⁻¹ ‖u‖ ‖v‖` on the smaller ball.
No skew or Jacobi hypothesis on the bilinear map is needed for this analysis. -/
theorem exists_smooth_approximation_of_weak_bilinear_equation
    (B : E →L[ℝ] E →L[ℝ] E)
    {omega : P → P →L[ℝ] E} (homega : Continuous omega) (hc : HasCompactSupport omega)
    {R : ℝ} (hR : 0 < R)
    (hweak : ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : P) (2 * R) →
      (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
        ∫ y, φ y • B (omega y u) (omega y v) ∂μ) :
    ∃ M ≥ 0, ∃ a : ℕ → P → P →L[ℝ] E,
      (∀ n, ContDiff ℝ ∞ (a n)) ∧ (∀ n x, ‖a n x‖ ≤ M) ∧
      TendstoUniformly a omega atTop ∧
      ∀ n, ∀ x ∈ ball (0 : P) R, ∀ u v : P,
        ‖LocalCoframe.radialDefect B (a n) x u v‖ ≤
          (1 / ((n : ℝ) + 1)) * ‖u‖ * ‖v‖ := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ : ℕ → ℝ := fun n => (R / 2) * δ n
  have hρ (n : ℕ) : 0 < ρ n := mul_pos (half_pos hR) (hδ n)
  have hρle (n : ℕ) : ρ n ≤ R / 2 := mul_le_of_le_one_right (half_pos hR).le (hδle n)
  let φ : ℕ → ContDiffBump (0 : P) := fun n =>
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  have hφlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul (R / 2)
  have hsupport (n : ℕ) (x : P) (hx : x ∈ closedBall (0 : P) R) (y : P)
      (hy : x - y ∈ tsupport ((φ n).normed μ)) : y ∈ ball (0 : P) (2 * R) := by
    have hxy : dist y x ≤ ρ n := by
      simpa only [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right,
        dist_eq_norm, norm_sub_rev, sub_zero] using hy
    rw [mem_ball]
    calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ ρ n + R := add_le_add hxy hx
      _ ≤ R / 2 + R := by linarith [hρle n]
      _ < 2 * R := by linarith
  let b : ℕ → P → P →L[ℝ] E := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed homega.locallyIntegrable
  have hconv : TendstoUniformly b omega atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hφlim
      (hc.uniformContinuous_of_continuous homega)
  have hdefconv := defectMap_tendsto B
    homega hc hweak hφlim (isCompact_closedBall (0 : P) R) hsupport
  have hchoose (n : ℕ) : ∃ k : ℕ,
      (∀ x, dist (omega x) (b k x) < δ n) ∧
      ∀ x ∈ closedBall (0 : P) R,
        ‖defectMap B (b k) x‖ < δ n := by
    obtain ⟨k, hk, hk'⟩ := ((Metric.tendstoUniformly_iff.mp hconv (δ n) (hδ n)).and
      (Metric.tendstoUniformlyOn_iff.mp hdefconv (δ n) (hδ n))).exists
    exact ⟨k, hk, fun x hx => by simpa only [dist_zero_left] using hk' x hx⟩
  choose j hj hjdef using hchoose
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous homega
  have hC0 : 0 ≤ C := (norm_nonneg (omega 0)).trans (hC 0)
  refine ⟨C + 1, by positivity, (fun n => b (j n)), (fun n => hb (j n)), ?_, ?_, ?_⟩
  · intro n x
    calc
      ‖b (j n) x‖ = ‖(b (j n) x - omega x) + omega x‖ := by rw [sub_add_cancel]
      _ ≤ ‖b (j n) x - omega x‖ + ‖omega x‖ := norm_add_le _ _
      _ ≤ δ n + C := add_le_add
        (by simpa only [dist_eq_norm, norm_sub_rev] using (hj n x).le) (hC x)
      _ ≤ C + 1 := by linarith [hδle n]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hδlim (gt_mem_nhds hε)] with n hn
    intro x
    exact (hj n x).trans hn
  · intro n x hx u v
    change ‖defectMap B (b (j n)) x u v‖ ≤ _
    exact ((defectMap B (b (j n)) x).le_opNorm₂ u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hjdef n x (ball_subset_closedBall hx)).le (norm_nonneg u))
        (norm_nonneg v))

end MeasureTheory
