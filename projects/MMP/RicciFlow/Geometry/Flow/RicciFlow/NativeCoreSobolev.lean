/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportUniform

/-! # Core Sobolev by finitely many smooth bands -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Smooth bands at positive dyadic levels. The same profile bounds
both finite upper sums and gives a lower sum up to the last scale. -/
def nativeSmoothBandsContract : Prop :=
  ∃ (w : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ w ∧ 1 ≤ C ∧ (∀ u, |u| ≤ 1 → w u = 0) ∧
    ∀ (r : ℝ), 0 < r → ∀ (N : ℕ) (u : ℝ),
      let l := fun j : ℕ => (2 : ℝ) ^ j * r
      let z := fun j : ℕ => l j * w (u / l j)
      (∑ j ∈ Finset.range (N + 1), (deriv w (u / l j)) ^ 2) ≤ C ∧
      (∑ j ∈ Finset.range (N + 1), z j ^ 2) ≤ C * u ^ 2 ∧
      ∀ p : ℝ, 2 < p → |u| ≤ 4 * l N →
        |u| ^ p ≤ (4 * r) ^ (p - 2) * u ^ 2 +
          (8 : ℝ) ^ (p - 2) * ∑ j ∈ Finset.range (N + 1), l j ^ (p - 2) * z j ^ 2

/-- A single constant for all metrics satisfying the indicated support estimate. -/
def nativeCoreSobolevContract (q D : ℝ) : Prop :=
  1 < q → 0 < D → ∃ S : ℝ, 0 < S ∧ ∀ g : SmoothRiemannianMetric II M,
    nativeSupportAll g (1 - 1 / q) D →
    let ν := riemannianVolumeMeasure II M g
    ∀ f : M → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
        S * ((∫ x, normGradSqFun g f x ∂ν) + ∫ x, f x ^ 2 ∂ν)

private def bandStep (x : ℝ) := Real.smoothTransition ((x ^ 2 - 1) / 3)
private def bandMid (x : ℝ) := bandStep x - bandStep (x / 8)
private def bandFun (x : ℝ) := x * bandMid x
private def bandWide (x : ℝ) := bandStep (2 * x) - bandStep (x / 16)
private def bandNarrow (x : ℝ) := bandStep (x / 2) - bandStep (x / 4)

private lemma band_smooth : ContDiff ℝ ∞ bandFun := by
  have hs : ContDiff ℝ ∞ bandStep :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      (fun x : ℝ => (x ^ 2 - 1) / 3))
  exact contDiff_id.mul (hs.sub (hs.comp (contDiff_id.div_const 8)))

private lemma step_zero {x : ℝ} (h : |x| ≤ 1) : bandStep x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x, abs_nonneg x]

private lemma step_one {x : ℝ} (h : 2 ≤ |x|) : bandStep x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs x]

private lemma step_mem (x : ℝ) : bandStep x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma band_zero {x : ℝ} (h : |x| ≤ 1) : bandFun x = 0 := by
  have h' : |x / 8| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  rw [bandFun, bandMid, step_zero h, step_zero h', sub_self, mul_zero]

private lemma band_end {x : ℝ} (h : 16 ≤ |x|) : bandFun x = 0 := by
  have h' : 2 ≤ |x / 8| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  rw [bandFun, bandMid, step_one (show 2 ≤ |x| by linarith), step_one h', sub_self, mul_zero]

private lemma band_bounds {C : ℝ} (hC : 1 ≤ C)
    (hd : ∀ x ∈ Icc (-16 : ℝ) 16, (deriv bandFun x) ^ 2 ≤ C) (x : ℝ) :
    (deriv bandFun x) ^ 2 ≤ C * bandWide x ∧ bandFun x ^ 2 ≤ x ^ 2 * bandWide x := by
  by_cases hx : |x| ∈ Icc (1 : ℝ) 16
  · obtain ⟨h, h'⟩ := hx
    have hw : bandWide x = 1 := by
      rw [bandWide, step_one, step_zero, sub_zero]
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        linarith
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    rw [hw, mul_one, mul_one, bandFun, mul_pow]
    refine ⟨hd x (abs_le.mp h'), mul_le_of_le_one_right (sq_nonneg _) ?_⟩
    unfold bandMid
    obtain ⟨h₁, h₂⟩ := step_mem x
    obtain ⟨h₃, h₄⟩ := step_mem (x / 8)
    nlinarith [sq_nonneg (bandStep x - bandStep (x / 8)),
      mul_nonneg (show 0 ≤ 1 - (bandStep x - bandStep (x / 8)) by linarith)
        (show 0 ≤ 1 + (bandStep x - bandStep (x / 8)) by linarith)]
  have he : bandFun =ᶠ[𝓝 x] fun _ => 0 := by
    rcases lt_or_ge |x| 1 with h | h
    · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact band_zero (le_of_lt hy)
    have ht : 16 < |x| := lt_of_not_ge fun ht => hx ⟨h, ht⟩
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    exact band_end (le_of_lt hy)
  have hw : 0 ≤ bandWide x := by
    apply sub_nonneg.mpr
    apply Real.smoothTransition.monotone
    nlinarith [sq_nonneg x]
  rw [he.deriv_eq, deriv_const, he.eq_of_nhds]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨mul_nonneg (zero_le_one.trans hC) hw, mul_nonneg (sq_nonneg _) hw⟩

private lemma sum_five (b : ℕ → ℝ) (hb : ∀ j, b j ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, (b j - b (j + 5))) ≤ 5 := by
  have he : (∑ j ∈ Finset.range n, (b j - b (j + 5))) +
      (b n + b (n + 1) + b (n + 2) + b (n + 3) + b (n + 4)) =
      b 0 + b 1 + b 2 + b 3 + b 4 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [add_assoc]
      ring
  linarith only [he, (hb 0).2, (hb 1).2, (hb 2).2, (hb 3).2, (hb 4).2,
    (hb n).1, (hb (n + 1)).1, (hb (n + 2)).1, (hb (n + 3)).1, (hb (n + 4)).1]

private lemma wide_sum (u r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, bandWide (u / (2 ^ j * r))) ≤ 5 := by
  let b (j : ℕ) := bandStep (2 * (u / (2 ^ j * r)))
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (sum_five b (fun _ => step_mem _) n)
  intro j _
  dsimp only [bandWide, b]
  rw [pow_add]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma narrow_sum (u r : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), bandNarrow (u / (2 ^ j * r))) =
      bandStep (u / (2 * r)) - bandStep (u / (4 * (2 ^ N * r))) := by
  let b (j : ℕ) := bandStep (u / (2 ^ j * r) / 2)
  have he (j : ℕ) : u / (2 ^ (j + 1) * r) / 2 = u / (2 ^ j * r) / 4 := by
    rw [pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hs (j : ℕ) : bandNarrow (u / (2 ^ j * r)) = b j - b (j + 1) := by
    dsimp only [bandNarrow, b]
    rw [he]
  simp only [hs, Finset.sum_range_sub']
  dsimp only [b]
  rw [he, pow_zero, one_mul, div_div, div_div, mul_comm r, mul_comm _ (4 : ℝ)]

private lemma band_power {p : ℝ} (hp : 2 < p) {u R : ℝ} (hu : |u| ≤ R) :
    |u| ^ p ≤ R ^ (p - 2) * u ^ 2 := by
  have he : |u| ^ p = |u| ^ (p - 2) * u ^ 2 := by
    conv_lhs => rw [← sub_add_cancel p 2]
    rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hu (by linarith)) (sq_nonneg _)

private lemma band_term {p l : ℝ} (hp : 2 < p) (hl : 0 < l) (u : ℝ) :
    |u| ^ p * bandNarrow (u / l) ≤
      (8 : ℝ) ^ (p - 2) * (l ^ (p - 2) * (l * bandFun (u / l)) ^ 2) := by
  have hh : |u / l| = |u| / l := by rw [abs_div, abs_of_pos hl]
  by_cases h : |u / l| ≤ 2
  · have h₁ : |u / l / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [bandNarrow, step_zero h₁]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (step_mem _).1)) (by positivity)
  by_cases h' : 8 ≤ |u / l|
  · have h₁ : 2 ≤ |u / l / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    rw [bandNarrow, step_one h₁]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (step_mem _).2)) (by positivity)
  have h₁ : |u / l / 8| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
  have h₂ : bandNarrow (u / l) ≤ 1 := sub_le_self _ (step_mem _).1 |>.trans (step_mem _).2
  have h₃ : |u| ≤ 8 * l := (div_le_iff₀ hl).mp (hh ▸ le_of_not_ge h')
  apply (mul_le_of_le_one_right (by positivity) h₂).trans
  rw [bandFun, bandMid, step_one (le_of_not_ge h), step_zero h₁, sub_zero, mul_one,
    mul_div_cancel₀ _ hl.ne', ← mul_assoc, ← Real.mul_rpow (by norm_num) hl.le]
  exact band_power hp h₃

private lemma band_low {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (u : ℝ) :
    |u| ^ p * (1 - bandStep (u / (2 * r))) ≤ (4 * r) ^ (p - 2) * u ^ 2 := by
  rcases le_total |u| (4 * r) with h | h
  · exact (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (step_mem _).1)).trans (band_power hp h)
  have hh : 2 ≤ |u / (2 * r)| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r), le_div_iff₀ (by positivity)]
    linarith
  rw [step_one hh, sub_self, mul_zero]
  positivity

/-- Use one-step differences below and five-step differences above.
The proof uses natural indices even for a single band. -/
theorem native_smooth_bands : nativeSmoothBandsContract := by
  have hc : Continuous (fun x => (deriv bandFun x) ^ 2) :=
    (band_smooth.continuous_deriv (by simp)).pow 2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-16 : ℝ) 16))
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  have hd (x : ℝ) := band_bounds hC
    (fun y hy => ((le_abs_self _).trans (hK y hy)).trans (le_max_right _ _)) x
  refine ⟨bandFun, C * 5, band_smooth, by linarith, fun _ h => band_zero h, ?_⟩
  intro r hr N u l z
  have hl (j : ℕ) : 0 < l j := by unfold l; positivity
  have hs : (∑ j ∈ Finset.range (N + 1), bandWide (u / l j)) ≤ 5 := wide_sum u r _
  refine ⟨?_, ?_, ?_⟩
  · apply (Finset.sum_le_sum (fun j _ => (hd (u / l j)).1)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs (zero_le_one.trans hC)
  · have hz (j : ℕ) : z j ^ 2 ≤ u ^ 2 * bandWide (u / l j) := by
      dsimp only [z]
      rw [mul_pow]
      apply (mul_le_mul_of_nonneg_left (hd (u / l j)).2 (sq_nonneg (l j))).trans
      rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (hl j).ne']
    apply (Finset.sum_le_sum (fun j _ => hz j)).trans
    rw [← Finset.mul_sum, mul_comm (u ^ 2)]
    exact mul_le_mul_of_nonneg_right (hs.trans (by linarith)) (sq_nonneg _)
  intro p hp hu
  have ht : bandStep (u / (4 * l N)) = 0 := by
    apply step_zero
    rw [abs_div, abs_of_pos (by have := hl N; positivity : 0 < 4 * l N)]
    exact (div_le_one (by have := hl N; positivity)).2 hu
  have ha : (∑ j ∈ Finset.range (N + 1), bandNarrow (u / l j)) =
      bandStep (u / (2 * r)) := (narrow_sum u r N).trans (by rw [show
        bandStep (u / (4 * (2 ^ N * r))) = 0 from ht, sub_zero])
  have hb := Finset.sum_le_sum (s := Finset.range (N + 1))
    (fun j _ => band_term hp (hl j) u)
  rw [← Finset.mul_sum, ha, ← Finset.mul_sum] at hb
  exact le_trans (by ring_nf; exact le_rfl) (add_le_add (band_low hp hr u) hb)

open DifferentialGeometry.Analysis
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
local notation "volG" => riemannianVolumeMeasure II M

private def scaledBand (w : ℝ → ℝ) (l u : ℝ) := l * w (u / l)

private lemma scaled_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (l : ℝ) :
    ContDiff ℝ ∞ (scaledBand w l) :=
  contDiff_const.mul (hw.comp (contDiff_id.div_const l))

private lemma scaled_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l)
    (u : ℝ) : deriv (scaledBand w l) u = deriv w (u / l) := by
  have he := (hw.differentiable (by simp) (u / l)).hasDerivAt.comp u
    ((hasDerivAt_id' u).div_const l)
  change HasDerivAt (fun x => w (x / l)) (deriv w (u / l) * (1 / l)) u at he
  exact ((he.const_mul l).deriv).trans (by field_simp)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scaled_grad (g : SmoothRiemannianMetric II M) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) {l : ℝ} (hl : 0 < l) {f : M → ℝ}
    (hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    normGradSqFun g (scaledBand w l ∘ f) x =
      deriv w (f x / l) ^ 2 * normGradSqFun g f x := by
  rw [Function.comp_def, normGradSqFun_def, gradFun_comp g
    ((scaled_smooth hw l).differentiable (by simp) _)
    (hf.mdifferentiable (by simp) x), scaled_deriv hw hl, normGradSqFun_def]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

private lemma band_integrals (g : SmoothRiemannianMetric II M)
    {f : M → ℝ} (hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f) (hs : HasCompactSupport f) :
    Integrable (normGradSqFun g f) (volG g) ∧ Integrable (fun x => f x ^ 2) (volG g) := by
  let F : C^∞⟮II, M; ℝ⟯ := ⟨f, hf⟩
  let : IsFiniteMeasureOnCompacts (volG g) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨(compact_scalar_green g (gradG g F) F hs).1,
    (hf.continuous.pow 2).integrable_of_hasCompactSupport ?_⟩
  simp only [sq]
  exact hs.mul_right

omit [T2Space M] [SigmaCompactSpace M] [IsManifold II ∞ M] [FiniteDimensional ℝ E] in
private lemma scaled_support {w : ℝ → ℝ} (hw : ∀ u, |u| ≤ 1 → w u = 0)
    {l : ℝ} (hl : 0 < l) {f : M → ℝ} (hf : Continuous f) :
    tsupport (scaledBand w l ∘ f) ⊆ {x | l / 2 < |f x|} := by
  have hs : tsupport (scaledBand w l ∘ f) ⊆ {x | l ≤ |f x|} := by
    apply closure_minimal _ (isClosed_le continuous_const hf.abs)
    intro x hx
    by_contra h
    have he : |f x| < l := lt_of_not_ge h
    apply hx
    have hb : |f x / l| ≤ 1 := by rw [abs_div, abs_of_pos hl, div_le_one hl]; exact he.le
    simp only [Function.comp_apply, scaledBand, hw _ hb, mul_zero]
  exact fun x hx => lt_of_lt_of_le (half_lt_self hl) (hs hx)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold II ∞ M] [FiniteDimensional ℝ E] in
private lemma high_subset {l : ℝ} (hl : 0 < l) (f : M → ℝ) :
    {x | l / 2 < |f x|} ⊆ tsupport f := by
  intro x hx
  apply subset_tsupport
  exact abs_pos.mp ((half_pos hl).trans hx)

private lemma band_markov (g : SmoothRiemannianMetric II M)
    {f : M → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {l p : ℝ} (hl : 0 < l) (hp : 2 < p) (hi : Integrable (fun x => |f x| ^ p) (volG g)) :
    let V := {x | l / 2 < |f x|}
    volG g V ≠ ⊤ ∧ (l / 2) ^ p * (volG g).real V ≤ ∫ x, |f x| ^ p ∂volG g := by
  intro V
  let : IsFiniteMeasureOnCompacts (volG g) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hv : volG g V ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (high_subset hl f)) hs.measure_lt_top).ne
  refine ⟨hv, ?_⟩
  have hb : IntegrableOn (fun _ : M => (l / 2) ^ p) V (volG g) := integrableOn_const hv
  have he := setIntegral_mono_on hb hi.integrableOn
    (isOpen_lt continuous_const hf.abs).measurableSet
    (fun x hx => Real.rpow_le_rpow (half_pos hl).le (le_of_lt hx) (by linarith))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at he
  exact he.trans (setIntegral_le_integral hi (ae_of_all _ fun x =>
    Real.rpow_nonneg (abs_nonneg _) _))

private lemma band_markov_power {l p σ b Y : ℝ} (hl : 0 < l) (hb : 0 ≤ b)
    (hσ : 0 < σ) (he : p * σ = p - 2) (h : (l / 2) ^ p * b ≤ Y) :
    l ^ (p - 2) * b ^ σ ≤ (2 : ℝ) ^ (p - 2) * Y ^ σ := by
  have hm := Real.rpow_le_rpow (mul_nonneg
    (Real.rpow_nonneg (half_pos hl).le p) hb) h hσ.le
  rw [Real.mul_rpow (by positivity) hb, ← Real.rpow_mul (half_pos hl).le, he,
    Real.div_rpow hl.le (by norm_num), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm (Y ^ σ)] at hm
  exact hm

private lemma scaled_estimate (g : SmoothRiemannianMetric II M) {σ D : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hA : nativeSupportAll g σ D)
    {f : M → ℝ} (hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f) (hs : HasCompactSupport f)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ u, |u| ≤ 1 → w u = 0)
    {l p : ℝ} (hl : 0 < l) (hp : 2 < p) (he : p * σ = p - 2)
    (hi : Integrable (fun x => |f x| ^ p) (volG g)) :
    let z := scaledBand w l ∘ f
    let Y := ∫ x, |f x| ^ p ∂volG g
    Integrable (normGradSqFun g z) (volG g) ∧ Integrable (fun x => z x ^ 2) (volG g) ∧
      l ^ (p - 2) * (∫ x, z x ^ 2 ∂volG g) ≤
        D * ((2 : ℝ) ^ (p - 2) * Y ^ σ) *
          ((∫ x, normGradSqFun g z x ∂volG g) + ∫ x, z x ^ 2 ∂volG g) := by
  intro z Y
  let V := {x | l / 2 < |f x|}
  have hz : ContMDiff II 𝓘(ℝ, ℝ) ∞ z := (scaled_smooth hw l).contMDiff.comp hf
  have hzV : tsupport z ⊆ V := scaled_support hw₀ hl hf.continuous
  have hc : HasCompactSupport z :=
    hs.of_isClosed_subset (isClosed_tsupport _) (hzV.trans (high_subset hl f))
  obtain ⟨hgrad, hsq⟩ := band_integrals g hz hc
  refine ⟨hgrad, hsq, ?_⟩
  obtain ⟨hfin, hm⟩ := band_markov g hf.continuous hs hl hp hi
  have hb := band_markov_power hl measureReal_nonneg hσ he hm
  have h := hA V z (isOpen_lt continuous_const hf.continuous.abs) hz hc hzV hfin
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hl.le (p - 2))).trans
  rw [← mul_assoc, mul_left_comm (l ^ (p - 2)) D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hD.le)
    (add_nonneg (integral_nonneg (normGradSqFun_nonneg g z))
      (integral_nonneg fun _ => sq_nonneg _))

private lemma band_sum_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {I : Finset ℕ} {u : ℕ → X → ℝ} {v : X → ℝ} {C : ℝ}
    (hu : ∀ i, Integrable (u i) ν) (hv : Integrable v ν)
    (h : ∀ x, (∑ i ∈ I, u i x) ≤ C * v x) :
    (∑ i ∈ I, ∫ x, u i x ∂ν) ≤ C * ∫ x, v x ∂ν := by
  rw [← integral_finsetSum _ (fun i _ => hu i), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun i _ => hu i)) (hv.const_mul C) h

private lemma band_integral_lower {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {I : Finset ℕ} {z : ℕ → X → ℝ} {f : X → ℝ} {p r : ℝ} {l : ℕ → ℝ}
    (hf : Integrable (fun x => |f x| ^ p) ν) (hs : Integrable (fun x => f x ^ 2) ν)
    (hz : ∀ i, Integrable (fun x => z i x ^ 2) ν)
    (h : ∀ x, |f x| ^ p ≤ (4 * r) ^ (p - 2) * f x ^ 2 +
      (8 : ℝ) ^ (p - 2) * ∑ j ∈ I, l j ^ (p - 2) * z j x ^ 2) :
    (∫ x, |f x| ^ p ∂ν) ≤ (4 * r) ^ (p - 2) * (∫ x, f x ^ 2 ∂ν) +
      (8 : ℝ) ^ (p - 2) * ∑ j ∈ I, l j ^ (p - 2) * ∫ x, z j x ^ 2 ∂ν := by
  have hu := integrable_finsetSum I fun i _ => (hz i).const_mul (l i ^ (p - 2))
  have hb := integral_mono hf ((hs.const_mul ((4 * r) ^ (p - 2))).add
    (hu.const_mul ((8 : ℝ) ^ (p - 2)))) h
  simp only [Pi.add_apply] at hb
  rw [integral_add (hs.const_mul _) (hu.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum I (fun i _ => (hz i).const_mul _)] at hb
  simpa only [integral_const_mul] using hb

private lemma band_upper {I : Finset ℕ} {e s a : ℕ → ℝ} {C D E X : ℝ}
    (he : (∑ j ∈ I, e j) ≤ C * E) (hs : (∑ j ∈ I, s j) ≤ C * X)
    (hD : 0 ≤ D) (h : ∀ j, a j * s j ≤ D * (e j + s j)) :
    (∑ j ∈ I, a j * s j) ≤ D * (C * (E + X)) := by
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add C]
  exact mul_le_mul_of_nonneg_left (add_le_add he hs) hD

omit [T2Space M] [SigmaCompactSpace M] [IsManifold II ∞ M] [FiniteDimensional ℝ E] in
private lemma band_last {r : ℝ} (hr : 0 < r) {f : M → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ N : ℕ, ∀ x, |f x| ≤ 4 * (2 ^ N * r) := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / r) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have ht : |f x| ≤ B := hB x hx
    have hp := (div_lt_iff₀ hr).mp hN
    exact ht.trans (hp.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    positivity

private lemma band_cancel {p q σ X E Y C D r A : ℝ}
    (hY : 0 < Y) (hE : 0 ≤ E) (hr : 0 < r) (he : r ^ (p - 2) = Y ^ σ)
    (hσ : 1 - σ = 1 / q)
    (hu : A ≤ D * ((2 : ℝ) ^ (p - 2) * Y ^ σ) * (C * (E + X)))
    (hl : Y ≤ (4 * r) ^ (p - 2) * X + (8 : ℝ) ^ (p - 2) * A) :
    Y ^ (1 / q) ≤ ((4 : ℝ) ^ (p - 2) +
      (8 : ℝ) ^ (p - 2) * D * (2 : ℝ) ^ (p - 2) * C) * (E + X) := by
  rw [Real.mul_rpow (by norm_num) hr.le, he] at hl
  rw [← hσ, Real.rpow_sub hY, Real.rpow_one, div_le_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (8 : ℝ) ^ (p - 2) by positivity)
  have h₂ : 0 ≤ (4 : ℝ) ^ (p - 2) * Y ^ σ * E := by positivity
  linarith only [h₁, h₂, hl]

private lemma band_test_int (g : SmoothRiemannianMetric II M) {p : ℝ} (hp : 0 < p)
    {f : M → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => |f x| ^ p) (volG g) := by
  let : IsFiniteMeasureOnCompacts (volG g) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply (hf.abs.rpow_const (fun x => Or.inr hp.le)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro x hx
  by_contra h
  apply hx
  change |f x| ^ p = 0
  rw [image_eq_zero_of_notMem_tsupport h, abs_zero, Real.zero_rpow hp.ne']

/-- Compact-core Sobolev at the exact support exponent. The constants
are independent of the choice of metric in the support estimate. -/
theorem native_core_sobolev (q D : ℝ) :
    nativeCoreSobolevContract (E := E) (M := M) q D := by
  intro hq hD
  let p := 2 * q
  let σ := 1 - 1 / q
  have hp : 2 < p := by unfold p; linarith
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hσ : 0 < σ := sub_pos.mpr ((div_lt_one hq₀).mpr hq)
  have he : p * σ = p - 2 := by unfold σ p; field_simp
  obtain ⟨w, C, hw, hC, hw₀, hbands⟩ := native_smooth_bands
  let S := (4 : ℝ) ^ (p - 2) + (8 : ℝ) ^ (p - 2) * D * (2 : ℝ) ^ (p - 2) * C
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hS : 0 < S := by unfold S; positivity
  refine ⟨S, hS, ?_⟩
  intro g hA ν f hf hs
  have hi := band_test_int g hp₀ hf.continuous hs
  have hE : 0 ≤ ∫ x, normGradSqFun g f x ∂ν :=
    integral_nonneg (normGradSqFun_nonneg g f)
  let Y := ∫ x, |f x| ^ p ∂ν
  have hY : 0 ≤ Y := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  change Y ^ (1 / q) ≤ _
  rcases hY.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by positivity : 1 / q ≠ 0)]
    exact mul_nonneg hS.le (add_nonneg hE (integral_nonneg fun _ => sq_nonneg _))
  let r := Y ^ (1 / p)
  have hr : 0 < r := by unfold r; positivity
  have hrp : r ^ (p - 2) = Y ^ σ := by
    unfold r
    rw [← Real.rpow_mul h.le, ← he, ← mul_assoc, one_div_mul_cancel hp₀.ne', one_mul]
  obtain ⟨N, hN⟩ := band_last hr hf.continuous hs
  let l (j : ℕ) := 2 ^ j * r
  have hl (j : ℕ) : 0 < l j := by unfold l; positivity
  let z (j : ℕ) := scaledBand w (l j) ∘ f
  have hz (j : ℕ) := scaled_estimate g hσ hD hA hf hs hw hw₀ (hl j) hp he hi
  obtain ⟨hgrad, hsq⟩ := band_integrals g hf hs
  let I := Finset.range (N + 1)
  have hg := band_sum_integral (I := I) (C := C) (u := fun j => normGradSqFun g (z j))
    (fun j => (hz j).1) hgrad (by
      intro x
      simp only [z, scaled_grad g hw (hl _) hf, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hbands r hr N (f x)).1 (normGradSqFun_nonneg g f x))
  have hx := band_sum_integral (I := I) (C := C) (u := fun j x => z j x ^ 2)
    (fun j => (hz j).2.1) hsq (fun x => (hbands r hr N (f x)).2.1)
  have hu := band_upper (a := fun j => l j ^ (p - 2)) hg hx
    (show 0 ≤ D * ((2 : ℝ) ^ (p - 2) * Y ^ σ) by positivity) (fun j => (hz j).2.2)
  have hlo := band_integral_lower (I := I) (z := z) (r := r) (l := l)
    hi hsq (fun j => (hz j).2.1) (fun x => (hbands r hr N (f x)).2.2 p hp (hN x))
  exact band_cancel h hE hr hrp (by unfold σ; ring) hu hlo

end DifferentialGeometry.PDE.RicciFlow
end
