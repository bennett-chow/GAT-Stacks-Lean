/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianAdjoint
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Gaussian radial cutoff exhaustion

Source: `VolumeDichotomy02.tex`, paragraph after `eq:partition`.
The radial adjoint has three explicit derivative-error terms. This file proves
convergence of its dual pairings from ordinary weighted integrability. The
paired function need not have classical second derivatives. The radial formula
is identified with the native geometric adjoint, and a concrete sequence of
compact smooth tests passes distributional inequalities to the Gaussian.
No calibration estimate is an assumption here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy

/-- The explicit adjoint density of the radial test `χ(f/L) exp(-f/T)` after
using `Δf=2-S` and `|∇f|²=f-S`. The functions `dχ` and `ddχ` are its first
and second cutoff derivatives. -/
def gaussianCutoffTranspose {X : Type*} (f S : X → ℝ)
    (χ dχ ddχ : ℝ → ℝ) (T L : ℝ) (x : X) : ℝ :=
  χ (f x / L) * gaussianTranspose f S T x -
    (dχ (f x / L) / L) * gaussianWeight f T x * (2 - S x) -
    (ddχ (f x / L) / L ^ 2) * gaussianWeight f T x * (f x - S x) -
    (1 - 2 / T) * (dχ (f x / L) / L) * gaussianWeight f T x * (f x - S x)

/-- Bounded measurable multipliers converging pointwise can be passed through
an integrable density; integrability of every intermediate pairing is retained. -/
theorem integral_bounded_multiplier_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ)
    (hg : Integrable g μ) (a : ℕ → X → ℝ) {C l : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hbound : ∀ n x, |a n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 l)) :
    (∀ n, Integrable (fun x => a n x * g x) μ) ∧
      Tendsto (fun n => ∫ x, a n x * g x ∂μ) atTop (𝓝 (l * ∫ x, g x ∂μ)) := by
  have hi (n : ℕ) : Integrable (fun x => a n x * g x) μ := by
    apply (hg.abs.const_mul C).mono' ((ha n).mul hg.aestronglyMeasurable)
    filter_upwards with x
    change |a n x * g x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound n x) (abs_nonneg _)
  refine ⟨hi, ?_⟩
  have ht := tendsto_integral_of_dominated_convergence (fun x => C * |g x|)
    (fun n => (hi n).aestronglyMeasurable) (hg.abs.const_mul C)
    (fun n => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound n x) (abs_nonneg _))
    (Filter.Eventually.of_forall fun x => (hlim x).mul_const (g x))
  simpa only [integral_const_mul] using ht

/-- A bounded continuous radial profile at the scales `n+1` has convergent
pairings. Multiplication by inverse powers of the scale makes the limit zero. -/
theorem integral_radial_profile_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ)
    (hf : Measurable f) (hg : Integrable g μ) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) {C : ℝ} (hb : ∀ z, |ψ z| ≤ C) (k : ℕ) :
    (∀ n : ℕ, Integrable
      (fun x => (ψ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^k) * g x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x,
        (ψ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^k) * g x ∂μ) atTop
        (𝓝 ((ψ 0 * (0 : ℝ)^k) * ∫ x, g x ∂μ)) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n+1 : ℕ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply integral_bounded_multiplier_tendsto μ g hg
  · intro n
    exact ((hψ.measurable.comp (hf.div_const _)).div_const _).aestronglyMeasurable
  · intro n x
    have hn : (1 : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hpow : (1 : ℝ) ≤ (n+1 : ℕ)^k := one_le_pow₀ hn
    rw [abs_div, abs_of_nonneg (le_trans zero_le_one hpow)]
    exact (div_le_self (abs_nonneg _) hpow).trans (hb _)
  · intro x
    have hx : Tendsto (fun n : ℕ => f x / (n+1 : ℕ)) atTop (𝓝 0) := by
      simpa only [mul_zero, one_div, div_eq_mul_inv, one_mul] using hinv.const_mul (f x)
    have h := (hψ.continuousAt.tendsto.comp hx).mul (hinv.pow k)
    simpa only [div_pow, one_pow, one_div, div_eq_mul_inv, one_mul, inv_pow,
      Function.comp_apply] using h

/-- The three weighted integrability clauses imply integrability of the
explicit uncut adjoint density, by its affine dependence on `f` and `S`. -/
theorem integrable_gaussianTranspose_of_weighted_moments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ) (T : ℝ)
    (hF : Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hfF : Integrable (fun x => f x * F x * gaussianWeight f T x) μ)
    (hSF : Integrable (fun x => S x * F x * gaussianWeight f T x) μ) :
    Integrable (fun x => F x * gaussianTranspose f S T x) μ := by
  convert ((hF.const_mul (1 - 2 * (1 - T⁻¹))).add
    (hfF.const_mul ((1 - T⁻¹) * T⁻¹))).add
      (hSF.const_mul (-1 + (1 - T⁻¹)^2)) using 1
  ext x
  dsimp [gaussianTranspose]
  ring

/-- All cutoff derivative errors vanish and the dual Gaussian pairing converges.
The bounded continuous profiles include the first and second cutoff derivatives.
No differentiability of `F` is needed. Thus this applies, in particular, to the
locally Lipschitz weights used for calibration. -/
theorem gaussianCutoffTranspose_pairing_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ) (T : ℝ)
    (hf : Measurable f)
    (hF : Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hfF : Integrable (fun x => f x * F x * gaussianWeight f T x) μ)
    (hSF : Integrable (fun x => S x * F x * gaussianWeight f T x) μ)
    (χ dχ ddχ : ℝ → ℝ) (hχ : Continuous χ) (hdχ : Continuous dχ)
    (hddχ : Continuous ddχ) (hχ0 : χ 0 = 1)
    {C : ℝ} (hbχ : ∀ z, |χ z| ≤ C) (hbdχ : ∀ z, |dχ z| ≤ C)
    (hbddχ : ∀ z, |ddχ z| ≤ C) :
    (∀ n : ℕ, Integrable
      (fun x => F x * gaussianCutoffTranspose f S χ dχ ddχ T (n+1 : ℕ) x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x,
        F x * gaussianCutoffTranspose f S χ dχ ddχ T (n+1 : ℕ) x ∂μ)
        atTop (𝓝 (transposePairing μ f S F T)) := by
  let G := fun x => F x * gaussianTranspose f S T x
  let A := fun x => F x * gaussianWeight f T x * (2 - S x)
  let B := fun x => F x * gaussianWeight f T x * (f x - S x)
  have hG : Integrable G μ := integrable_gaussianTranspose_of_weighted_moments μ f S F T
    hF hfF hSF
  have hA : Integrable A μ := by
    convert (hF.const_mul 2).sub hSF using 1
    ext x
    dsimp [A]
    ring
  have hB : Integrable B μ := by
    convert hfF.sub hSF using 1
    ext x
    dsimp [B]
    ring
  have h₀ := integral_radial_profile_tendsto μ f G hf hG χ hχ hbχ 0
  have h₁ := integral_radial_profile_tendsto μ f A hf hA dχ hdχ hbdχ 1
  have h₂ := integral_radial_profile_tendsto μ f B hf hB ddχ hddχ hbddχ 2
  have h₃ := integral_radial_profile_tendsto μ f B hf hB dχ hdχ hbdχ 1
  let P := fun (n : ℕ) x =>
    χ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^0 * G x -
    dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * A x -
    ddχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^2 * B x -
    (1 - 2/T) * (dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * B x)
  have hP (n : ℕ) : Integrable (P n) μ :=
    (((h₀.1 n).sub (h₁.1 n)).sub (h₂.1 n)).sub ((h₃.1 n).const_mul (1 - 2/T))
  have heq (n : ℕ) : (fun x =>
      F x * gaussianCutoffTranspose f S χ dχ ddχ T (n+1 : ℕ) x) = P n := by
    ext x
    dsimp [gaussianCutoffTranspose, P, G, A, B]
    ring
  refine ⟨fun n => (heq n).symm ▸ hP n, ?_⟩
  have ht := ((h₀.2.sub h₁.2).sub h₂.2).sub (h₃.2.const_mul (1 - 2/T))
  simp only [pow_zero, pow_one, zero_pow (by norm_num : (1 : ℕ) ≠ 0),
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul, sub_zero, hχ0, one_mul] at ht
  have hsplit (n : ℕ) : (∫ x, P n x ∂μ) =
      (∫ x, χ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^0 * G x ∂μ) -
      (∫ x, dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * A x ∂μ) -
      (∫ x, ddχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^2 * B x ∂μ) -
      (1 - 2/T) * (∫ x, dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * B x ∂μ) := by
    dsimp [P]
    rw [integral_sub
      (f := fun x => χ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^0 * G x -
        dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * A x -
        ddχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^2 * B x)
      (((h₀.1 n).sub (h₁.1 n)).sub (h₂.1 n)) ((h₃.1 n).const_mul (1 - 2/T)),
      integral_sub
        (f := fun x => χ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^0 * G x -
          dχ (f x / (n+1 : ℕ)) / (n+1 : ℕ)^1 * A x)
        ((h₀.1 n).sub (h₁.1 n)) (h₂.1 n),
      integral_sub (h₀.1 n) (h₁.1 n), integral_const_mul]
  convert ht using 1
  · funext n
    rw [heq n, hsplit n]
    simp
  · rfl

/-- The cutoff convergence theorem with its actual first and second derivatives. -/
theorem gaussianCutoff_deriv_pairing_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ) (T : ℝ)
    (hf : Measurable f)
    (hF : Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hfF : Integrable (fun x => f x * F x * gaussianWeight f T x) μ)
    (hSF : Integrable (fun x => S x * F x * gaussianWeight f T x) μ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    {C : ℝ} (hbχ : ∀ z, |χ z| ≤ C) (hbdχ : ∀ z, |deriv χ z| ≤ C)
    (hbddχ : ∀ z, |deriv (deriv χ) z| ≤ C) :
    (∀ n : ℕ, Integrable (fun x => F x *
      gaussianCutoffTranspose f S χ (deriv χ) (deriv (deriv χ)) T (n+1 : ℕ) x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x, F x *
        gaussianCutoffTranspose f S χ (deriv χ) (deriv (deriv χ)) T (n+1 : ℕ) x ∂μ)
        atTop (𝓝 (transposePairing μ f S F T)) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  exact gaussianCutoffTranspose_pairing_tendsto μ f S F T hf hF hfF hSF
    χ (deriv χ) (deriv (deriv χ)) hχ.continuous hd.continuous
    (hd.continuous_deriv (by simp)) hχ0 hbχ hbdχ hbddχ

/-- One first weighted norm moment supplies every density needed by the radial
exhaustion theorem. This only uses nonnegativity of potential and scalar. -/
theorem gaussian_weighted_moments_of_norm_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ) (T : ℝ)
    (hf : Measurable f) (hS : Measurable S) (hF : Measurable F)
    (hf0 : ∀ x, 0 ≤ f x) (hS0 : ∀ x, 0 ≤ S x)
    (hi : Integrable (fun x => (1 + f x + S x) * |F x| * gaussianWeight f T x) μ) :
    Integrable (fun x => F x * gaussianWeight f T x) μ ∧
      Integrable (fun x => f x * F x * gaussianWeight f T x) μ ∧
        Integrable (fun x => S x * F x * gaussianWeight f T x) μ := by
  have hw : Measurable (gaussianWeight f T) := (hf.neg.div_const T).exp
  have hw0 (x : X) : 0 ≤ gaussianWeight f T x := (Real.exp_pos _).le
  have hdom (a : X → ℝ) (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
      (ha_le : ∀ x, a x ≤ 1 + f x + S x) :
      Integrable (fun x => a x * F x * gaussianWeight f T x) μ := by
    apply hi.mono' ((ha.mul hF).mul hw).aestronglyMeasurable
    filter_upwards with x
    change ‖a x * F x * gaussianWeight f T x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha0 x),
      abs_of_nonneg (hw0 x)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ha_le x) (abs_nonneg _)) (hw0 x)
  refine ⟨?_, hdom f hf hf0 (fun x => by linarith [hS0 x]),
    hdom S hS hS0 (fun x => by linarith [hf0 x])⟩
  simpa only [one_mul] using hdom (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun x => by linarith [hf0 x, hS0 x])

/-- If the potential sublevel is compact and the radial cutoff vanishes above
two, the Gaussian radial test really has compact support. -/
theorem gaussianRadialTest_hasCompactSupport
    {X : Type*} [TopologicalSpace X] [T2Space X] (f : X → ℝ) (χ : ℝ → ℝ) (T : ℝ)
    {L : ℝ} (hL : 0 < L) (hcompact : IsCompact {x | f x ≤ 2 * L})
    (hχzero : ∀ z, 2 ≤ z → χ z = 0) :
    HasCompactSupport (fun x => χ (f x / L) * gaussianWeight f T x) := by
  apply HasCompactSupport.of_support_subset_isCompact hcompact
  intro x hx
  change f x ≤ 2 * L
  by_contra hnot
  have hz : 2 ≤ f x / L := (le_div_iff₀ hL).2 (le_of_lt (lt_of_not_ge hnot))
  change χ (f x / L) * gaussianWeight f T x ≠ 0 at hx
  exact hx (by rw [hχzero _ hz, zero_mul])

private def radialGaussianProfile (χ : ℝ → ℝ) (T L z : ℝ) : ℝ :=
  χ (z / L) * Real.exp (-z / T)

private def radialGaussianProfileDeriv (χ : ℝ → ℝ) (T L z : ℝ) : ℝ :=
  Real.exp (-z / T) * (deriv χ (z / L) / L - χ (z / L) / T)

private theorem radialGaussianProfile_hasDerivAt
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (T L z : ℝ) :
    HasDerivAt (radialGaussianProfile χ T L) (radialGaussianProfileDeriv χ T L z) z := by
  have hc := ((hχ.differentiable (by simp)) (z/L)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const L)
  have he := (((hasDerivAt_id z).neg).div_const T).exp
  convert hc.mul he using 1
  · rfl
  · dsimp [radialGaussianProfileDeriv]
    ring

private theorem radialGaussianProfileDeriv_hasDerivAt
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (T L z : ℝ) :
    HasDerivAt (radialGaussianProfileDeriv χ T L)
      (Real.exp (-z / T) * (deriv (deriv χ) (z/L) / L^2 -
        2 * deriv χ (z/L) / (L*T) + χ (z/L) / T^2)) z := by
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hc := ((hχ.differentiable (by simp)) (z/L)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const L)
  have hdc := ((hd.differentiable (by simp)) (z/L)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const L)
  have he := (((hasDerivAt_id z).neg).div_const T).exp
  convert he.mul ((hdc.div_const L).sub (hc.div_const T)) using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, id_eq, Pi.neg_apply]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- A fixed smooth cutoff equal to one on `[-1,1]` and zero outside `(-2,2)`. -/
def gaussianExhaustionCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

theorem gaussianExhaustionCutoff_zero : gaussianExhaustionCutoff 0 = 1 := by
  exact gaussianExhaustionCutoff.one_of_mem_closedBall (by norm_num [gaussianExhaustionCutoff])

theorem gaussianExhaustionCutoff_vanishes {z : ℝ} (hz : 2 ≤ z) :
    gaussianExhaustionCutoff z = 0 := by
  apply gaussianExhaustionCutoff.zero_of_le_dist
  change 2 ≤ dist z 0
  simpa only [Real.dist_eq, sub_zero] using hz.trans (le_abs_self z)

/-- Uniform bounds on the actual cutoff and its first two derivatives. -/
theorem gaussianExhaustionCutoff_bounds : ∃ C : ℝ, 0 < C ∧
    (∀ z, |gaussianExhaustionCutoff z| ≤ C) ∧
    (∀ z, |deriv gaussianExhaustionCutoff z| ≤ C) ∧
    (∀ z, |deriv (deriv gaussianExhaustionCutoff) z| ≤ C) := by
  have hs : ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) :=
    gaussianExhaustionCutoff.contDiff
  have hd : ContDiff ℝ ∞ (deriv gaussianExhaustionCutoff) :=
    (contDiff_infty_iff_deriv.mp hs).2
  obtain ⟨C₀, hC₀⟩ := hs.continuous.bounded_above_of_compact_support
    gaussianExhaustionCutoff.hasCompactSupport
  obtain ⟨C₁, hC₁⟩ := hd.continuous.bounded_above_of_compact_support
    gaussianExhaustionCutoff.hasCompactSupport.deriv
  obtain ⟨C₂, hC₂⟩ := (hd.continuous_deriv (by simp)).bounded_above_of_compact_support
    gaussianExhaustionCutoff.hasCompactSupport.deriv.deriv
  let C := max 1 (max C₀ (max C₁ C₂))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_, ?_⟩
  · intro z
    exact (hC₀ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro z
    exact (hC₁ z).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · intro z
    exact (hC₂ z).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

section Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact-test candidate as a bundled smooth scalar field. -/
def gaussianRadialSmoothTest (f : C^∞⟮I, M; ℝ⟯) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (T L : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => χ (f x / L) * gaussianWeight (f : M → ℝ) T x,
    (hχ.contMDiff.comp (f.contMDiff.div_const L)).mul
      (gaussianSmoothWeight f T).contMDiff⟩

/-- The radial formula is the native geometric adjoint of the smooth Gaussian
cutoff test, not merely an algebraic proposed density. -/
theorem calibrationAdjoint_gaussianRadialSmoothTest
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (T L : ℝ) (x : M) :
    calibrationAdjoint g f (gaussianRadialSmoothTest f χ hχ T L) x =
      gaussianCutoffTranspose (f : M → ℝ) (metricScalarAt g)
        χ (deriv χ) (deriv (deriv χ)) T L x := by
  let p := radialGaussianProfile χ T L
  have hp (z : ℝ) := radialGaussianProfile_hasDerivAt χ hχ T L z
  have hpderiv : deriv p = radialGaussianProfileDeriv χ T L := funext fun z => (hp z).deriv
  have hpd (z : ℝ) := radialGaussianProfileDeriv_hasDerivAt χ hχ T L z
  have hgrad := gradientFun_comp g (hp (f x)).differentiableAt
    (f.contMDiff.mdifferentiableAt (by simp))
  have hlap := laplacian_comp (LeviCivita g) g (fun z => (hp z).differentiableAt)
    (show DifferentiableAt ℝ (deriv p) (f x) from hpderiv ▸ (hpd (f x)).differentiableAt)
    (f.contMDiff.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (f.contMDiff x)).mdifferentiableAt (by simp))
  have htest : (gaussianRadialSmoothTest f χ hχ T L : M → ℝ) = fun y => p (f y) := rfl
  have hnative : ΔG g (gaussianRadialSmoothTest f χ hχ T L) x =
      laplacian (LeviCivita g) g (fun y => p (f y)) x := by
    exact (laplacian_levi_eq g (gaussianRadialSmoothTest f χ hχ T L).contMDiff x).symm
  have htrace : ΔG g f x = 2 - metricScalarAt g x := by
    have h := gradientRicciSoliton_trace hn.2.1 x
    rw [hdim] at h
    change metricScalarAt g x + ΔG g f x = (4 : ℝ) * 1 / 2 at h
    rw [show (4 : ℝ) * 1 / 2 = 2 by norm_num] at h
    linarith
  have hham : g.inner x (gradientFun g f x) (gradientFun g f x) =
      f x - metricScalarAt g x := by
    have h := hn.2.2 x
    change metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = f x at h
    rw [Connection.gradient_eq_gradFun]
    linarith
  have hlap' : ΔG g (gaussianRadialSmoothTest f χ hχ T L) x =
      deriv p (f x) * ΔG g f x + deriv (deriv p) (f x) *
        g.inner x (gradientFun g f x) (gradientFun g f x) := by
    calc
      _ = laplacian (LeviCivita g) g (fun y => p (f y)) x := hnative
      _ = _ := by
        have h := hlap
        rw [laplacian_levi_eq g f.contMDiff x] at h
        exact h
  change (1 - metricScalarAt g x) *
      (χ (f x / L) * gaussianWeight (f : M → ℝ) T x) -
    ΔG g (gaussianRadialSmoothTest f χ hχ T L) x -
    (χ (f x / L) * gaussianWeight (f : M → ℝ) T x) * ΔG g f x -
    g.inner x (gradFun g f x) (gradFun g (gaussianRadialSmoothTest f χ hχ T L) x) = _
  rw [hlap']
  have hgf : gradFun g (gaussianRadialSmoothTest f χ hχ T L) x =
      deriv p (f x) • gradientFun g f x := by
    rw [← Connection.gradient_eq_gradFun, htest]
    exact hgrad
  rw [hgf, ← Connection.gradient_eq_gradFun]
  simp only [map_smul, smul_eq_mul]
  rw [hham, htrace, hpderiv, (hpd (f x)).deriv]
  dsimp [radialGaussianProfileDeriv, gaussianCutoffTranspose,
    gaussianTranspose, gaussianWeight]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exhaustion directly for the native geometric adjoint. The paired function
is arbitrary with the stated Gaussian moments, so in particular may be only
locally Lipschitz. Every intermediate pairing is genuinely integrable. -/
theorem gaussianRadialSmoothTest_pairing_tendsto
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (F : M → ℝ) (T : ℝ)
    (hF : Integrable (fun x => F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfF : Integrable (fun x => f x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hSF : Integrable (fun x => metricScalarAt g x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    {C : ℝ} (hbχ : ∀ z, |χ z| ≤ C) (hbdχ : ∀ z, |deriv χ z| ≤ C)
    (hbddχ : ∀ z, |deriv (deriv χ) z| ≤ C) :
    (∀ n : ℕ, Integrable (fun x => F x * calibrationAdjoint g f
      (gaussianRadialSmoothTest f χ hχ T (n+1 : ℕ)) x)
      (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
      Tendsto (fun n : ℕ => ∫ x, F x * calibrationAdjoint g f
        (gaussianRadialSmoothTest f χ hχ T (n+1 : ℕ)) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) atTop
        (𝓝 (transposePairing (riemannianVolumeMeasure (I := I) (M := M) g)
          (f : M → ℝ) (metricScalarAt g) F T)) := by
  have h := gaussianCutoff_deriv_pairing_tendsto
    (riemannianVolumeMeasure (I := I) (M := M) g)
    (f : M → ℝ) (metricScalarAt g) F T f.contMDiff.continuous.measurable
    hF hfF hSF χ hχ hχ0 hbχ hbdχ hbddχ
  have heq (n : ℕ) : (fun x => F x * calibrationAdjoint g f
      (gaussianRadialSmoothTest f χ hχ T (n+1 : ℕ)) x) =
      (fun x => F x * gaussianCutoffTranspose (f : M → ℝ) (metricScalarAt g)
        χ (deriv χ) (deriv (deriv χ)) T (n+1 : ℕ) x) := by
    ext x
    rw [calibrationAdjoint_gaussianRadialSmoothTest hn hdim]
  refine ⟨fun n => (heq n).symm ▸ h.1 n, ?_⟩
  simpa only [heq] using h.2

/-- The radial smooth tests are compactly supported on a normalized shrinker.
Their compactness is derived from the actual proper potential. -/
theorem gaussianRadialSmoothTest_compactSupport [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχzero : ∀ z, 2 ≤ z → χ z = 0)
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (gaussianRadialSmoothTest f χ hχ T L : M → ℝ) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hproper := normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp (hproper.eventually_gt_atTop (2*L))
  have hc : IsCompact {x : M | f x ≤ 2*L} := by
    apply hK.of_isClosed_subset (isClosed_le f.contMDiff.continuous continuous_const)
    intro x hx
    by_contra hxnot
    have hxlt : 2*L < f x := hout hxnot
    have hxle : f x ≤ 2*L := hx
    linarith
  exact gaussianRadialTest_hasCompactSupport (f : M → ℝ) χ T hL hc hχzero

/-- A concrete sequence of compact smooth Gaussian tests exhausts the dual
pairing of `QF`, for every `F` with the three stated weighted moments. This is
valid without classical derivatives of `F`; no calibration inequality is used. -/
theorem gaussianAdjoint_exhaustion [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (F : M → ℝ) (T : ℝ)
    (hF : Integrable (fun x => F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfF : Integrable (fun x => f x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hSF : Integrable (fun x => metricScalarAt g x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    let ψ := fun n : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff T (n+1 : ℕ)
    (∀ n, HasCompactSupport (ψ n : M → ℝ)) ∧
      (∀ n, Integrable (fun x => F x * calibrationAdjoint g f (ψ n) x)
        (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
      Tendsto (fun n => ∫ x, F x * calibrationAdjoint g f (ψ n) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) atTop
        (𝓝 (transposePairing (riemannianVolumeMeasure (I := I) (M := M) g)
          (f : M → ℝ) (metricScalarAt g) F T)) := by
  obtain ⟨C, _, hb, hbd, hbdd⟩ := gaussianExhaustionCutoff_bounds
  have ht := gaussianRadialSmoothTest_pairing_tendsto hn hdim F T hF hfF hSF
    gaussianExhaustionCutoff gaussianExhaustionCutoff.contDiff gaussianExhaustionCutoff_zero
    hb hbd hbdd
  refine ⟨?_, ht⟩
  intro n
  apply gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hz => gaussianExhaustionCutoff_vanishes hz)
  exact_mod_cast Nat.zero_lt_succ n

/-- The distributional inequality `Q F ≤ b`, tested on compact smooth
nonnegative scalars using the actual formal adjoint and Riemannian volume. -/
structure IsCalibrationLEDistributional (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (F b : M → ℝ) : Prop where
  function_locallyIntegrable : LocallyIntegrable F
    (riemannianVolumeMeasure (I := I) (M := M) g)
  bound_locallyIntegrable : LocallyIntegrable b
    (riemannianVolumeMeasure (I := I) (M := M) g)
  test_le : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
    (∀ x, 0 ≤ φ x) →
    (∫ x, F x * calibrationAdjoint g f φ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      ∫ x, b x * φ x ∂(riemannianVolumeMeasure (I := I) (M := M) g)

/-- A genuine distributional bound on compact tests passes to the noncompact
Gaussian. The conclusion is the precise transpose bound consumed by calibration;
the hypothesis is a local distributional inequality, not that conclusion. -/
theorem transposePairing_le_of_distributional_bound [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (F b : M → ℝ) (T : ℝ) (hweak : IsCalibrationLEDistributional g f F b)
    (hF : Integrable (fun x => F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hfF : Integrable (fun x => f x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hSF : Integrable (fun x => metricScalarAt g x * F x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hb : Integrable (fun x => b x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    transposePairing (riemannianVolumeMeasure (I := I) (M := M) g)
      (f : M → ℝ) (metricScalarAt g) F T ≤
      ∫ x, b x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  obtain ⟨hcompact, _, hleft⟩ := gaussianAdjoint_exhaustion hn hdim F T hF hfF hSF
  obtain ⟨C, _, hC, _, _⟩ := gaussianExhaustionCutoff_bounds
  have hright := (integral_radial_profile_tendsto
    (riemannianVolumeMeasure (I := I) (M := M) g) (f : M → ℝ)
    (fun x => b x * gaussianWeight (f : M → ℝ) T x)
    f.contMDiff.continuous.measurable hb gaussianExhaustionCutoff
    (show ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) from
      gaussianExhaustionCutoff.contDiff).continuous hC 0).2
  simp only [pow_zero, div_one, gaussianExhaustionCutoff_zero, one_mul] at hright
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  have htest := hweak.test_le (gaussianRadialSmoothTest f gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff T (n+1 : ℕ)) (hcompact n)
    (fun x => mul_nonneg gaussianExhaustionCutoff.nonneg (Real.exp_pos _).le)
  apply htest.trans_eq
  apply integral_congr_ae
  filter_upwards with x
  change b x * (gaussianExhaustionCutoff (f x / (n+1 : ℕ)) *
    gaussianWeight (f : M → ℝ) T x) = _
  ring

end Manifold

end RicciFlow.VolumeDichotomy
