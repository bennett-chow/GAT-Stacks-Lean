/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.DivisorNormalWeight
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Actual coordinate curvature spikes and their native divisor cofactor measure.
-/
noncomputable section
open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped Topology ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.RankMass
open DifferentialGeometry.ComplexDifferential.DivisorNormal

namespace DifferentialGeometry.ComplexDifferential.CoordinateDivisor

/-- The literal coefficient of the existing coordinate regularized curvature. -/
def spikeKernel (ε : ℝ) (z : ℂ) : ℝ :=
  2 * ε / (‖z‖ ^ 2 + ε) ^ 2

/-- The existing wedge and existing curvature, with no independently supplied coefficient. -/
def spikeDensity {n : ℕ} (B : Semipositive.Field (n + 1))
    (ε : ℝ) (x : Model (n + 2)) : ℝ :=
  weightedTrace (fieldWeight B x)
    (regularizedCurvature (coordinate n) (fun _ => 0) ε x)

/-- The actual tangent-cofactor density on the coordinate hyperplane. -/
def divisorDensity {n : ℕ} (B : Semipositive.Field (n + 1))
    (y : Model (n + 1)) : ℝ :=
  normalWeight B (tangentInclusion n y)

/-- The positive divisor measure; positivity is proved from pointwise Hermitian geometry. -/
def divisorMeasure {n : ℕ} (B : Semipositive.Field (n + 1)) :
    Measure (Model (n + 2)) :=
  ENNReal.ofReal (2 * Real.pi) •
    Measure.map (fun y : Model (n + 1) => tangentInclusion n y)
      (volume.withDensity (fun y => ENNReal.ofReal (divisorDensity B y)))

/-- The actual coordinate spike is nonnegative at every positive regularization scale. -/
theorem spikeKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (z : ℂ) :
    0 ≤ spikeKernel ε z := by
  dsimp [spikeKernel]
  positivity

private def radialPrimitive (ε r : ℝ) : ℝ := -ε / (r ^ 2 + ε)

private theorem hasDerivAt_radialPrimitive {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (radialPrimitive ε) (2 * ε * r / (r ^ 2 + ε) ^ 2) r := by
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 + ε) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const ε
  have hn : r ^ 2 + ε ≠ 0 := ne_of_gt (by positivity)
  convert (hd.inv hn).const_mul (-ε) using 1
  · ext x
    simp [radialPrimitive, div_eq_mul_inv]
  · ring

private theorem tendsto_radialPrimitive (ε : ℝ) :
    Tendsto (radialPrimitive ε) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r ^ 2 + ε) atTop atTop :=
    tendsto_atTop_add_const_right _ ε (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  change Tendsto (fun r : ℝ => -ε / (r ^ 2 + ε)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
    (tendsto_inv_atTop_zero.comp ht).const_mul (-ε)

private theorem radial_integral {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ => 2 * ε * r / (r ^ 2 + ε) ^ 2) (Ioi 0) volume ∧
    (∫ r : ℝ in Ioi 0, 2 * ε * r / (r ^ 2 + ε) ^ 2) = 1 := by
  have hd := fun r (_hr : r ∈ Ici (0 : ℝ)) => hasDerivAt_radialPrimitive hε r
  have hp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ 2 * ε * r / (r ^ 2 + ε) ^ 2 := by
    intro r hr
    have : 0 < r := hr
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (tendsto_radialPrimitive ε), ?_⟩
  simpa [radialPrimitive, hε.ne'] using
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (tendsto_radialPrimitive ε)

/-- The coordinate spike has total mass exactly `2 * pi` in the original complex volume. -/
theorem integral_spikeKernel {ε : ℝ} (hε : 0 < ε) :
    (∫ z : ℂ, spikeKernel ε z) = 2 * Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have he : (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • spikeKernel ε (Complex.polarCoord.symm p)) =
      (∫ r : ℝ in Ioi 0, 2 * ε * r / (r ^ 2 + ε) ^ 2) *
        ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    calc
      _ = ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
          (2 * ε * p.1 / (p.1 ^ 2 + ε) ^ 2) * (1 : ℝ) := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        simp only [spikeKernel, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
        ring
      _ = _ := setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))
        (fun r : ℝ => 2 * ε * r / (r ^ 2 + ε) ^ 2) (fun _ : ℝ => 1) _ _
  rw [he, (radial_integral hε).2, one_mul]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, sub_neg_eq_add, smul_eq_mul, mul_one]
  rw [max_eq_left (by positivity)]
  ring

/-- Integrability is derived from the computed nonzero mass. -/
theorem integrable_spikeKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (spikeKernel ε) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_spikeKernel hε]
  positivity

private theorem normalized_kernel_decay :
    Tendsto (fun z : ℂ => ‖z‖ ^ Module.finrank ℝ ℂ *
      (spikeKernel 1 z / (2 * Real.pi))) (Bornology.cobounded ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => ‖z‖ ^ 2 + 1) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_add_const_right _ 1
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop)
  have hz : Tendsto (fun z : ℂ => (2 / (‖z‖ ^ 2 + 1)) / (2 * Real.pi))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero, zero_mul] using
      ((tendsto_inv_atTop_zero.comp ht).const_mul 2).div_const (2 * Real.pi)
  rw [Complex.finrank_real_complex]
  apply squeeze_zero (fun z => by dsimp [spikeKernel]; positivity) (fun z => ?_) hz
  have hd : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have hp : 0 < 2 * Real.pi := by positivity
  dsimp [spikeKernel]
  rw [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hp).2
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) hd).2
  nlinarith [sq_nonneg ‖z‖]

private theorem scaled_kernel {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    (Real.sqrt ε)⁻¹ ^ 2 * spikeKernel 1 ((Real.sqrt ε)⁻¹ • z) = spikeKernel ε z := by
  have hn : ‖(Real.sqrt ε)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 / ε := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hε.le]
    ring
  rw [spikeKernel, spikeKernel, hn, inv_pow, Real.sq_sqrt hε.le]
  have hd : ‖z‖ ^ 2 + ε ≠ 0 := ne_of_gt (by positivity)
  field_simp

/-- The actual coordinate kernel concentrates at zero against every continuous compact test. -/
theorem tendsto_spikeKernel_integral {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Tendsto (fun ε : ℝ => ∫ z : ℂ, spikeKernel ε z * g z)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (2 * Real.pi * g 0)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hnorm : (∫ z : ℂ, spikeKernel 1 z / (2 * Real.pi)) = 1 := by
    rw [integral_div, integral_spikeKernel (by norm_num)]
    exact div_self hp.ne'
  have hpeak := tendsto_integral_comp_smul_smul_of_integrable
    (fun z : ℂ => div_nonneg (spikeKernel_nonneg (by norm_num) z) hp.le) hnorm
    normalized_kernel_decay (hg.integrable_of_hasCompactSupport hc) hg.continuousAt
  have hs : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.2 hε
  have hi := hs.inv_tendsto_nhdsGT_zero
  have hout := (hpeak.comp hi).const_mul (2 * Real.pi)
  apply hout.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, Pi.inv_apply, Complex.finrank_real_complex, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← scaled_kernel hε z]
  field_simp


private def splitIsometry (n : ℕ) :
    Model (n + 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × Model (n + 1)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i => x i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.fst (fun i => p.snd i))
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by apply WithLp.ofLp_injective 2; apply Prod.ext <;> rfl
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x 0‖ ^ 2 + ‖(WithLp.toLp 2 (fun i : Fin (n + 1) => x i.succ) :
      Model (n + 1))‖ ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq (x := x), Fin.sum_univ_succ,
      EuclideanSpace.norm_sq_eq]

/-- The actual normal coordinate and tangent coordinates, retaining their original volume. -/
def coordinateSplit (n : ℕ) : Model (n + 2) ≃L[ℂ] ℂ × Model (n + 1) :=
  (splitIsometry n).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Model (n + 1)))

/-- The first split component is the original normal coordinate. -/
@[simp] theorem coordinateSplit_fst (n : ℕ) (x : Model (n + 2)) :
    (coordinateSplit n x).1 = x 0 := rfl

/-- The second split component retains each original tangential coordinate. -/
@[simp] theorem coordinateSplit_snd (n : ℕ) (x : Model (n + 2)) (i : Fin (n + 1)) :
    (coordinateSplit n x).2 i = x i.succ := rfl

/-- The inverse split at normal coordinate zero is the native tangent inclusion. -/
@[simp] theorem coordinateSplit_symm_zero (n : ℕ) (y : Model (n + 1)) :
    (coordinateSplit n).symm (0, y) = tangentInclusion n y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 = tangentInclusion n y 0
    simp
  · change y j = tangentInclusion n y j.succ
    simp

/-- Splitting off the normal complex coordinate preserves the native real volume exactly. -/
theorem measurePreserving_coordinateSplit (n : ℕ) :
    MeasurePreserving (coordinateSplit n) volume volume :=
  (WithLp.volume_preserving_ofLp ℂ (Model (n + 1))).comp
    (show Model (n + 2) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × Model (n + 1)) from
      { (splitIsometry n).toLinearEquiv.restrictScalars ℝ with
        norm_map' := (splitIsometry n).norm_map }).measurePreserving

private theorem continuous_finCongr {X : Type*} [TopologicalSpace X]
    {d m k : ℕ} (h : m = k) {a : X → RealForm d m} (ha : Continuous a) :
    Continuous (fun x => domDomCongr (finCongr h) (a x)) := by
  subst k
  simpa using ha

private theorem continuous_wedgePower {d : ℕ} (k : ℕ) :
    Continuous (fun a : RealForm d 2 => Kahler.wedgePower a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply continuous_finCongr
    exact ((isBoundedBilinearMap_wedgeProduct
      (ContinuousLinearMap.mul ℝ ℝ)).contDiff (n := (⊤ : WithTop ℕ∞))).continuous
      |>.comp (continuous_id.prodMk ih)

private theorem continuous_fieldWeight {n : ℕ} {B : Semipositive.Field n}
    (hB : Continuous B) : Continuous (fieldWeight B) := by
  have hf : Continuous (fieldForm B) := by
    have h : Continuous (fun x =>
        (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ)
          ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
            (0 : Fin 1)).toContinuousLinearMap.comp ((B x).comp (complexJ (n + 1))))) :=
      (alternatizeUncurryFinCLM ℝ (Model (n + 1)) ℝ).continuous.comp
        (continuous_const.clm_comp (hB.clm_comp continuous_const))
    exact h.const_smul (1 / 2 : ℝ)
  exact (continuous_wedgePower n).comp hf

/-- The cofactor is continuous for an arbitrary continuous bilinear field. -/
theorem continuous_normalWeight {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B) : Continuous (normalWeight B) := by
  let α := (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ) (0 : Fin 1)
    (normalCovector n)) ∧[ℝ] dCMap (n + 2) (normalCovector n)
  let Λ := (ContinuousAlternatingMap.apply ℝ (Model (n + 2)) ℝ
    (realFrame (n + 1) (2 + 2 * (n + 1)) (by omega))).comp
      (wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) α)
  exact continuous_const.mul (Λ.continuous.comp (continuous_fieldWeight hB))

/-- The existing native curvature is precisely its scalar spike times the normal cofactor. -/
theorem spikeDensity_eq {n : ℕ} (B : Semipositive.Field (n + 1))
    {ε : ℝ} (hε : 0 < ε) (x : Model (n + 2)) :
    spikeDensity B ε x = spikeKernel ε (coordinate n x) * normalWeight B x := by
  exact weightedTrace_coordinate_curvature B hε x


/-- Continuity of the genuine kernel at each positive scale. -/
theorem continuous_spikeKernel {ε : ℝ} (hε : 0 < ε) : Continuous (spikeKernel ε) := by
  apply Continuous.div continuous_const ((continuous_norm.pow 2).add continuous_const |>.pow 2)
  intro z
  change (‖z‖ ^ 2 + ε) ^ 2 ≠ 0
  exact pow_ne_zero 2 (ne_of_gt (by positivity))

/-- The actual coordinate hyperplane inclusion is a closed embedding. -/
theorem isClosedEmbedding_tangentInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (tangentInclusion n) := by
  apply (tangentInclusion n).toLinearMap.isClosedEmbedding_of_injective
  apply LinearMap.ker_eq_bot.2
  intro x y h
  ext i
  simpa using congrArg (fun z : Model (n + 2) => z i.succ) h

private theorem compact_marginal {n : ℕ} {F : ℂ × Model n → ℝ}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (fun z : ℂ => ∫ y : Model n, F (z, y)) ∧
      HasCompactSupport (fun z : ℂ => ∫ y : Model n, F (z, y)) := by
  refine ⟨?_, ?_⟩
  · rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (f := fun z y => F (z, y))
      (hc.image continuous_snd)
      hF.continuousOn
    intro z y _ hy
    by_contra hn
    exact hy (mem_image_of_mem Prod.snd (subset_tsupport F hn))
  · apply HasCompactSupport.intro (hc.image continuous_fst)
    intro z hz
    have hzero : ∀ y : Model n, F (z, y) = 0 := by
      intro y
      by_contra hn
      exact hz (mem_image_of_mem Prod.fst (subset_tsupport F hn))
    simp only [hzero, integral_zero]

/-- Every positive-scale ambient curvature pairing is genuinely integrable. -/
theorem integrable_spikeDensity {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B) {φ : Model (n + 2) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => φ x * spikeDensity B ε x) volume := by
  have hs : Continuous (spikeDensity B ε) := by
    change Continuous (fun x => spikeDensity B ε x)
    simp_rw [spikeDensity_eq B hε]
    exact ((continuous_spikeKernel hε).comp (coordinate n).continuous).mul
      (continuous_normalWeight hB)
  exact (hφ.mul hs).integrable_of_hasCompactSupport hc.mul_right

/-- The actual tangent restriction of a continuous compact test has an integrable cofactor. -/
theorem integrable_divisorDensity {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B) {φ : Model (n + 2) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun y => φ (tangentInclusion n y) * divisorDensity B y) volume := by
  apply Continuous.integrable_of_hasCompactSupport
    ((hφ.mul (continuous_normalWeight hB)).comp (tangentInclusion n).continuous)
  exact hc.mul_right.comp_isClosedEmbedding (isClosedEmbedding_tangentInclusion n)

/-- Native weighted coordinate curvature converges to its actual tangent-cofactor integral. -/
theorem tendsto_spikeDensity_integral {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B) {φ : Model (n + 2) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x, φ x * spikeDensity B ε x)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (2 * Real.pi * ∫ y, φ (tangentInclusion n y) * divisorDensity B y)) := by
  let F : ℂ × Model (n + 1) → ℝ :=
    fun p => φ ((coordinateSplit n).symm p) * normalWeight B ((coordinateSplit n).symm p)
  have hF : Continuous F :=
    (hφ.mul (continuous_normalWeight hB)).comp (coordinateSplit n).symm.continuous
  have hcF : HasCompactSupport F :=
    hc.mul_right.comp_isClosedEmbedding (coordinateSplit n).symm.toHomeomorph.isClosedEmbedding
  have hm := compact_marginal hF hcF
  have ht := tendsto_spikeKernel_integral hm.1 hm.2
  have htarget : (∫ y : Model (n + 1), F (0, y)) =
      ∫ y, φ (tangentInclusion n y) * divisorDensity B y := by
    simp only [F, coordinateSplit_symm_zero, divisorDensity]
  rw [htarget] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : Integrable (fun p : ℂ × Model (n + 1) => spikeKernel ε p.1 * F p) volume :=
    Continuous.integrable_of_hasCompactSupport
      (((continuous_spikeKernel hε).comp continuous_fst).mul hF) hcF.mul_left
  calc
    (∫ z : ℂ, spikeKernel ε z * ∫ y : Model (n + 1), F (z, y)) =
        ∫ p : ℂ × Model (n + 1), spikeKernel ε p.1 * F p := by
      simp_rw [← integral_const_mul]
      exact (integral_prod _ hi).symm
    _ = ∫ x : Model (n + 2), φ x * spikeDensity B ε x := by
      rw [← (measurePreserving_coordinateSplit n).integral_comp
        (coordinateSplit n).toHomeomorph.measurableEmbedding]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [F, ContinuousLinearEquiv.symm_apply_apply, coordinateSplit_fst,
        spikeDensity_eq B hε, coordinate_apply]
      ring


/-- The divisor cofactor is nonnegative under actual pointwise Hermitian semipositivity. -/
theorem divisorDensity_nonneg {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hs : ∀ x v w, B x v w = B x w v) (hp : ∀ x v, 0 ≤ B x v v)
    (hJ : ∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w)
    (y : Model (n + 1)) : 0 ≤ divisorDensity B y :=
  weightedPair_nonneg (positiveWeight_field (hs _) (hp _) (hJ _)) _

/-- The original coordinate divisor carries all the constructed measure. -/
theorem divisorMeasure_off_divisor {n : ℕ} (B : Semipositive.Field (n + 1)) :
    divisorMeasure B {x : Model (n + 2) | coordinate n x ≠ 0} = 0 := by
  have hm : MeasurableSet {x : Model (n + 2) | coordinate n x ≠ 0} :=
    (isClosed_eq (coordinate n).continuous
      (continuous_const (y := (0 : ℂ)))).measurableSet.compl
  rw [divisorMeasure, Measure.smul_apply, Measure.map_apply
    (tangentInclusion n).continuous.measurable hm]
  have he : (tangentInclusion n) ⁻¹' {x : Model (n + 2) | coordinate n x ≠ 0} = ∅ := by
    ext y
    simp
  rw [he, measure_empty, smul_zero]

/-- Continuous cofactors produce a measure finite on every compact subset of the ambient space. -/
theorem isFiniteMeasureOnCompacts_divisorMeasure {n : ℕ}
    {B : Semipositive.Field (n + 1)} (hB : Continuous B) :
    IsFiniteMeasureOnCompacts (divisorMeasure B) := by
  let μ := volume.withDensity (fun y : Model (n + 1) => ENNReal.ofReal (divisorDensity B y))
  have hd : Continuous (divisorDensity B) :=
    (continuous_normalWeight hB).comp (tangentInclusion n).continuous
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hd
  refine ⟨fun K hK => ?_⟩
  rw [divisorMeasure, Measure.smul_apply, Measure.map_apply
    (tangentInclusion n).continuous.measurable hK.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((isClosedEmbedding_tangentInclusion n).isCompact_preimage hK).measure_lt_top

/-- Compact continuous tests are integrable in the genuine divisor measure. -/
theorem integrable_divisorMeasure {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B) {φ : Model (n + 2) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable φ (divisorMeasure B) := by
  let := isFiniteMeasureOnCompacts_divisorMeasure hB
  exact hφ.integrable_of_hasCompactSupport hc

/-- Integral against the constructed measure is the literal normal cofactor integral. -/
theorem integral_divisorMeasure {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B)
    (hs : ∀ x v w, B x v w = B x w v) (hp : ∀ x v, 0 ≤ B x v v)
    (hJ : ∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w)
    (φ : Model (n + 2) → ℝ) :
    (∫ x, φ x ∂divisorMeasure B) =
      2 * Real.pi * ∫ y, φ (tangentInclusion n y) * divisorDensity B y := by
  rw [divisorMeasure, integral_smul_measure,
    (isClosedEmbedding_tangentInclusion n).measurableEmbedding.integral_map]
  have hd : Measurable (fun y : Model (n + 1) => ENNReal.ofReal (divisorDensity B y)) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_normalWeight hB).comp (tangentInclusion n).continuous)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (divisorDensity_nonneg hs hp hJ _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _

/-- The actual coordinate divisor density has the exact tangential determinant normalization. -/
theorem divisorDensity_cofactor {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hs : ∀ x v w, B x v w = B x w v) (hp : ∀ x v, 0 ≤ B x v v)
    (hJ : ∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w)
    (y : Model (n + 1)) :
    divisorDensity B y = ((n + 1).factorial : ℝ) *
      (complexGram (tangentBilinear (B (tangentInclusion n y)))).det.re :=
  normalWeight_cofactor (B (tangentInclusion n y)) (hs _) (hp _) (hJ _)

/-- The measure has exactly `2 * pi * (n+1)!` times the physical tangential cofactor pairing. -/
theorem integral_divisorMeasure_cofactor {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B)
    (hs : ∀ x v w, B x v w = B x w v) (hp : ∀ x v, 0 ≤ B x v v)
    (hJ : ∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w)
    (φ : Model (n + 2) → ℝ) :
    (∫ x, φ x ∂divisorMeasure B) =
      2 * Real.pi * ((n + 1).factorial : ℝ) *
        ∫ y, φ (tangentInclusion n y) *
          (complexGram (tangentBilinear (B (tangentInclusion n y)))).det.re := by
  rw [integral_divisorMeasure hB hs hp hJ]
  simp_rw [divisorDensity_cofactor hs hp hJ, ← mul_assoc,
    mul_comm (φ _) ((n + 1).factorial : ℝ), mul_assoc]
  rw [integral_const_mul, ← mul_assoc]

/-- The same native curvature sequence converges to the genuine positive divisor measure. -/
theorem tendsto_spikeDensity_measure {n : ℕ} {B : Semipositive.Field (n + 1)}
    (hB : Continuous B)
    (hs : ∀ x v w, B x v w = B x w v) (hp : ∀ x v, 0 ≤ B x v v)
    (hJ : ∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w)
    {φ : Model (n + 2) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x, φ x * spikeDensity B ε x)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, φ x ∂divisorMeasure B)) := by
  rw [integral_divisorMeasure hB hs hp hJ]
  exact tendsto_spikeDensity_integral hB hφ hc

/-- Exact original complex-volume normalization and native approximate identity. -/
def KernelContract : Prop :=
  (∀ ε : ℝ, 0 < ε →
    Integrable (spikeKernel ε) volume ∧
    (∫ z : ℂ, spikeKernel ε z) = 2 * Real.pi) ∧
  (∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g →
    Tendsto (fun ε : ℝ => ∫ z : ℂ, spikeKernel ε z * g z)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (2 * Real.pi * g 0)))

/-- Actual native curvature converges against every continuous compact test. -/
def WedgeLimitContract : Prop :=
  ∀ (n : ℕ) (B : Semipositive.Field (n + 1)), Continuous B →
    ∀ φ : Model (n + 2) → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ ε : ℝ, 0 < ε → Integrable (fun x => φ x * spikeDensity B ε x) volume) ∧
      Integrable (fun y => φ (tangentInclusion n y) * divisorDensity B y) volume ∧
      Tendsto (fun ε : ℝ => ∫ x, φ x * spikeDensity B ε x)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (2 * Real.pi *
          ∫ y, φ (tangentInclusion n y) * divisorDensity B y))

/-- The same limit is a genuine positive measure supported on the divisor. -/
def PositiveMeasureContract : Prop :=
  ∀ (n : ℕ) (B : Semipositive.Field (n + 1)), Continuous B →
    (∀ x v w, B x v w = B x w v) →
    (∀ x v, 0 ≤ B x v v) →
    (∀ x v w, B x (complexJ (n + 2) v) (complexJ (n + 2) w) = B x v w) →
    (divisorMeasure B {x : Model (n + 2) | coordinate n x ≠ 0} = 0) ∧
    (∀ K : Set (Model (n + 2)), IsCompact K → divisorMeasure B K < ∞) ∧
    (∀ φ : Model (n + 2) → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable φ (divisorMeasure B) ∧
      (∫ x, φ x ∂divisorMeasure B) =
        2 * Real.pi * ((n + 1).factorial : ℝ) *
          ∫ y, φ (tangentInclusion n y) *
            (complexGram (tangentBilinear (B (tangentInclusion n y)))).det.re ∧
      Tendsto (fun ε : ℝ => ∫ x, φ x * spikeDensity B ε x)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, φ x ∂divisorMeasure B)))

/-- The entire kernel, native wedge limit, and positive divisor-measure family. -/
def FullContract : Prop :=
  KernelContract ∧ WedgeLimitContract ∧ PositiveMeasureContract


/-- The complete exact complex-volume kernel statement. -/
theorem kernel_contract : KernelContract :=
  ⟨fun _ hε => ⟨integrable_spikeKernel hε, integral_spikeKernel hε⟩,
    fun _ hg hc => tendsto_spikeKernel_integral hg hc⟩

/-- The complete continuous-field native wedge convergence statement. -/
theorem wedge_limit_contract : WedgeLimitContract := by
  intro n B hB φ hφ hc
  exact ⟨fun _ hε => integrable_spikeDensity hB hφ hc hε,
    integrable_divisorDensity hB hφ hc, tendsto_spikeDensity_integral hB hφ hc⟩

/-- The complete actual positive divisor-measure statement. -/
theorem positive_measure_contract : PositiveMeasureContract := by
  intro n B hB hs hp hJ
  let := isFiniteMeasureOnCompacts_divisorMeasure hB
  refine ⟨divisorMeasure_off_divisor B, fun _ hK => hK.measure_lt_top, ?_⟩
  intro φ hφ hc
  exact ⟨integrable_divisorMeasure hB hφ hc,
    integral_divisorMeasure_cofactor hB hs hp hJ φ,
    tendsto_spikeDensity_measure hB hs hp hJ hφ hc⟩

/-- The entire coordinate divisor-mass family, with its original native measures and forms. -/
theorem full_contract : FullContract :=
  ⟨kernel_contract, wedge_limit_contract, positive_measure_contract⟩

end DifferentialGeometry.ComplexDifferential.CoordinateDivisor
