/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import DifferentialGeometry.Analysis.Integration.Lp.OperatorConvergence
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Sobolev identity cone and domain stationarity

In dimension at least three, actual radial normalization has locally square-
integrable weak derivative. Smooth Euclidean approximations and weak-derivative
closedness construct the chosen coordinate witnesses through the vertex. Their
stress tensor is the trace of the logarithmic Hessian times the identity minus
that Hessian. A dominated integration-by-parts limit proves domain stationarity
for the same witnesses. The target harmonic equation and minimizing property
are separate assertions.

Source: Chow--Jiang--Naber, Chapter1, `ex:cone_projection1`, working v66.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace DeGiorgi

private def regDen {d : ℕ} (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (τ + ‖x‖ ^ 2)

private def regCoord {d : ℕ} (τ : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (regDen τ x)⁻¹ * x j

private def regCoeff {d : ℕ} (τ : ℝ) (j i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ / regDen τ x) *
    ((if i = j then 1 else 0) - regCoord τ i x * regCoord τ j x)

private def coneCoeff {d : ℕ} (j i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (if i = j then 1 else 0) -
    (NormedSpace.normalize x) i * (NormedSpace.normalize x) j

private theorem regDen_pos {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < regDen τ x := by
  exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hτ (sq_nonneg _))

private theorem norm_le_regDen {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ regDen τ x := by
  have hs := Real.sq_sqrt (show 0 ≤ τ + ‖x‖ ^ 2 by positivity)
  have hp := regDen_pos hτ x
  dsimp only [regDen] at hp ⊢
  nlinarith [norm_nonneg x]

private theorem abs_regCoord_le_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : |regCoord τ j x| ≤ 1 := by
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hs := regDen_pos hτ x
  rw [regCoord, abs_mul, abs_inv, abs_of_pos hs]
  calc
    (regDen τ x)⁻¹ * |x j| ≤ (regDen τ x)⁻¹ * regDen τ x :=
      mul_le_mul_of_nonneg_left (hj.trans (norm_le_regDen hτ x)) (inv_nonneg.mpr hs.le)
    _ = 1 := inv_mul_cancel₀ hs.ne'

private theorem abs_normalize_coord_le_one {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |(NormedSpace.normalize x) j| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, NormedSpace.normalize]
  · calc
      |(NormedSpace.normalize x) j| ≤ ‖NormedSpace.normalize x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (NormedSpace.normalize x) j
      _ = 1 := NormedSpace.norm_normalize hx

private theorem abs_regCoeff_le_two {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : |regCoeff τ j i x| ≤ 2 := by
  have hs := regDen_pos hτ x
  have hratio : |‖x‖ / regDen τ x| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hs.le)]
    exact (div_le_one hs).2 (norm_le_regDen hτ x)
  have hprod : |regCoord τ i x * regCoord τ j x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_regCoord_le_one hτ i x) (abs_regCoord_le_one hτ j x)
      (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hd : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  calc
    |regCoeff τ j i x| = |‖x‖ / regDen τ x| *
        |(if i = j then (1 : ℝ) else 0) - regCoord τ i x * regCoord τ j x| := by
      rw [regCoeff, abs_mul]
    _ ≤ 1 * (1 + 1) := mul_le_mul hratio
      ((abs_sub _ _).trans (add_le_add hd hprod)) (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

private theorem abs_coneCoeff_le_two {d : ℕ} (j i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |coneCoeff j i x| ≤ 2 := by
  have hd : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hp : |(NormedSpace.normalize x) i * (NormedSpace.normalize x) j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_normalize_coord_le_one i x)
      (abs_normalize_coord_le_one j x) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  dsimp only [coneCoeff]
  exact (abs_sub _ _).trans (by linarith)

private theorem contDiff_regCoord {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (regCoord τ j : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (regDen τ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
      (fun x => (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne')
  have hj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => x j) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := (⊤ : ℕ∞))
  exact (hs.inv (fun x => (regDen_pos hτ x).ne')).mul hj

private theorem fderiv_regCoord {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (regCoord τ j) x =
      (regDen τ x)⁻¹ • EuclideanSpace.proj j -
        (x j / (regDen τ x) ^ 3) • innerSL ℝ x := by
  have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add τ
  have hroot := hnorm.sqrt (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne'
  have hinv := (hasDerivAt_inv (regDen_pos hτ x).ne').comp_hasFDerivAt x hroot
  have hmul := hinv.mul (EuclideanSpace.proj j).hasFDerivAt
  have heq : regCoord τ j = ((fun y => y⁻¹) ∘ regDen τ *
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    funext y
    rfl
  rw [heq, hmul.fderiv]
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, Function.comp_apply, innerSL_apply_apply, nsmul_eq_mul]
  change (regDen τ x)⁻¹ * v j + x j * (-(regDen τ x ^ 2)⁻¹ *
      ((1 / (2 * regDen τ x)) * (2 * inner ℝ x v))) =
    (regDen τ x)⁻¹ * v j - (x j / regDen τ x ^ 3) * inner ℝ x v
  field_simp [(regDen_pos hτ x).ne']
  ring

private theorem fderiv_regCoord_apply {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (j i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    fderiv ℝ (regCoord τ j) x (EuclideanSpace.single i 1) =
      regCoeff τ j i x * ‖x‖⁻¹ := by
  rw [fderiv_regCoord hτ]
  simp only [sub_apply, smul_apply,
    smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  simp only [regCoeff, regCoord]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    field_simp [(norm_ne_zero_iff.mpr hx), (regDen_pos hτ x).ne']
  · simp only [hij, Ne.symm hij, ite_false]
    field_simp [(norm_ne_zero_iff.mpr hx), (regDen_pos hτ x).ne']

private theorem continuous_regCoeff {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (j i : Fin d) :
    Continuous (regCoeff τ j i : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hs : Continuous (regDen τ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  exact (continuous_norm.div hs (fun x => (regDen_pos hτ x).ne')).mul
    (continuous_const.sub ((contDiff_regCoord hτ i).continuous.mul
      (contDiff_regCoord hτ j).continuous))

private theorem measurable_normalize_coord {d : ℕ} (j : Fin d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) => (NormedSpace.normalize x) j) := by
  convert measurable_norm.inv.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
      using 1
  rfl

private theorem measurable_coneCoeff {d : ℕ} (j i : Fin d) :
    Measurable (coneCoeff j i : EuclideanSpace ℝ (Fin d) → ℝ) :=
  measurable_const.sub ((measurable_normalize_coord i).mul (measurable_normalize_coord j))

private def regParameter (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem regParameter_pos (n : ℕ) : 0 < regParameter n := by
  dsimp only [regParameter]
  positivity

private theorem regDen_tendsto {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => regDen (regParameter n) x) atTop (𝓝 ‖x‖) := by
  have hτ : Tendsto regParameter atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsum : Tendsto (fun n => regParameter n + ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [zero_add] using hτ.add_const (‖x‖ ^ 2)
  simpa only [regDen, Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg x)] using
    (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp hsum

private theorem regCoord_tendsto {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => regCoord (regParameter n) j x) atTop
      (𝓝 ((NormedSpace.normalize x) j)) := by
  by_cases hx : x = 0
  · simp only [hx, regCoord, PiLp.zero_apply, mul_zero, NormedSpace.normalize,
      norm_zero, inv_zero, zero_smul]
    exact tendsto_const_nhds
  · simpa only [regCoord, NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul] using
      ((regDen_tendsto x).inv₀ (norm_ne_zero_iff.mpr hx)).mul_const (x j)

private theorem regCoeff_tendsto {d : ℕ} (j i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    Tendsto (fun n => regCoeff (regParameter n) j i x) atTop (𝓝 (coneCoeff j i x)) := by
  have hratio := (tendsto_const_nhds (x := ‖x‖)).div (regDen_tendsto x) (norm_ne_zero_iff.mpr hx)
  have hprod := (regCoord_tendsto i x).mul (regCoord_tendsto j x)
  have hres := hratio.mul ((tendsto_const_nhds (x := if i = j then (1 : ℝ) else 0)).sub hprod)
  simp only [div_self (norm_ne_zero_iff.mpr hx), one_mul] at hres
  exact hres

section Multipliers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_bounded_mul {p : ℝ≥0∞} {a v : X → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ x ∂μ, |a x| ≤ C)
    (hv : MemLp v p μ) : MemLp (fun x => a x * v x) p μ := by
  apply hv.of_le_mul (c := C) (ha.mul hv.aestronglyMeasurable)
  filter_upwards [hC] with x hx
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (v x))

/-- A private scalar instantiation of the existing operator dominated-convergence
engine. No new convergence theorem or conclusion-bearing fixture is introduced. -/
private theorem tendsto_eLpNorm_bounded_mul {p : ℝ≥0∞} (hp : p ≠ ∞)
    (a : ℕ → X → ℝ) (a₀ : X → ℝ) {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hC : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (a₀ x)))
    {v : X → ℝ} (hv : MemLp v p μ) :
    Tendsto (fun n => eLpNorm (fun x => a n x * v x - a₀ x * v x) p μ)
      atTop (𝓝 0) := by
  let A : ℕ → X → ℝ →L[ℝ] ℝ := fun n x => a n x • ContinuousLinearMap.id ℝ ℝ
  let A₀ : X → ℝ →L[ℝ] ℝ := fun x => a₀ x • ContinuousLinearMap.id ℝ ℝ
  have hA (n : ℕ) : AEStronglyMeasurable (A n) μ :=
    (ha n).smul aestronglyMeasurable_const
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖A n x‖ ≤ C := by
    filter_upwards [hC n] with x hx
    simpa only [A, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one] using hx
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)) := by
    filter_upwards [hlim] with x hx
    exact hx.smul tendsto_const_nhds
  simpa only [A, A₀, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] using
    tendsto_eLpNorm_clm_apply_sub_of_ae_tendsto hp A A₀ hA hbound hconv hv

end Multipliers

private theorem memLp_inv_norm {d : ℕ} (hd : 3 ≤ d) (R : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹) 2
      (volume.restrict (ball 0 R)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹) volume :=
    measurable_norm.inv.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas.restrict).2
  apply integrableOn_ball_of_norm_le_rpow
    (show 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) by
      simpa only [finrank_euclideanSpace_fin] using (show 1 ≤ d by omega))
    (α := 2) (C := 1)
    (show (2 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) by
      simp only [finrank_euclideanSpace_fin]
      exact_mod_cast (show 2 < d by omega))
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖⁻¹)), one_mul,
        Real.rpow_neg (norm_nonneg x), inv_pow]
      simpa only [Real.rpow_two] using le_refl ((‖x‖ ^ 2)⁻¹)
  · exact (measurable_norm.inv.pow_const 2).aestronglyMeasurable

/-- The bounded genuine milestone: a coordinate witness for the actual
normalization map, including the singular vertex, in every dimension at least
three. The explicit stored gradient is used by the later stress calculation. -/
noncomputable def normalizeCoordinateWitness {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (j : Fin d) :
    DeGiorgi.MemW1pWitness 2
      (fun x : EuclideanSpace ℝ (Fin d) => (NormedSpace.normalize x) j) (ball 0 R) := by
  letI : NeZero d := ⟨by omega⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (ball 0 R)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hvertex : ∀ᵐ x ∂μ, x ≠ 0 :=
    ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin d)))
  have hunit : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) 2 μ := memLp_const 1
  have hinv : MemLp (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹) 2 μ :=
    memLp_inv_norm hd R
  have hu (n : ℕ) : MemLp (regCoord (regParameter n) j) 2 μ := by
    simpa only [mul_one] using memLp_bounded_mul
      (contDiff_regCoord (regParameter_pos n) j).continuous.aestronglyMeasurable
      (Eventually.of_forall (abs_regCoord_le_one (regParameter_pos n) j)) hunit
  have hu₀ : MemLp
      (fun x : EuclideanSpace ℝ (Fin d) => (NormedSpace.normalize x) j) 2 μ := by
    simpa only [mul_one] using memLp_bounded_mul
      (measurable_normalize_coord j).aestronglyMeasurable
      (Eventually.of_forall (abs_normalize_coord_le_one j)) hunit
  have hg (n : ℕ) (i : Fin d) :
      MemLp (fun x => regCoeff (regParameter n) j i x * ‖x‖⁻¹) 2 μ :=
    memLp_bounded_mul (continuous_regCoeff (regParameter_pos n) j i).aestronglyMeasurable
      (Eventually.of_forall (abs_regCoeff_le_two (regParameter_pos n) j i)) hinv
  have hg₀ (i : Fin d) : MemLp (fun x => coneCoeff j i x * ‖x‖⁻¹) 2 μ :=
    memLp_bounded_mul (measurable_coneCoeff j i).aestronglyMeasurable
      (Eventually.of_forall (abs_coneCoeff_le_two j i)) hinv
  have hweak (n : ℕ) (i : Fin d) :
      DeGiorgi.HasWeakPartialDeriv i (fun x => regCoeff (regParameter n) j i x * ‖x‖⁻¹)
        (regCoord (regParameter n) j) (ball 0 R) := by
    apply (DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn
      isOpen_ball ((contDiff_regCoord (regParameter_pos n) j).of_le
        (by simp)).contDiffOn i).congr_ae (Eventually.of_forall fun _ => rfl)
    filter_upwards [hvertex] with x hx
    exact fderiv_regCoord_apply (regParameter_pos n) j i hx
  have huconv : Tendsto
      (fun n => eLpNorm (fun x => regCoord (regParameter n) j x -
        (NormedSpace.normalize x) j) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_one] using tendsto_eLpNorm_bounded_mul (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n => regCoord (regParameter n) j)
      (fun x => (NormedSpace.normalize x) j)
      (fun n => (contDiff_regCoord (regParameter_pos n) j).continuous.aestronglyMeasurable)
      (fun n => Eventually.of_forall (abs_regCoord_le_one (regParameter_pos n) j))
      (Eventually.of_forall (regCoord_tendsto j)) hunit
  have hgconv (i : Fin d) : Tendsto
      (fun n => eLpNorm (fun x => regCoeff (regParameter n) j i x * ‖x‖⁻¹ -
        coneCoeff j i x * ‖x‖⁻¹) 2 μ) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_bounded_mul (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n => regCoeff (regParameter n) j i) (coneCoeff j i)
      (fun n => (continuous_regCoeff (regParameter_pos n) j i).aestronglyMeasurable)
      (fun n => Eventually.of_forall (abs_regCoeff_le_two (regParameter_pos n) j i))
      ?_ hinv
    filter_upwards [hvertex] with x hx
    exact regCoeff_tendsto j i hx
  refine { memLp := hu₀
           weakGrad := fun x => WithLp.toLp 2 (fun i => coneCoeff j i x * ‖x‖⁻¹)
           weakGrad_component_memLp := hg₀
           isWeakGrad := ?_ }
  intro i
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) i hu (fun n => hg n i) hu₀ (hg₀ i)
    (fun n => hweak n i) huconv (hgconv i)

/-- The stored weak gradient is the classical formula with inverse-zero convention.
This is an identity of the chosen witness, not an a.e. replacement by a new one. -/
private theorem normalizeCoordinateWitness_weakGrad_apply {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (normalizeCoordinateWitness hd R j).weakGrad x i =
      (if i = j then 1 else 0) / ‖x‖ - x i * x j / ‖x‖ ^ 3 := by
  change coneCoeff j i x * ‖x‖⁻¹ = _
  by_cases hx : x = 0
  · simp [hx, coneCoeff, NormedSpace.normalize]
  · simp only [coneCoeff, NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    field_simp [norm_ne_zero_iff.mpr hx]

/-- Vector form of the same stored gradient. -/
private theorem normalizeCoordinateWitness_weakGrad {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (normalizeCoordinateWitness hd R j).weakGrad x =
      ‖x‖⁻¹ • EuclideanSpace.single j 1 - (x j / ‖x‖ ^ 3) • x := by
  ext i
  rw [normalizeCoordinateWitness_weakGrad_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp only [div_eq_mul_inv] <;> ring

/-- The project's actual weak differential, assembled from these same coordinate
witnesses, is the tangential derivative of radial normalization. -/
theorem weakDifferential_normalizeCoordinateWitness {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    DeGiorgi.weakDifferential (normalizeCoordinateWitness hd R) x v =
      ‖x‖⁻¹ • v - (inner ℝ x v / ‖x‖ ^ 3) • x := by
  ext j
  rw [DeGiorgi.weakDifferential_apply_component, normalizeCoordinateWitness_weakGrad]
  simp only [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- The chosen weak differential annihilates the radial direction everywhere,
including the inverse-zero value selected at the vertex. -/
theorem weakDifferential_normalizeCoordinateWitness_radial {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    DeGiorgi.weakDifferential (normalizeCoordinateWitness hd R) x x = 0 := by
  rw [weakDifferential_normalizeCoordinateWitness, real_inner_self_eq_norm_sq]
  by_cases hx : x = 0
  · simp [hx]
  · have hc : ‖x‖ ^ 2 / ‖x‖ ^ 3 = ‖x‖⁻¹ := by
      field_simp [norm_ne_zero_iff.mpr hx]
    rw [hc, sub_self]

end DeGiorgi
end

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section

namespace DeGiorgi

private def logGradientCoord {d : ℕ} (τ : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (τ + ‖x‖ ^ 2)⁻¹ * x i

private def logHessian {d : ℕ} (τ : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (if i = j then 1 else 0) / (τ + ‖x‖ ^ 2) -
    2 * x i * x j / (τ + ‖x‖ ^ 2) ^ 2

private theorem contDiff_logGradientCoord {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (logGradientCoord τ i : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => x i) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := (⊤ : ℕ∞))
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).inv
    (fun x => (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne')).mul hi

private theorem fderiv_logGradientCoord {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logGradientCoord τ i) x (EuclideanSpace.single j 1) =
      logHessian τ i j x := by
  have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add τ
  have hinv := (hasDerivAt_inv (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne').comp_hasFDerivAt
    x hnorm
  have hprod := hinv.mul (EuclideanSpace.proj i).hasFDerivAt
  have heq : logGradientCoord τ i =
      (((fun y : ℝ => y⁻¹) ∘ fun x : EuclideanSpace ℝ (Fin d) => τ + ‖x‖ ^ 2) *
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    funext y
    rfl
  rw [heq, hprod.fderiv]
  simp only [logHessian, add_apply, smul_apply, Function.comp_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, smul_eq_mul,
    nsmul_eq_mul, div_eq_mul_inv]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  · simp only [hij, ite_false]
    ring

private theorem continuous_logHessian {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (i j : Fin d) :
    Continuous (logHessian τ i j : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hq : Continuous (fun x : EuclideanSpace ℝ (Fin d) => τ + ‖x‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hn (x : EuclideanSpace ℝ (Fin d)) : τ + ‖x‖ ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne'
  exact (continuous_const.div hq hn).sub
    (((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
      (EuclideanSpace.proj j).continuous).div (hq.pow 2) (fun x => pow_ne_zero 2 (hn x)))

/-- Ordinary integration by parts twice; only derivatives of the compact test
are commuted. The input scalar field needs C¹, not C³. -/
private theorem integral_partial_mul_partial_swap {d : ℕ}
    {f ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hψs : tsupport ψ ⊆ Ω)
    (v w : EuclideanSpace ℝ (Fin d)) :
    (∫ x in Ω, fderiv ℝ f x v * fderiv ℝ ψ x w) =
      ∫ x in Ω, fderiv ℝ f x w * fderiv ℝ ψ x v := by
  have hdψ (a : EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ 1 (fun x => fderiv ℝ ψ x a) :=
    (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hleft := DifferentialGeometry.Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (μ := volume) hΩ hf.contDiffOn (hdψ w) (hψc.fderiv_apply ℝ w)
    ((tsupport_fderiv_apply_subset ℝ w).trans hψs) v
  have hright := DifferentialGeometry.Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (μ := volume) hΩ hf.contDiffOn (hdψ v) (hψc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hψs) w
  have hD (a b x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => fderiv ℝ ψ y a) x b =
        fderiv ℝ (fderiv ℝ ψ) x b a := by
    rw [fderiv_clm_apply
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (differentiableAt_const a)]
    simp
  have hsym (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => fderiv ℝ ψ y w) x v =
        fderiv ℝ (fun y => fderiv ℝ ψ y v) x w := by
    simp only [hD]
    exact hψ.contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  simp_rw [hsym] at hleft
  linarith only [hleft, hright]

private theorem abs_logHessian_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (i j : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    |logHessian τ i j x| ≤ 3 / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : 0 < τ + ‖x‖ ^ 2 := add_pos_of_nonneg_of_pos hτ (sq_pos_of_pos hr)
  have hqge : ‖x‖ ^ 2 ≤ τ + ‖x‖ ^ 2 := le_add_of_nonneg_left hτ
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hprod : |x i * x j| ≤ ‖x‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) hr.le
  have hdiag : |(if i = j then (1 : ℝ) else 0) / (τ + ‖x‖ ^ 2)| ≤
      1 / ‖x‖ ^ 2 := by
    rw [abs_div, abs_of_pos hq]
    calc
      _ ≤ 1 / (τ + ‖x‖ ^ 2) := by
        gcongr
        split_ifs <;> norm_num
      _ ≤ 1 / ‖x‖ ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hr) hqge
  have hfrac : ‖x‖ ^ 2 / (τ + ‖x‖ ^ 2) ^ 2 ≤ 1 / ‖x‖ ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hr)).2
    nlinarith [sq_le_sq₀ (sq_nonneg ‖x‖) hq.le |>.2 hqge]
  have hoff : |2 * x i * x j / (τ + ‖x‖ ^ 2) ^ 2| ≤ 2 / ‖x‖ ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (τ + ‖x‖ ^ 2))]
    have hnum : |2 * x i * x j| ≤ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_assoc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
        mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ (2 * ‖x‖ ^ 2) / (τ + ‖x‖ ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 2 * (‖x‖ ^ 2 / (τ + ‖x‖ ^ 2) ^ 2) := by ring
      _ ≤ 2 * (1 / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 2 / ‖x‖ ^ 2 := by ring
  dsimp only [logHessian]
  apply (abs_sub _ _).trans
  calc
    _ ≤ 1 / ‖x‖ ^ 2 + 2 / ‖x‖ ^ 2 := add_le_add hdiag hoff
    _ = 3 / ‖x‖ ^ 2 := by ring

private theorem logHessian_tendsto {d : ℕ} (i j : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => logHessian (1 / ((n : ℝ) + 1)) i j x)
      atTop (𝓝 (logHessian 0 i j x)) := by
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + ‖x‖ ^ 2)
      atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const (‖x‖ ^ 2)
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have ht := ((tendsto_const_nhds (x := if i = j then (1 : ℝ) else 0)).div hq hn).sub
    ((tendsto_const_nhds (x := 2 * x i * x j)).div (hq.pow 2) (pow_ne_zero 2 hn))
  simp only [logHessian, zero_add]
  convert ht using 1

private theorem integrable_inv_norm_sq {d : ℕ} (hd : 3 ≤ d) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => 1 / ‖x‖ ^ 2) (ball 0 R) := by
  apply integrableOn_ball_of_norm_le_rpow
    (show 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) by
      simpa only [finrank_euclideanSpace_fin] using (show 1 ≤ d by omega))
    (α := 2) (C := 1)
    (show (2 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) by
      simp only [finrank_euclideanSpace_fin]
      exact_mod_cast (show 2 < d by omega))
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul,
        Real.rpow_neg (norm_nonneg x), one_div]
      simpa only [Real.rpow_two] using le_refl ((‖x‖ ^ 2)⁻¹)
  · exact (measurable_const.div (measurable_norm.pow_const 2)).aestronglyMeasurable

private theorem tendsto_integral_logHessian_mul {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    (i j : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun n : ℕ => ∫ x in ball 0 R,
      logHessian (1 / ((n : ℝ) + 1)) i j x * ψ x) atTop
      (𝓝 (∫ x in ball 0 R, logHessian 0 i j x * ψ x)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hC0 : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0)
  refine tendsto_integral_of_dominated_convergence
    (fun x => (3 * C) * (1 / ‖x‖ ^ 2)) ?_
    ((integrable_inv_norm_sq hd R).const_mul (3 * C)) ?_ ?_
  · intro n
    exact ((continuous_logHessian (by positivity) i j).mul hψ).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin d)))] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ (3 / ‖x‖ ^ 2) * C := mul_le_mul (abs_logHessian_le (by positivity) i j hx)
        (hC x) (norm_nonneg _) (by positivity)
      _ = (3 * C) * (1 / ‖x‖ ^ 2) := by ring
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin d)))] with x hx
    exact (logHessian_tendsto i j hx).mul_const (ψ x)

private theorem integrable_logHessian_zero_mul {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    (i j : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    IntegrableOn (fun x => logHessian 0 i j x * ψ x) (ball 0 R) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  apply ((integrable_inv_norm_sq hd R).const_mul (3 * C)).mono' ?_ ?_
  · have hh : Measurable (logHessian 0 i j : EuclideanSpace ℝ (Fin d) → ℝ) := by
      unfold logHessian
      fun_prop
    exact (hh.mul hψ.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : EuclideanSpace ℝ (Fin d)))] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ (3 / ‖x‖ ^ 2) * C := mul_le_mul (abs_logHessian_le (by norm_num) i j hx)
        (hC x) (norm_nonneg _) (by positivity)
      _ = (3 * C) * (1 / ‖x‖ ^ 2) := by ring

/-- The limiting Hessian retains the pairwise cancellation across the singular
point because its entries are dominated by 3/|x|², integrable for d≥3. -/
private theorem integral_logHessian_pair {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    (i j : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball 0 R) :
    (∫ x in ball 0 R, logHessian 0 i i x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
      ∫ x in ball 0 R, logHessian 0 i j x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  have hD (a : Fin d) : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1)) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hl := tendsto_integral_logHessian_mul hd R i i (hD j)
    (hψc.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have hr := tendsto_integral_logHessian_mul hd R i j (hD i)
    (hψc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  apply tendsto_nhds_unique hl
  apply hr.congr' (Eventually.of_forall fun n => ?_)
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  simpa only [fderiv_logGradientCoord hp] using
    (integral_partial_mul_partial_swap
      ((contDiff_logGradientCoord hp i).of_le (by simp)) hψ hψc isOpen_ball hψs
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm

private theorem cone_gradientColumn {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    DeGiorgi.weakGradientColumn (normalizeCoordinateWitness hd R) x i =
      ‖x‖⁻¹ • EuclideanSpace.single i 1 - (x i / ‖x‖ ^ 3) • x := by
  rw [← DeGiorgi.weakDifferential_single, weakDifferential_normalizeCoordinateWitness]
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

private theorem cone_inner_gradientColumns {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    inner ℝ (DeGiorgi.weakGradientColumn (normalizeCoordinateWitness hd R) x i)
      (DeGiorgi.weakGradientColumn (normalizeCoordinateWitness hd R) x j) =
      (if i = j then 1 else 0) / ‖x‖ ^ 2 - x i * x j / ‖x‖ ^ 4 := by
  rw [cone_gradientColumn, cone_gradientColumn]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, PiLp.single_apply, real_inner_self_eq_norm_sq]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      field_simp [norm_ne_zero_iff.mpr hx]
      ring
    · simp only [hij, Ne.symm hij, ite_false]
      field_simp [norm_ne_zero_iff.mpr hx]
      ring

/-- The actual stored weak gradient has the classical cone energy density,
with the inverse-zero convention at its single exceptional point. -/
theorem weakEnergyDensity_normalizeCoordinateWitness {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    DeGiorgi.weakEnergyDensity (normalizeCoordinateWitness hd R) x =
      ((d : ℝ) - 1) / ‖x‖ ^ 2 := by
  have hs : (∑ i : Fin d, (x i) ^ 2) = ‖x‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq x).symm
  calc
    _ = ∑ i : Fin d, (1 / ‖x‖ ^ 2 - (x i) ^ 2 / ‖x‖ ^ 4) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← real_inner_self_eq_norm_sq, cone_inner_gradientColumns]
      simp only [ite_true, sq]
    _ = (d : ℝ) / ‖x‖ ^ 2 - ‖x‖ ^ 2 / ‖x‖ ^ 4 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = ((d : ℝ) - 1) / ‖x‖ ^ 2 := by
      by_cases hx : x = 0
      · simp [hx]
      · field_simp [norm_ne_zero_iff.mpr hx]

private theorem sum_logHessian_diag {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (∑ a : Fin d, logHessian 0 a a x) = ((d : ℝ) - 2) / ‖x‖ ^ 2 := by
  simp only [logHessian, zero_add, ite_true, Finset.sum_sub_distrib]
  have hs : (∑ a : Fin d, x a * x a) = ‖x‖ ^ 2 := by
    simpa only [sq] using (EuclideanSpace.real_norm_sq_eq x).symm
  simp_rw [mul_assoc (2 : ℝ), ← Finset.sum_div, ← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [norm_ne_zero_iff.mpr hx]

private theorem cone_stress_eq_trace_sub_logHessian {d : ℕ} (hd : 3 ≤ d)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    DeGiorgi.weakStressEnergy (normalizeCoordinateWitness hd R) x i j =
      (if i = j then ∑ a : Fin d, logHessian 0 a a x else 0) - logHessian 0 i j x := by
  rw [DeGiorgi.weakStressEnergy, weakEnergyDensity_normalizeCoordinateWitness,
    cone_inner_gradientColumns, sum_logHessian_diag]
  dsimp only [logHessian]
  simp only [zero_add]
  by_cases hx : x = 0
  · simp [hx]
  · split_ifs <;> field_simp [norm_ne_zero_iff.mpr hx] <;> ring

/-- Domain stationarity for the same actual normalization witnesses. This does
not assert the nonlinear target equation or an energy-minimizing property. -/
theorem isDomainStationary_normalizeCoordinateWitness {d : ℕ} (hd : 3 ≤ d) (R : ℝ) :
    DeGiorgi.IsDomainStationary (normalizeCoordinateWitness hd R) := by
  intro X hX hXc hXs
  let DX (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    (fderiv ℝ X x (EuclideanSpace.single i 1)) j
  have hψ (j : Fin d) : ContDiff ℝ 2 (fun x => X x j) :=
    ((EuclideanSpace.proj j).contDiff.comp hX).of_le (by simp)
  have hψc (j : Fin d) : HasCompactSupport (fun x => X x j) :=
    hXc.comp_left (g := EuclideanSpace.proj j) (map_zero _)
  have hψs (j : Fin d) : tsupport (fun x => X x j) ⊆ ball 0 R :=
    (tsupport_comp_subset (g := EuclideanSpace.proj j) (map_zero _) X).trans hXs
  have hD (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => X y j) x (EuclideanSpace.single i 1) = DX i j x := by
    have heq : (fun y => X y j) = (EuclideanSpace.proj j) ∘ X := rfl
    rw [heq, ((EuclideanSpace.proj j).hasFDerivAt.comp x
      ((hX.differentiable (by simp)) x).hasFDerivAt).fderiv]
    rfl
  have hDc (i j : Fin d) : Continuous (DX i j) := by
    exact (EuclideanSpace.proj j).continuous.comp
      ((hX.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDsc (i j : Fin d) : HasCompactSupport (DX i j) :=
    (hXc.fderiv_apply ℝ (EuclideanSpace.single i 1)).comp_left
      (g := EuclideanSpace.proj j) (map_zero _)
  have hint (a b i j : Fin d) :
      IntegrableOn (fun x => logHessian 0 a b x * DX i j x) (ball 0 R) :=
    integrable_logHessian_zero_mul hd R a b (hDc i j) (hDsc i j)
  have hpair (i j : Fin d) :
      (∫ x in ball 0 R, logHessian 0 i i x * DX j j x) =
        ∫ x in ball 0 R, logHessian 0 i j x * DX i j x := by
    simpa only [hD] using integral_logHessian_pair hd R i j (hψ j) (hψc j) (hψs j)
  have hexp (x : EuclideanSpace ℝ (Fin d)) :
      (∑ i : Fin d, ∑ j : Fin d,
        DeGiorgi.weakStressEnergy (normalizeCoordinateWitness hd R) x i j * DX i j x) =
      ∑ i : Fin d, ∑ j : Fin d,
        (logHessian 0 i i x * DX j j x - logHessian 0 i j x * DX i j x) := by
    simp_rw [cone_stress_eq_trace_sub_logHessian, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    exact Finset.sum_comm
  change (∫ x in ball 0 R, ∑ i : Fin d, ∑ j : Fin d,
    DeGiorgi.weakStressEnergy (normalizeCoordinateWitness hd R) x i j * DX i j x) = 0
  simp_rw [hexp]
  have hintdiff (i j : Fin d) : IntegrableOn
      (fun x => logHessian 0 i i x * DX j j x - logHessian 0 i j x * DX i j x)
      (ball 0 R) := (hint i i j j).sub (hint i j i j)
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hintdiff i j))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hintdiff i j)]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = (∫ x in ball 0 R, logHessian 0 i i x * DX j j x) -
        ∫ x in ball 0 R, logHessian 0 i j x * DX i j x :=
      integral_sub (hint i i j j) (hint i j i j)
    _ = 0 := by rw [hpair, sub_self]

end DeGiorgi
end
