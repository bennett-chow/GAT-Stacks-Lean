/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicRadialVirial
import HarmonicMaps.Analysis.Sobolev.IntrinsicDirectionalIntegrability
import HarmonicMaps.MeasureTheory.TruncatedRadialIntegral

/-! # The truncated radial virial estimate for actual intrinsic H1 maps

The smooth approximation is passed through actual energy and directional
densities on one compact normal ball. No null-sphere assumption is used.

Source: Chow--Jiang--Naber, Chapter4, `l:regularized_energy:curved_drops`
and `e:regularized_energy:curved_uniform_budget`, V155. These APIs use global
intrinsic H1 witnesses; identification for maps defined only on the original
source ball is a separate obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

private theorem abs_truncated_virial_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {e f J : α → ℝ}
    (he : Integrable e μ) (hf : AEStronglyMeasurable f μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hef : Integrable (fun x => e x * f x) μ)
    (hJ : Integrable J μ) (m C r : ℝ)
    (hv : ∀ δ : ℝ, 0 < δ →
      |∫ x, ((m - 2) * Real.smoothTruncatedLinear δ (f x / r ^ 2) +
          2 * (deriv (Real.smoothTruncatedLinear δ) (f x / r ^ 2) / r ^ 2) * f x) *
          e x - 2 * (deriv (Real.smoothTruncatedLinear δ) (f x / r ^ 2) / r ^ 2) * J x ∂μ| ≤
        C * ∫ x, e x * Real.smoothTruncatedLinear δ (f x / r ^ 2) ∂μ) :
    |(m - 2) * (∫ x, e x * max (1 - 2 * (f x / r ^ 2)) 0 ∂μ) +
      (2 / r ^ 2) * (∫ x, e x * f x * (if f x / r ^ 2 < 1 / 2 then -2 else 0) ∂μ) -
      (2 / r ^ 2) * (∫ x, J x * (if f x / r ^ 2 < 1 / 2 then -2 else 0) ∂μ)| ≤
      C * ∫ x, e x * max (1 - 2 * (f x / r ^ 2)) 0 ∂μ := by
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q : α → ℝ := fun x => f x / r ^ 2
  have hq : AEStronglyMeasurable q μ := by
    simpa only [q, div_eq_mul_inv] using hf.mul_const (r ^ 2)⁻¹
  have hq₀ : ∀ᵐ x ∂μ, 0 ≤ q x := hf₀.mono fun x hx => div_nonneg hx (sq_nonneg r)
  have hA := Real.tendsto_integral_smoothTruncatedLinear he hq hq₀ hδ hlim
  have hB := Real.tendsto_integral_deriv_smoothTruncatedLinear hef hq hδ hlim
  have hD := Real.tendsto_integral_deriv_smoothTruncatedLinear hJ hq hδ hlim
  have hleft := (((hA.const_mul (m - 2)).add (hB.const_mul (2 / r ^ 2))).sub
    (hD.const_mul (2 / r ^ 2))).abs
  apply le_of_tendsto_of_tendsto hleft (hA.const_mul C)
  filter_upwards with j
  have hAi : Integrable (fun x => e x * Real.smoothTruncatedLinear (δ j) (q x)) μ := by
    refine he.mul_bdd (c := 1)
      ((Real.contDiff_smoothTruncatedLinear _).continuous.comp_aestronglyMeasurable hq) ?_
    filter_upwards [hq₀] with x hx
    rw [Real.norm_of_nonneg (Real.smoothTruncatedLinear_nonneg (hδ j))]
    exact (Real.smoothTruncatedLinear_le (hδ j)).trans
      (max_le (by linarith) (by norm_num) : max (1 - 2 * q x) 0 ≤ 1)
  have hd (w : α → ℝ) (hw : Integrable w μ) :
      Integrable (fun x => w x * deriv (Real.smoothTruncatedLinear (δ j)) (q x)) μ := by
    have hdcont := (Real.contDiff_smoothTruncatedLinear (δ j)).continuous_deriv (by simp)
    refine hw.mul_bdd (c := 2) (hdcont.comp_aestronglyMeasurable hq) ?_
    exact Eventually.of_forall fun x => Real.norm_deriv_smoothTruncatedLinear_le _ _
  have heq : (fun x =>
      ((m - 2) * Real.smoothTruncatedLinear (δ j) (q x) +
          2 * (deriv (Real.smoothTruncatedLinear (δ j)) (q x) / r ^ 2) * f x) * e x -
        2 * (deriv (Real.smoothTruncatedLinear (δ j)) (q x) / r ^ 2) * J x) =
      fun x => (m - 2) * (e x * Real.smoothTruncatedLinear (δ j) (q x)) +
        (2 / r ^ 2) * (e x * f x * deriv (Real.smoothTruncatedLinear (δ j)) (q x)) -
        (2 / r ^ 2) * (J x * deriv (Real.smoothTruncatedLinear (δ j)) (q x)) := by
    funext x
    ring
  have hh := hv (δ j) (hδ j)
  change |∫ x, _ ∂μ| ≤ _ at hh
  have hAB : Integrable (fun x => (m - 2) * (e x * Real.smoothTruncatedLinear (δ j) (q x)) +
      (2 / r ^ 2) * (e x * f x * deriv (Real.smoothTruncatedLinear (δ j)) (q x))) μ :=
    (hAi.const_mul (m - 2)).add ((hd _ hef).const_mul (2 / r ^ 2))
  rw [heq, integral_sub hAB ((hd _ hJ).const_mul (2 / r ^ 2)),
    integral_add (hAi.const_mul (m - 2)) ((hd _ hef).const_mul (2 / r ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  exact hh

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem halfSquaredDistance_div_lt_half_iff (p x : M) {r : ℝ}
    (hr : 0 < r) (hfin : riemannianEDistOf g p x ≠ ⊤) :
    ((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2 < 1 / 2 ↔
      x ∈ riemannianBallOf g p r := by
  change _ ↔ riemannianEDistOf g p x < ENNReal.ofReal r
  rw [ENNReal.lt_ofReal_iff_toReal_lt hfin, div_lt_iff₀ (sq_pos_of_pos hr)]
  constructor <;> intro hh <;> nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g p x)]

omit [I.Boundaryless] in
private theorem integral_mul_radial_indicator (p : M) {r S : ℝ}
    (hr : 0 < r) (hrS : r < S) (e : M → ℝ) :
    (∫ x in riemannianBallOf g p S, e x *
      (if ((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2 < 1 / 2
        then (-2 : ℝ) else 0) ∂riemannianVolumeMeasure I M g) =
      -2 * ∫ x in riemannianBallOf g p r, e x ∂riemannianVolumeMeasure I M g := by
  classical
  have hS : IsOpen (riemannianBallOf g p S) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsmall : IsOpen (riemannianBallOf g p r) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsub : riemannianBallOf g p r ⊆ riemannianBallOf g p S :=
    riemannianBallOf_mono g p hrS.le
  have heq : (fun x => e x *
      (if ((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2 < 1 / 2
        then (-2 : ℝ) else 0)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
          (riemannianBallOf g p S)]
      (fun x => -2 * (riemannianBallOf g p r).indicator e x) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hiff := halfSquaredDistance_div_lt_half_iff p x hr (ne_top_of_lt hx)
    by_cases hh : x ∈ riemannianBallOf g p r
    · rw [ite_eq_left (hiff.mpr hh), indicator_of_mem hh]
      ring
    · rw [ite_eq_right (fun ha => hh (hiff.mp ha)), indicator_of_notMem hh]
      ring
  rw [integral_congr_ae heq, integral_const_mul, integral_indicator hsmall.measurableSet,
    Measure.restrict_restrict hsmall.measurableSet, inter_eq_left.mpr hsub]

omit [I.Boundaryless] in
private theorem integral_mul_truncated_radial_eq (p : M) {r S : ℝ}
    (hr : 0 < r) (hrS : r < S) (e : M → ℝ) :
    (∫ x in riemannianBallOf g p S, e x *
      max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2)) 0
        ∂riemannianVolumeMeasure I M g) =
      ∫ x in riemannianBallOf g p r, e x *
        max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2)) 0
          ∂riemannianVolumeMeasure I M g := by
  classical
  let F := fun x => e x *
    max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2)) 0
  have hS : IsOpen (riemannianBallOf g p S) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsmall : IsOpen (riemannianBallOf g p r) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have heq : F =ᵐ[(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g p S)]
      (riemannianBallOf g p r).indicator F := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    by_cases hh : x ∈ riemannianBallOf g p r
    · exact (indicator_of_mem hh F).symm
    · rw [indicator_of_notMem hh]
      have hval := not_lt.mp (fun ha => hh
        ((halfSquaredDistance_div_lt_half_iff p x hr (ne_top_of_lt hx)).mp ha))
      dsimp only [F]
      rw [max_eq_right (by linarith), mul_zero]
  change (∫ x in riemannianBallOf g p S, F x ∂riemannianVolumeMeasure I M g) = _
  rw [integral_congr_ae heq, integral_indicator hsmall.measurableSet,
    Measure.restrict_restrict hsmall.measurableSet,
    inter_eq_left.mpr (riemannianBallOf_mono g p hrS.le)]

/-- Smooth radial tests give the truncated virial estimate on the actual
metric ball for the original intrinsic H1 map and volume. -/
theorem IsIntrinsicDomainStationary.abs_regularized_virial_le
    {n : ℕ} {u : M → Fin n → ℝ}
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {R r ε : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    (heik : ∀ q ∈ riemannianBallOf g p R,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (hr : 0 < r) (hrR : r < R)
    (herr : ∀ x ∈ riemannianClosedBallOf g p r, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ ε * g.inner x v v) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    let e := weakIntrinsicEnergyDensity hu
    let A := ∫ x in riemannianBallOf g p r,
      e x * max (1 - 2 * (f x / r ^ 2)) 0 ∂riemannianVolumeMeasure I M g
    |((Module.finrank ℝ E : ℝ) - 2) * A -
      (4 / r ^ 2) * (∫ x in riemannianBallOf g p r, e x * f x
        ∂riemannianVolumeMeasure I M g) +
      (4 / r ^ 2) * (∫ x in riemannianBallOf g p r,
        ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2 ∂riemannianVolumeMeasure I M g)| ≤
      ((Module.finrank ℝ E : ℝ) + 2) * ε * A := by
  classical
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
  let e := weakIntrinsicEnergyDensity hu
  let J := fun x => ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2
  let S := (r + R) / 2
  have hrS : r < S := by dsimp only [S]; linarith
  have hSR : S < R := by dsimp only [S]; linarith
  have hR : 0 < R := hr.trans hrR
  have hS : IsOpen (riemannianBallOf g p S) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hRopen : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hSc : IsCompact (riemannianClosedBallOf g p S) :=
    hRc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p S)
      (riemannianClosedBallOf_mono g p hSR.le)
  have hclosed : riemannianClosedBallOf g p S ⊆ riemannianBallOf g p R := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hSR)
  have hballClosed : riemannianBallOf g p S ⊆ riemannianClosedBallOf g p S :=
    fun _ hx => (show riemannianEDistOf g p _ ≤ ENNReal.ofReal S from hx.le)
  have hfS := hf.mono (riemannianBallOf_mono g p hSR.le)
  have he : IntegrableOn e (riemannianBallOf g p S) (riemannianVolumeMeasure I M g) :=
    (integrable_weakIntrinsicEnergyDensity hu).integrableOn
  have hef : IntegrableOn (fun x => e x * f x) (riemannianBallOf g p S)
      (riemannianVolumeMeasure I M g) :=
    he.mul_continuousOn_of_subset (hf.mono hclosed).continuousOn hS.measurableSet
      hSc hballClosed
  have hJ : IntegrableOn J (riemannianBallOf g p S) (riemannianVolumeMeasure I M g) :=
    (integrableOn_sum_sq_mvfderiv_weakGrad hu hSc hRopen hclosed hf).mono_set hballClosed
  have hh := abs_truncated_virial_limit he (hfS.continuousOn.aestronglyMeasurable hS.measurableSet)
    (Eventually.of_forall fun x => by positivity) hef hJ
    (Module.finrank ℝ E) (((Module.finrank ℝ E : ℝ) + 2) * ε) r
  have hbound : ∀ δ : ℝ, 0 < δ →
      |∫ x in riemannianBallOf g p S,
        (((Module.finrank ℝ E : ℝ) - 2) * Real.smoothTruncatedLinear δ (f x / r ^ 2) +
          2 * (deriv (Real.smoothTruncatedLinear δ) (f x / r ^ 2) / r ^ 2) * f x) * e x -
          2 * (deriv (Real.smoothTruncatedLinear δ) (f x / r ^ 2) / r ^ 2) * J x
            ∂riemannianVolumeMeasure I M g| ≤
        (((Module.finrank ℝ E : ℝ) + 2) * ε) * ∫ x in riemannianBallOf g p S,
          e x * Real.smoothTruncatedLinear δ (f x / r ^ 2) ∂riemannianVolumeMeasure I M g := by
    intro δ hδ
    have hv := (h.abs_integral_radial_virial_le p hSc hfS
      (fun x hx => heik x (riemannianBallOf_mono g p hSR.le hx)) hr hrS
      (Real.smoothTruncatedLinear δ) (Real.contDiff_smoothTruncatedLinear δ)
      (fun t ht => Real.smoothTruncatedLinear_of_half_le hδ ht) herr).2
    dsimp only at hv
    have hη : (fun x =>
        |(riemannianBallOf g p S).indicator
          (fun x => Real.smoothTruncatedLinear δ (f x / r ^ 2)) x| * e x) =
        (riemannianBallOf g p S).indicator
          (fun x => e x * Real.smoothTruncatedLinear δ (f x / r ^ 2)) := by
      funext x
      by_cases hx : x ∈ riemannianBallOf g p S
      · rw [indicator_of_mem hx, indicator_of_mem hx,
          abs_of_nonneg (Real.smoothTruncatedLinear_nonneg hδ)]
        ring
      · simp only [indicator_of_notMem hx, abs_zero, zero_mul]
    rw [integral_indicator hS.measurableSet, hη, integral_indicator hS.measurableSet] at hv
    exact hv
  specialize hh hbound
  dsimp only [f, e, J] at hh ⊢
  rw [integral_mul_truncated_radial_eq p hr hrS,
    integral_mul_radial_indicator p hr hrS, integral_mul_radial_indicator p hr hrS] at hh
  convert hh using 1
  congr 1
  ring

omit [I.Boundaryless] in
/-- The book's truncated regularized intrinsic Dirichlet energy, without a
factor one half. The literal metric-ball integral excludes other components. -/
def regularizedIntrinsicDirichletEnergy {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (r : ℝ) : ℝ :=
  r ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in riemannianBallOf g p r,
    weakIntrinsicEnergyDensity hu x *
      max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2)) 0
        ∂riemannianVolumeMeasure I M g

omit [I.Boundaryless] in
/-- Any larger ambient metric ball can be used for the same truncated energy. -/
theorem regularizedIntrinsicDirichletEnergy_eq_integral_outerBall
    {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    regularizedIntrinsicDirichletEnergy hu p r =
      r ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in riemannianBallOf g p R,
        weakIntrinsicEnergyDensity hu x *
          max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) / r ^ 2)) 0
            ∂riemannianVolumeMeasure I M g := by
  rw [integral_mul_truncated_radial_eq p hr hrR]
  rfl

omit [I.Boundaryless] in
/-- The intrinsic truncated energy is nonnegative at nonnegative radii. -/
theorem regularizedIntrinsicDirichletEnergy_nonneg
    {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ regularizedIntrinsicDirichletEnergy hu p r := by
  apply mul_nonneg (Real.rpow_nonneg hr _)
  apply integral_nonneg
  intro x
  exact mul_nonneg (weakIntrinsicEnergyDensity_nonneg hu x) (le_max_right _ _)

omit [I.Boundaryless] in
/-- The regularized intrinsic energy is bounded by the scaled full energy on
the same actual ball, since its cutoff lies between zero and one. -/
theorem regularizedIntrinsicDirichletEnergy_le_scaled_energy
    {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) {r : ℝ}
    (hr : 0 ≤ r) :
    regularizedIntrinsicDirichletEnergy hu p r ≤ r ^ (2 - (Module.finrank ℝ E : ℝ)) *
      ∫ x in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu x
        ∂riemannianVolumeMeasure I M g := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr _)
  apply integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (weakIntrinsicEnergyDensity_nonneg hu x)
      (le_max_right _ _)) (integrable_weakIntrinsicEnergyDensity hu).integrableOn
  apply Eventually.of_forall
  intro x
  apply mul_le_of_le_one_right (weakIntrinsicEnergyDensity_nonneg hu x)
  apply max_le _ (by norm_num)
  have hq : 0 ≤ (1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2 / r ^ 2 := by
    positivity
  linarith

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem halfSquaredDistance_measurable (p : M) :
    Measurable (fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2) :=
  measurable_const.mul
    ((ENNReal.measurable_toReal.comp (continuous_riemannianEDist g p).measurable).pow_const 2)

omit [I.Boundaryless] in
private theorem ae_halfSquaredDistance_bound (p : M) (R : ℝ) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g p R),
      ‖(1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2‖ ≤ R ^ 2 / 2 := by
  have hRopen : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  filter_upwards [ae_restrict_mem hRopen.measurableSet] with x hx
  have hd := ENNReal.toReal_lt_of_lt_ofReal hx
  have hn := ENNReal.toReal_nonneg (a := riemannianEDistOf g p x)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith

omit [I.Boundaryless] in
/-- Absolute continuity of the actual intrinsic truncated energy on positive
compact radius intervals follows from H1 energy alone, without stationarity. -/
theorem absolutelyContinuousOnInterval_regularizedIntrinsicDirichletEnergy
    {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (regularizedIntrinsicDirichletEnergy hu p) a b := by
  let R := max a b + 1
  have hAc := absolutelyContinuousOnInterval_rpow_mul_integral_truncatedLinear
    ((integrable_weakIntrinsicEnergyDensity hu).integrableOn
      (s := riemannianBallOf g p R))
    (halfSquaredDistance_measurable p).aestronglyMeasurable
    (ae_halfSquaredDistance_bound p R) (2 - (Module.finrank ℝ E : ℝ)) ha hb
  apply hAc.congr
  intro r hr
  exact (regularizedIntrinsicDirichletEnergy_eq_integral_outerBall hu p
    ((lt_min ha hb).trans_le hr.1) (by dsimp only [R]; linarith [hr.2])).symm

omit [I.Boundaryless] in
/-- Before imposing stationarity, the actual intrinsic energy has its explicit
radius derivative almost everywhere on each positive finite radius window. -/
theorem ae_hasDerivAt_regularizedIntrinsicDirichletEnergy
    {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (R : ℝ) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → r < R →
      let f := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2
      let e := weakIntrinsicEnergyDensity hu
      HasDerivAt (regularizedIntrinsicDirichletEnergy hu p)
        ((2 - (Module.finrank ℝ E : ℝ)) * r ^ (1 - (Module.finrank ℝ E : ℝ)) *
            (∫ x in riemannianBallOf g p r, e x * max (1 - 2 * (f x / r ^ 2)) 0
              ∂riemannianVolumeMeasure I M g) +
          r ^ (2 - (Module.finrank ℝ E : ℝ)) * (4 / r ^ 3) *
            ∫ x in riemannianBallOf g p r, e x * f x ∂riemannianVolumeMeasure I M g) r := by
  classical
  let : SigmaFinite (riemannianVolumeMeasure I M g) := riemannianVolumeMeasure_sigmaFinite g
  let f := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p x).toReal ^ 2
  have hfm : Measurable f := halfSquaredDistance_measurable p
  have hd := ae_hasDerivAt_rpow_mul_integral_truncatedLinear
    ((integrable_weakIntrinsicEnergyDensity hu).integrableOn
      (s := riemannianBallOf g p R)) hfm.aestronglyMeasurable
    (ae_halfSquaredDistance_bound p R) (2 - (Module.finrank ℝ E : ℝ))
  filter_upwards [hd] with r hdr hr hrR
  have hD := hdr hr
  have heq : regularizedIntrinsicDirichletEnergy hu p =ᶠ[𝓝 r]
      (fun s => s ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in riemannianBallOf g p R,
        weakIntrinsicEnergyDensity hu x * max (1 - 2 * (f x / s ^ 2)) 0
          ∂riemannianVolumeMeasure I M g) := by
    filter_upwards [Ioo_mem_nhds hr hrR] with s hs
    exact regularizedIntrinsicDirichletEnergy_eq_integral_outerBall hu p hs.1 hs.2
  have hset : {x | f x < r ^ 2 / 2} ∩ riemannianBallOf g p R =
      riemannianBallOf g p r := by
    ext x
    constructor
    · rintro ⟨hx, hR⟩
      change f x < r ^ 2 / 2 at hx
      apply (halfSquaredDistance_div_lt_half_iff p x hr (ne_top_of_lt hR)).mp
      apply (div_lt_iff₀ (sq_pos_of_pos hr)).mpr
      change f x < _
      linarith
    · intro hx
      have hsmall := (halfSquaredDistance_div_lt_half_iff p x hr (ne_top_of_lt hx)).mpr hx
      refine ⟨?_, riemannianBallOf_mono g p hrR.le hx⟩
      have hh := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hsmall
      change f x < _
      change f x < _ at hh
      linarith
  have hInt : (∫ x in {x | f x < r ^ 2 / 2}, weakIntrinsicEnergyDensity hu x * f x
      ∂(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g p R)) =
      ∫ x in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu x * f x
        ∂riemannianVolumeMeasure I M g := by
    rw [Measure.restrict_restrict (measurableSet_lt hfm measurable_const), hset]
  rw [hInt, show 2 - (Module.finrank ℝ E : ℝ) - 1 =
      1 - (Module.finrank ℝ E : ℝ) by ring] at hD
  dsimp only [f] at hD
  rw [integral_mul_truncated_radial_eq p hr hrR] at hD
  exact hD.congr_of_eventuallyEq heq

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
