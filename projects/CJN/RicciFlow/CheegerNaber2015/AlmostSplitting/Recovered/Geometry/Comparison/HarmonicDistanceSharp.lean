/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBoundLimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalRadiusGradientTolerance
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.HarmonicDistanceHessian

/-! Actual half-radius volume normalization under the local Ricci hypothesis. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_error_half_ball_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R τ : ℝ} (hR : 0 < R) (hτ1 : τ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2)) :
    let μ := riemannianVolumeMeasure I M g
    let D := doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    0 < μ.real (riemannianBallOf g o (R / 2)) ∧
      μ (riemannianBallOf g o R) ≠ ⊤ ∧
      μ.real (riemannianBallOf g o R) ≤ D * μ.real (riemannianBallOf g o (R / 2)) := by
  intro μ D
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o R) (-(4 * m) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := -m * τ / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · exact hRic
  have hvol := riemannianBallOf_volume_doubling g hg o hn (by positivity : 0 ≤ 4 * m)
    (half_pos hR) (by linarith : R / 2 ≤ R) (by linarith : R ≤ 2 * (R / 2)) hRic'
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o (half_pos hR)
  have hbig := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsmall.2) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (doublingConstant_pos _ _ hn (by positivity : 0 ≤ 4 * m)).le] at hh
  exact ⟨ENNReal.toReal_pos hsmall.1 hsmall.2, hbig.2, hh⟩
end DifferentialGeometry

/-! A dimension-only gradient bound for the actual harmonic distance replacement. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis Geometry.Operator Geometry.Connection Geometry.Riemannian
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private theorem harmonic_distance_coarse_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R τ : ℝ} (hR : 0 < R) (hτ1 : τ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2))
    {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R))
    (hbΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0)
    (herr : ∀ x ∈ riemannianBallOf g o R,
      |b x - ((riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal)| ≤ R) :
    ∀ x ∈ riemannianClosedBallOf g o (R / 2),
      normGradSqFun g b x ≤ 1040 * chengYauEnergyConstant (Module.finrank ℝ E) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic1 : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (m * (-(R⁻¹ ^ 2))) := by
    have heq : m * (-(R⁻¹ ^ 2)) = -m / R ^ 2 := by ring
    rw [heq]
    apply ricciBoundedBelowOn_mono_bound (b := -m * τ / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · exact hRic
  have hbval (y : M) (hy : y ∈ riemannianBallOf g o R) : |b y| ≤ 2 * R := by
    have hdy : dist o y < R := ENNReal.toReal_lt_of_lt_ofReal hy
    have hf := (LipschitzWith.dist_right p).dist_le_mul y o
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hf
    have hf' : |(riemannianEDistOf g p y).toReal -
        (riemannianEDistOf g p o).toReal| ≤ R := hf.trans (by rw [dist_comm]; exact hdy.le)
    have hh := abs_add_le
      (b y - ((riemannianEDistOf g p y).toReal - (riemannianEDistOf g p o).toReal))
      ((riemannianEDistOf g p y).toReal - (riemannianEDistOf g p o).toReal)
    rw [sub_add_cancel] at hh
    linarith [herr y hy]
  intro x hx
  have hox : dist o x ≤ R / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hx
  have hsub : riemannianBallOf g x (4 * (R / 8)) ⊆ riemannianBallOf g o R := by
    intro y hy
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o y)).mpr
    have hxy : dist x y < 4 * (R / 8) := ENNReal.toReal_lt_of_lt_ofReal hy
    change dist o y < R
    linarith [dist_triangle o x y]
  have hcenter : x ∈ riemannianClosedBallOf g x (R / 8) := by
    change riemannianEDistOf g x x ≤ ENNReal.ofReal (R / 8)
    rw [riemannianEDistOf_self]
    exact bot_le
  have hgrad := normGradSq_le_chengYau_of_harmonic_bound g hg x
    (by positivity : 0 < R / 8) (inv_nonneg.mpr hR.le) (by positivity : 0 ≤ 2 * R)
    (hb.mono hsub) (c := 0) (fun y hy => by simpa only [sub_zero] using hbval y (hsub hy))
    (fun y hy => hbΔ y (hsub hy)) (ricciBoundedBelowOn_mono hsub hRic1) hcenter
  apply hgrad.trans_eq
  field_simp
  ring
end DifferentialGeometry

/-! Bounded scalar errors turn an L1 estimate into an L2 estimate. -/
noncomputable section
open MeasureTheory Filter
namespace MeasureTheory

private theorem integral_sq_le_bound_mul_abs
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, |f x| ≤ B) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ B * ∫ x, |f x| ∂μ := by
  have hpoint : ∀ᵐ x ∂μ, f x ^ 2 ≤ B * |f x| := by
    filter_upwards [hB] with x hx
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (f x)), sq_abs (f x)]
  have hi : Integrable (fun x => f x ^ 2) μ :=
    (hf.abs.const_mul B).mono_nonneg (hf.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x => sq_nonneg (f x)) hpoint
  refine ⟨hi, ?_⟩
  simpa only [integral_const_mul] using integral_mono_ae hi (hf.abs.const_mul B) hpoint
end MeasureTheory

/-! Squared gradient-length oscillation on the interior half ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_distance_gradient_square_oscillation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R τ t : ℝ}
    (hR : 0 < R) (hτ1 : τ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2))
    {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R))
    (hbΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0)
    (herr : ∀ x ∈ riemannianBallOf g o R,
      |b x - ((riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal)| ≤ R)
    {f : M → ℝ}
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R),
      normGradSqFun g f x = 1)
    (hAi : IntegrableOn (fun x =>
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hA : (∫ x in riemannianBallOf g o R,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
      ∂riemannianVolumeMeasure I M g) ≤
        t ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) :
    let μ := riemannianVolumeMeasure I M g
    let B := 1040 * chengYauEnergyConstant (Module.finrank ℝ E) + 1
    let D := doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    IntegrableOn (fun x => (normGradSqFun g b x - 1) ^ 2)
      (riemannianBallOf g o (R / 2)) μ ∧
      (∫ x in riemannianBallOf g o (R / 2), (normGradSqFun g b x - 1) ^ 2 ∂μ) ≤
        3 * B * D * t * μ.real (riemannianBallOf g o (R / 2)) := by
  intro μ B D
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let U := riemannianBallOf g o R
  let V := riemannianBallOf g o (R / 2)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hVU : V ⊆ U := riemannianBallOf_mono g o (by linarith)
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o (half_pos hR)
  let : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hsmall.2
  have hμ : 0 < μ.real U := ENNReal.toReal_pos hmass.1 hmass.2
  obtain ⟨hoscInt, heInt, hosc, _⟩ :=
    gradient_length_oscillation_le_unit_error g hU hμ hmass.2 hb hf hAi ht hA
  have hgB := harmonic_distance_coarse_gradient_bound g hg hn o p hR hτ1 hRic hb hbΔ herr
  have hB : 0 ≤ B := by
    have hx := hgB o (by
      change riemannianEDistOf g o o ≤ ENNReal.ofReal (R / 2)
      rw [riemannianEDistOf_self]
      exact bot_le)
    have h0 := normGradSqFun_nonneg g b o
    dsimp only [B]
    linarith
  have hbound : ∀ᵐ x ∂μ.restrict V, |normGradSqFun g b x - 1| ≤ B := by
    filter_upwards [ae_restrict_mem (μ := μ) hV.measurableSet] with x hx
    have hx' : x ∈ riemannianClosedBallOf g o (R / 2) :=
      (show riemannianEDistOf g o x < ENNReal.ofReal (R / 2) from hx).le
    have hh := hgB x hx'
    have h0 := normGradSqFun_nonneg g b x
    apply abs_le.mpr
    dsimp only [B]
    constructor <;> linarith
  have hfi : Integrable (fun x => normGradSqFun g b x - 1) (μ.restrict V) :=
    (heInt.mono_set hVU).sub (integrable_const 1)
  obtain ⟨hGi, hG⟩ := integral_sq_le_bound_mul_abs hfi hbound
  have hoscV : (∫ x in V, |normGradSqFun g b x - 1| ∂μ) ≤ 3 * t * μ.real U := by
    have hi := setIntegral_mono_set hoscInt (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hVU)
    have ht2 : t ^ 2 ≤ t := by nlinarith
    exact hi.trans (hosc.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg))
  obtain ⟨_, _, hvol⟩ := harmonic_error_half_ball_volume g hg hn o hR hτ1 hRic
  refine ⟨hGi, hG.trans ?_⟩
  calc
    B * (∫ x in V, |normGradSqFun g b x - 1| ∂μ) ≤ B * (3 * t * μ.real U) :=
      mul_le_mul_of_nonneg_left hoscV hB
    _ ≤ B * (3 * t * (D * μ.real V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (by positivity)) hB
    _ = _ := by ring
end DifferentialGeometry

/-! Explicit dimensional sharp-gradient coefficient at every positive radius. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open Analysis Analysis.Parabolic.Moser


private theorem normGradSq_le_one_add_explicit_error_at_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδsmall : (1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))) * δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) / R ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * R)))
    (hharm : ∀ x ∈ riemannianBallOf g o (2 * R), laplacian (LeviCivita g) g u x = 0)
    (hGi : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o (2 * R)) (riemannianVolumeMeasure I M g))
    (hG : (∫ x in riemannianBallOf g o (2 * R), (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (2 * R))) :
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    let K := 1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))
    ∀ x ∈ riemannianBallOf g o R, normGradSqFun g u x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) (1 / 4) (1 / 2)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S * (K * δ) := by
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  let v : M → ℝ := R⁻¹ • u
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hU := isOpen_lt (continuous_riemannianEDist g o)
    (continuous_const (y := ENNReal.ofReal (2 * R)))
  have hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (riemannianBallOf g' o 2) := by
    rw [hball]
    exact contMDiffOn_const.mul hu
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) := by
    intro x hx w
    change _ * (scaleMetric a ha g).inner x w w ≤ ricciTensor (scaleMetric a ha g) x w w
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    convert hRic x hx' w using 1
    dsimp only [a]
    ring
  have hnorm (x : M) (hx : x ∈ riemannianBallOf g o (2 * R)) :
      normGradSqFun g' v x = normGradSqFun g u x := by
    change normGradSqFun (scaleMetric a ha g) (R⁻¹ • u) x = _
    rw [normGradSqFun_scaleMetric]
    rw [normGradSqFun_def, Geometry.Operator.gradFun_const_smul g R⁻¹
      ((hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change a⁻¹ * (R⁻¹ * (R⁻¹ * normGradSqFun g u x)) = _
    dsimp only [a]
    field_simp
  have hharm' : ∀ x ∈ riemannianBallOf g' o 2, laplacian (LeviCivita g') g' v x = 0 := by
    intro x hx
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    have hlocal : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
      filter_upwards [hU.mem_nhds hx'] with y hy
      exact (hu.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hvlocal : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ v x :=
      (contMDiffOn_const.mul hu).contMDiffAt (hU.mem_nhds hx')
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
    change laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) v x = 0
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g hvlocal).mdifferentiableAt (by simp))]
    change a⁻¹ * laplacian (LeviCivita g) g (R⁻¹ • u) x = 0
    rw [laplacian_smul_at (LeviCivita g) g R⁻¹ hlocal
      ((gradientFun_contMDiffAt g (hu.contMDiffAt
        (hU.mem_nhds hx'))).mdifferentiableAt (by simp)), hharm x hx', mul_zero, mul_zero]
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt a) ^ Module.finrank ℝ E
  have hcfin : c ≠ ⊤ := ENNReal.pow_ne_top (by finiteness)
  have hvol : riemannianVolumeMeasure I M g' = c • riemannianVolumeMeasure I M g :=
    volume_scaleMetric a ha g
  have hae : (fun x => (normGradSqFun g' v x - 1) ^ 2) =ᵐ[
      (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o (2 * R))]
      (fun x => (normGradSqFun g u x - 1) ^ 2) := by
    filter_upwards [ae_restrict_mem (μ := riemannianVolumeMeasure I M g) hU.measurableSet]
      with x hx
    rw [hnorm x hx]
  have hGi' : IntegrableOn (fun x => (normGradSqFun g' v x - 1) ^ 2)
      (riemannianBallOf g' o 2) (riemannianVolumeMeasure I M g') := by
    rw [hball, hvol]
    change Integrable _ ((c • riemannianVolumeMeasure I M g).restrict _)
    rw [Measure.restrict_smul]
    exact (hGi.congr hae.symm).smul_measure hcfin
  have hG' : (∫ x in riemannianBallOf g' o 2, (normGradSqFun g' v x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g') ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g').real (riemannianBallOf g' o 2) := by
    rw [hball, hvol, Measure.restrict_smul, integral_smul_measure,
      measureReal_ennreal_smul_apply, smul_eq_mul, integral_congr_ae hae]
    nlinarith only [mul_le_mul_of_nonneg_left hG (ENNReal.toReal_nonneg : 0 ≤ c.toReal)]
  have hh := normGradSq_le_one_add_original_error_on_unit_ball
    g' (hg.scaleMetric a ha) hn o hδ hδsmall hRic' hv hharm' hGi' hG'
  dsimp only
  intro x hx
  have hx' : x ∈ riemannianBallOf g' o 1 := by rwa [hball, one_mul]
  have hx2 := riemannianBallOf_mono g o (by linarith : R ≤ 2 * R) hx
  simpa only [hnorm x hx2] using hh x hx'
end DifferentialGeometry

/-! Sharp pointwise gradient control from the actual harmonic-distance error. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.Moser Geometry.Operator Geometry.Connection Integral.Measure
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_distance_sharp_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R τ t δ : ℝ}
    (hR : 0 < R) (hτ1 : τ ≤ 1) (hτδ : τ ≤ δ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ : 0 < δ)
    (hδsmall : (1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))) * δ ≤ 1)
    (htδ : 3 * (1040 * chengYauEnergyConstant (Module.finrank ℝ E) + 1) *
      doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) * t ≤
        δ ^ 2)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2))
    {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R))
    (hbΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0)
    (herr : ∀ x ∈ riemannianBallOf g o R,
      |b x - ((riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal)| ≤ R)
    {f : M → ℝ}
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R),
      normGradSqFun g f x = 1)
    (hAi : IntegrableOn (fun x =>
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hA : (∫ x in riemannianBallOf g o R,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
      ∂riemannianVolumeMeasure I M g) ≤
        t ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) :
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    let K := 1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))
    ∀ x ∈ riemannianBallOf g o (R / 4), normGradSqFun g b x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) (1 / 4) (1 / 2)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S * (K * δ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨hGi, hG⟩ := harmonic_distance_gradient_square_oscillation g hg hn o p hR hτ1
    ht ht1 hRic hb hbΔ herr hf hAi hA
  have hr : 0 < R / 4 := by positivity
  have hsub : riemannianBallOf g o (2 * (R / 4)) ⊆ riemannianBallOf g o R :=
    riemannianBallOf_mono g o (by linarith)
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * (R / 4)))
      (m * (-δ) / (R / 4) ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := -m * τ / R ^ 2)
    · have heq : m * (-δ) / (R / 4) ^ 2 = -(16 * m * δ) / R ^ 2 := by ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_le_mul_of_nonneg_left hτδ hm, mul_nonneg hm hδ.le]
    · exact ricciBoundedBelowOn_mono hsub hRic
  have hG' : (∫ x in riemannianBallOf g o (2 * (R / 4)),
      (normGradSqFun g b x - 1) ^ 2 ∂μ) ≤
      δ ^ 2 * μ.real (riemannianBallOf g o (2 * (R / 4))) := by
    rw [show 2 * (R / 4) = R / 2 by ring]
    exact hG.trans (mul_le_mul_of_nonneg_right htδ measureReal_nonneg)
  have hGi' : IntegrableOn (fun x => (normGradSqFun g b x - 1) ^ 2)
      (riemannianBallOf g o (2 * (R / 4))) μ := by
    simpa only [show 2 * (R / 4) = R / 2 by ring] using hGi
  exact normGradSq_le_one_add_explicit_error_at_radius g hg hn o hr hδ hδsmall hRic'
    (hb.mono hsub) (fun x hx => hbΔ x (hsub hx)) hGi' hG'
end DifferentialGeometry

/-! Actual harmonic distance approximation with near-unit interior gradient. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Analysis.Parabolic.Moser Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Actual harmonic replacement of a normalized remote distance has small
uniform error, actual gradient error, interior Hessian energy and near-unit gradient.
All constants are chosen before the manifold, metric, radius and points. -/
theorem exists_harmonic_distance_sharp_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M) (R : ℝ), 0 < R →
        let f := fun y => (riemannianEDistOf g p₁ y).toReal - (riemannianEDistOf g p₁ o).toReal
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          ((((n - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ * R →
        ∃ (F : M → ℝ) (Lf : ℝ≥0) (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
          HasCompactSupport F ∧
          (∀ x z, edist (F x) (F z) ≤ (Lf : ℝ≥0∞) * riemannianEDistOf g x z) ∧
          F =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (2 * R))] f ∧
          (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F ∧
          u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
          b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
          (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
          (∀ x ∈ riemannianBallOf g o R, |b x - f x| ≤ ε * R) ∧
          IntegrableOn (fun x =>
            g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
            (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
          (∫ x in riemannianBallOf g o R,
            g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
            ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤ ε ∧
          IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g b x))
            (riemannianClosedBallOf g o (R / 2)) (riemannianVolumeMeasure I M g) ∧
          R ^ 2 * (∫ x in riemannianClosedBallOf g o (R / 2),
            normSq0S g x 2 (hessTensorAt g b x) ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2)) ≤ ε ∧
          (∀ x ∈ riemannianBallOf g o (R / 4), normGradSqFun g b x ≤ 1 + ε) := by
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let B := 1040 * chengYauEnergyConstant n + 1
  let D := doublingConstant n (4 * m)
  let A := 3 * B * D
  let K := 1 + Real.sqrt (ricciRecenterMassBound n)
  let S := 2 * (localRicciSobolevBound n (1 / 60)) ^ 2
  let C := ricciMoserMeanValueBound n (1 / 4) (1 / 2) m S
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hB : 0 < B := by
    have hc := chengYauEnergyConstant_pos (by omega : 0 < n)
    dsimp only [B]
    positivity
  have hD : 0 < D := doublingConstant_pos n (4 * m) hn2 (by positivity)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC : 0 < C := Real.exp_pos _
  let δ := min (1 / K) (ε / (2 * C * K + 1))
  have hδ : 0 < δ := lt_min (div_pos zero_lt_one hK) (div_pos hε (by positivity))
  have hδsmall : K * δ ≤ 1 := by
    have hh := (le_div_iff₀ hK).mp (min_le_left (1 / K) (ε / (2 * C * K + 1)))
    change δ * K ≤ 1 at hh
    nlinarith only [hh]
  have hδeps : 2 * C * (K * δ) ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 2 * C * K + 1 by positivity)).mp
      (min_le_right (1 / K) (ε / (2 * C * K + 1)))
    change δ * (2 * C * K + 1) ≤ ε at hh
    nlinarith [hδ.le]
  let t := min 1 (δ ^ 2 / (A + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sq_pos_of_pos hδ) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hAt : A * t ≤ δ ^ 2 := by
    have hh := (le_div_iff₀ (show 0 < A + 1 by positivity)).mp
      (min_le_right 1 (δ ^ 2 / (A + 1)))
    change t * (A + 1) ≤ δ ^ 2 at hh
    nlinarith [ht.le]
  let ξ := min ε (t ^ 2)
  have hξ : 0 < ξ := lt_min hε (sq_pos_of_pos ht)
  have hξε : ξ ≤ ε := min_le_left _ _
  have hξt : ξ ≤ t ^ 2 := min_le_right _ _
  have hξ1 : ξ ≤ 1 := hξt.trans ht2
  obtain ⟨τ₀, hτ₀, L₀, hL₀, happ⟩ :=
    exists_harmonic_distance_hessian_approximation_constants.{uE, uH, uM} n hn2 hξ
  let τ := min τ₀ (min δ 1)
  let L := max L₀ 15
  have hτ : 0 < τ := lt_min hτ₀ (lt_min hδ (by norm_num))
  have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left _ _)
  have hτ₀' : τ ≤ τ₀ := min_le_left _ _
  have hτδ : τ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hL₀' : L₀ ≤ L := le_max_left _ _
  have hL15 : 15 ≤ L := le_max_right _ _
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR f e hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o R
  have hn' : 2 ≤ Module.finrank ℝ E := by omega
  have hRic₀ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L₀ * R))
      (m * (-τ₀) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left (neg_le_neg hτ₀') hm
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
  have hfar₁₀ : L₀ * R ≤ (riemannianEDistOf g o p₁).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₁
  have hfar₂₀ : L₀ * R ≤ (riemannianEDistOf g o p₂).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₂
  have hbase₀ : e o ≤ τ₀ * R := hbase.trans (mul_le_mul_of_nonneg_right hτ₀' hR.le)
  obtain ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, herr,
      hAi, hAvg, hHi, hH⟩ :=
    happ E hn H I M g hg o p₁ p₂ R hR hRic₀ hfar₁₀ hfar₂₀ hbase₀
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hμU : 0 < μ.real U := ENNReal.toReal_pos hmass.1 hmass.2
  have henergy : (∫ x in U,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x) ∂μ) ≤
      t ^ 2 * μ.real U :=
    ((div_le_iff₀ hμU).mp hAvg).trans
      (mul_le_mul_of_nonneg_right hξt measureReal_nonneg)
  have hUp : U ⊆ {p₁}ᶜ := by
    intro x hx
    change x ≠ p₁
    intro heq
    subst x
    have hd : (riemannianEDistOf g o p₁).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx
    nlinarith
  have hunit := ae_normalized_distance_gradient_unit g hg p₁
    ((riemannianEDistOf g p₁ o).toReal) hUp
  have hRicU : ricciBoundedBelowOn g U (-m * τ / R ^ 2) := by
    have hh := ricciBoundedBelowOn_mono (riemannianBallOf_mono g o
      (show R ≤ 2 * L * R by nlinarith)) hRic
    simpa only [mul_neg, neg_mul] using hh
  have hRicU' : ricciBoundedBelowOn g U
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2) := by
    simpa only [hn] using hRicU
  have herrR : ∀ x ∈ U, |b x - f x| ≤ R := by
    intro x hx
    exact (herr x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hξ1 hR.le])
  have hδsmall' : (1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))) * δ ≤ 1 := by
    simpa only [hn] using hδsmall
  have htδ : 3 * (1040 * chengYauEnergyConstant (Module.finrank ℝ E) + 1) *
      doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) * t ≤
      δ ^ 2 := by simpa only [hn] using hAt
  have hsharp := harmonic_distance_sharp_gradient_bound g hg hn' o p₁ hR hτ1 hτδ
    ht.le ht1 hδ hδsmall' htδ hRicU' hb hbΔ herrR hunit hAi henergy
  refine ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ,
    ?_, hAi, hAvg.trans hξε, hHi, hH.trans hξε, ?_⟩
  · intro x hx
    exact (herr x hx).trans (mul_le_mul_of_nonneg_right hξε hR.le)
  · intro x hx
    have hh := hsharp x hx
    rw [hn] at hh
    exact hh.trans (add_le_add (le_refl 1) hδeps)
end DifferentialGeometry
