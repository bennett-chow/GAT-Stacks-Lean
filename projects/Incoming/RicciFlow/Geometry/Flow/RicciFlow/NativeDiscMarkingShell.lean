/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFubini

/-! # A logarithmic mass test by transfer to a regular annulus -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- A regular-point density floor and a smooth cutoff at the outer
scale. Only points where the trace of the cutoff is nonzero require
bounds on the shifted potential and the cofactor operator. -/
def nativeDiscShellTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (S : Set X) (d : ℕ) : Prop :=
  ∃ c D C : ℝ, 0 < c ∧ 0 < D ∧ 0 ≤ C ∧
    (∀ y ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ d ≤ σ.real (Metric.ball y r)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure S, ∀ᶠ y in 𝓝[S] a,
      ∃ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f ∧
        (∀ x, f (j x) ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 y, f (j x) = 1) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∃ (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) (ℓ : Y → ℝ) (b : ℝ),
            nativeDiscSymmetricTrace h σ j T R ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧
            ∀ᵐ x ∂σ, 0 ≤ 1 + T ℓ x ∧
              (x ∈ Metric.ball y r → D ≤ r ^ d * (1 + T ℓ x)) ∧
              (x ∉ Metric.ball a t → f (j x) = 0 ∧ T f x = 0) ∧
              (T f x ≠ 0 → |ℓ (j x) - b| ≤ C ∧ |T f x| ≤ C / t ^ d)

/-- Localize the concentrated density to a ball using symmetry,
with no boundary values required on the ball itself. -/
def nativeDiscMarkingShellContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (σ : Measure X) [IsFiniteMeasure σ] (j : X → Y) (S : Set X) (d : ℕ),
    Continuous j → nativeDiscShellTest h σ j S d →
    ∃ c D L : ℝ, 0 < c ∧ 0 < D ∧ 0 < L ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure S, ∀ᶠ y in 𝓝[S] a,
        nativeLogarithmicTest (σ.restrict (Metric.ball a t)) d c D (L / t ^ d) (fun _ => 1) y

open private polar_mean from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPolar

private lemma shell_error {C t a u v : ℝ} (hc : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : a ≤ 1) (h : v ≠ 0 → |u| ≤ C ∧ |v| ≤ C / t) :
    -((1 + C ^ 2) / t) ≤ -a - u * v := by
  have h₁ : a ≤ 1 / t := ha.trans ((one_le_div ht).mpr ht')
  have h₂ : u * v ≤ C ^ 2 / t := by
    by_cases hv : v = 0
    · rw [hv, mul_zero]
      positivity
    obtain ⟨hu, hb⟩ := h hv
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq, mul_div_assoc]
    exact mul_le_mul hu hb (abs_nonneg _) hc
  rw [add_div]
  linarith only [h₁, h₂]

section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type*} [TopologicalSpace Y]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma shell_transfer {h : SmoothRiemannianMetric 𝓘(ℝ, F) Y}
    {σ : Measure X} [IsFiniteMeasure σ] {j : X → Y} (hj : Continuous j)
    {T : (Y → ℝ) → X → ℝ} {R : X → ℝ} (hs : nativeDiscSymmetricTrace h σ j T R)
    {ℓ f : Y → ℝ} (hl : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f)
    (hbound : ∀ x, f (j x) ∈ Icc (0 : ℝ) 1)
    (b : ℝ) (s : Set X) (hout : ∀ᵐ x ∂σ, x ∉ s → f (j x) = 0 ∧ T f x = 0) :
    let K := fun x => f (j x) * (1 + T ℓ x)
    let E := fun x => -f (j x) - (ℓ (j x) - b) * T f x
    Integrable K (σ.restrict s) ∧ Integrable E (σ.restrict s) ∧
      (∫ x in s, K x + E x ∂σ) = 0 := by
  intro K E
  obtain ⟨hi, hi', he⟩ := hs.2.2 f ℓ hf hl
  obtain ⟨ht, hzero⟩ := polar_mean hs hf
  have hj' : Integrable (fun x => f (j x)) σ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.continuous.comp hj).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound x).1]
    exact (hbound x).2
  have hK : K = fun x => f (j x) + f (j x) * T ℓ x := by
    funext x
    simp [K, mul_add]
  have hE : E = fun x => -f (j x) - (ℓ (j x) * T f x - b * T f x) := by
    funext x
    simp only [E, sub_mul]
  have hk : Integrable K σ := hK.symm ▸ hj'.add hi
  have hb := ht.const_mul b
  have hn : Integrable (fun x => -f (j x)) σ := hj'.neg
  have hd : Integrable (fun x => ℓ (j x) * T f x - b * T f x) σ := hi'.sub hb
  have hδ : Integrable E σ := hE.symm ▸ hn.sub hd
  refine ⟨hk.restrict, hδ.restrict, ?_⟩
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero, integral_add hk hδ, hK, hE,
    integral_add hj' hi, integral_sub hn hd, integral_neg, integral_sub hi' hb,
    integral_const_mul, he, hzero]
  · ring
  filter_upwards [hout] with x hx
  intro hn
  simp [K, E, (hx hn).1, (hx hn).2]

end

/-- Subtract the scale constant in the Green transfer and bound the
error only on the active annulus. The inner threshold is local to y. -/
theorem native_disc_marking_shell : nativeDiscMarkingShellContract := by
  intro F _ _ Y _ _ _ h X _ _ _ σ _ j S d hj hs
  obtain ⟨c, D, C, hc, hD, hC, hmass, htest⟩ := hs
  refine ⟨c, D, 1 + C ^ 2, hc, hD, by positivity, ?_⟩
  filter_upwards [htest, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht₀ ht₁
  have ht' : 0 < t := ht₀
  have ht'' : t ≤ 1 := le_of_lt ht₁
  intro a ha
  let s := Metric.ball a t
  have hm : s ∈ 𝓝 a := Metric.ball_mem_nhds a ht'
  filter_upwards [ht a ha, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with y hy hS hsy
  obtain ⟨f, hf, hb, hone, hinner⟩ := hy
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hone.and (Metric.isOpen_ball.eventually_mem hsy))
  refine ⟨continuousAt_const, ?_⟩
  filter_upwards [hmass y hS, hinner, Ioo_mem_nhdsGT hε] with r hr hw hr'
  have hball (x) (hx : x ∈ Metric.ball y r) : f (j x) = 1 ∧ x ∈ s :=
    hsub _ (Metric.ball_subset_ball hr'.2.le hx)
  obtain ⟨T, R, ℓ, b, hs, hl, he⟩ := hw
  obtain ⟨hk, hi, hzero⟩ := shell_transfer hj hs hl hf hb b s (he.mono fun _ hx => hx.2.2.1)
  refine ⟨?_, fun x => f (j x) * (1 + T ℓ x), fun x => -f (j x) - (ℓ (j x) - b) * T f x,
    fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · have hle : Metric.ball y r ⊆ s := fun x hx => (hball x hx).2
    rwa [measureReal_restrict_apply measurableSet_ball, inter_eq_left.mpr hle]
  · filter_upwards [ae_restrict_of_ae he] with x hx
    refine ⟨mul_nonneg (hb x).1 hx.1, shell_error hC (pow_pos ht' d)
      (pow_le_one₀ ht'.le ht'') (hb x).2 hx.2.2.2, le_rfl, le_rfl, ?_⟩
    intro hx'
    rw [(hball x hx').1, one_mul]
    exact hx.2.1 hx'
  · simpa only [one_mul] using hk
  · simpa only [one_mul] using hi
  · simpa only [one_mul, zero_mul, integral_zero] using hzero

end DifferentialGeometry.PDE.RicciFlow
end
