/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted gradient energy under finite summation

The actual metric energy of a finite sum is bounded by the number of summands
times the sum of their energies. The integral theorem proves integrability
before integrating this bound. A second theorem carries vanishing component
energies to the energy of the finite sum.

These statements use actual gradients and metric volume, nonnegative measurable
weights, and explicit a.e. differentiability. The weight need not itself be
integrable; the component weighted energies must be. Empty finite sums are
included without division by their cardinality. For smoothing, apply the result
to the actual chart approximation errors after their support and gradient
identities have been established.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem metric_energy_finset_sum_le
    (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*} (s : Finset ι)
    (v : ι → TangentSpace I x) :
    g.inner x (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤
      (s.card : ℝ) * ∑ i ∈ s, g.inner x (v i) (v i) := by
  have hp (i j : ι) : g.inner x (v i) (v j) ≤
      (g.inner x (v i) (v i) + g.inner x (v j) (v j)) / 2 := by
    have h := metric_inner_self_nonneg g x (v i - v j)
    simp only [map_sub, sub_apply] at h
    rw [g.symm x (v j) (v i)] at h
    linarith only [h]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, g.inner x (v i) (v j) := by
      simp only [map_sum, sum_apply]
      exact Finset.sum_comm
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (g.inner x (v i) (v i) + g.inner x (v j) (v j)) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- A finite sum of a.e. differentiable functions has integrable weighted gradient
energy, bounded by the cardinality times the sum of the component energies.
The actual weight is a.e. nonnegative and measurable, with integrable component energies. -/
theorem integral_gradient_energy_finset_sum_le
    (g : SmoothRiemannianMetric I M) {ι : Type*} (s : Finset ι)
    {f : ι → M → ℝ} {w : M → ℝ}
    (hw : AEStronglyMeasurable w (riemannianVolumeMeasure (I := I) (M := M) g))
    (hw0 : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, 0 ≤ w x)
    (hf : ∀ i ∈ s, ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) x)
    (hi : ∀ i ∈ s, Integrable (fun x => w x * g.inner x
      (gradientFun g (f i) x) (gradientFun g (f i) x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Integrable (fun x => w x * g.inner x (gradientFun g (∑ i ∈ s, f i) x)
      (gradientFun g (∑ i ∈ s, f i) x)) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, w x * g.inner x (gradientFun g (∑ i ∈ s, f i) x)
        (gradientFun g (∑ i ∈ s, f i) x) ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ x, w x * g.inner x
        (gradientFun g (f i) x) (gradientFun g (f i) x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let F (x : M) := w x * g.inner x (gradientFun g (∑ i ∈ s, f i) x)
    (gradientFun g (∑ i ∈ s, f i) x)
  let G (x : M) := (s.card : ℝ) * ∑ i ∈ s, w x * g.inner x
    (gradientFun g (f i) x) (gradientFun g (f i) x)
  have hG : Integrable G μ := (integrable_finsetSum s hi).const_mul _
  have hF0 : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hw0] with x hx
    exact mul_nonneg hx (metric_inner_self_nonneg g x _)
  have hFG : ∀ᵐ x ∂μ, F x ≤ G x := by
    filter_upwards [hw0, (eventually_all_finset s).2 hf] with x hx hfx
    dsimp only [F, G]
    rw [gradientFun_sum g s hfx]
    have h := mul_le_mul_of_nonneg_left
      (metric_energy_finset_sum_le g x s (fun i => gradientFun g (f i) x)) hx
    simpa only [Finset.mul_sum, mul_left_comm] using h
  have hFm : AEStronglyMeasurable F μ := hw.mul
    (measurable_inner_gradientFun g (∑ i ∈ s, f i) (∑ i ∈ s, f i)).aestronglyMeasurable
  have hFi : Integrable F μ := hG.mono' hFm (by
    filter_upwards [hF0, hFG] with x hx hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hy)
  refine ⟨hFi, ?_⟩
  have h := integral_mono_ae hFi hG hFG
  apply h.trans_eq
  dsimp only [G]
  rw [integral_const_mul]
  exact congrArg (fun z : ℝ => (s.card : ℝ) * z) (integral_finsetSum s hi)


/-- For a fixed finite family, vanishing component weighted gradient energies imply
vanishing energy of the actual sum, with integrability of every sum. Empty sums are included. -/
theorem integral_gradient_energy_finset_sum_tendsto_zero
    (g : SmoothRiemannianMetric I M) {ι : Type*} (s : Finset ι)
    {f : ℕ → ι → M → ℝ} {w : M → ℝ}
    (hw : AEStronglyMeasurable w (riemannianVolumeMeasure (I := I) (M := M) g))
    (hw0 : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, 0 ≤ w x)
    (hf : ∀ n, ∀ i ∈ s, ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (f n i) x)
    (hi : ∀ n, ∀ i ∈ s, Integrable (fun x => w x * g.inner x
      (gradientFun g (f n i) x) (gradientFun g (f n i) x))
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hl : ∀ i ∈ s, Tendsto (fun n => ∫ x, w x * g.inner x
      (gradientFun g (f n i) x) (gradientFun g (f n i) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => w x * g.inner x (gradientFun g (∑ i ∈ s, f n i) x)
      (gradientFun g (∑ i ∈ s, f n i) x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
      Tendsto (fun n => ∫ x, w x * g.inner x (gradientFun g (∑ i ∈ s, f n i) x)
        (gradientFun g (∑ i ∈ s, f n i) x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0) := by
  have h (n : ℕ) := integral_gradient_energy_finset_sum_le g s hw hw0 (hf n) (hi n)
  refine ⟨fun n => (h n).1, ?_⟩
  have hsum : Tendsto (fun n => (s.card : ℝ) * ∑ i ∈ s, ∫ x, w x * g.inner x
      (gradientFun g (f n i) x) (gradientFun g (f n i) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum s hl).const_mul (s.card : ℝ)
  apply squeeze_zero (fun n => ?_) (fun n => (h n).2) hsum
  apply integral_nonneg_of_ae
  filter_upwards [hw0] with x hx
  exact mul_nonneg hx (metric_inner_self_nonneg g x _)

end RicciFlow.Analysis.Sobolev
