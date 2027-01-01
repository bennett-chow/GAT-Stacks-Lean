/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Sharp actual energy and Dirichlet pairings give strong gradient recovery. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The exact Hilbert energy identity on each source manifold turns a sharp
energy upper bound and converging Dirichlet pairings into vanishing gradient
difference and exact recovery energy. The source spaces and measures may vary. -/
theorem tendsto_integral_gradient_difference_of_sharp_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (e : ∀ i, X i → M i) (u v : ∀ i, M i → ℝ)
    (hu : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x))) (μ i))
    (hv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (v i) (e i x)) (gradFun (g i) (v i) (e i x))) (μ i))
    (huv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (v i) (e i x))) (μ i))
    {A : ℝ}
    (henergy : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x, (g i).inner (e i x) (gradFun (g i) (u i) (e i x))
        (gradFun (g i) (u i) (e i x)) ∂μ i) ≤ A + ε)
    (hreference : Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (gradFun (g i) (v i) (e i x)) (gradFun (g i) (v i) (e i x)) ∂μ i)
      atTop (𝓝 A))
    (hpairing : Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (v i) (e i x)) ∂μ i)
      atTop (𝓝 A)) :
    Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x)) ∂μ i)
      atTop (𝓝 A) ∧
    Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x)) ∂μ i)
      atTop (𝓝 0) := by
  let a := fun i => ∫ x, (g i).inner (e i x)
    (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x)) ∂μ i
  let b := fun i => ∫ x, (g i).inner (e i x)
    (gradFun (g i) (v i) (e i x)) (gradFun (g i) (v i) (e i x)) ∂μ i
  let c := fun i => ∫ x, (g i).inner (e i x)
    (gradFun (g i) (u i) (e i x)) (gradFun (g i) (v i) (e i x)) ∂μ i
  have hid (i : ℕ) : (∫ x, (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x)) ∂μ i) =
        a i + b i - 2 * c i := by
    have hpoint (x : X i) : (g i).inner (e i x)
        (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
        (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x)) =
        (g i).inner (e i x) (gradFun (g i) (u i) (e i x))
          (gradFun (g i) (u i) (e i x)) +
        (g i).inner (e i x) (gradFun (g i) (v i) (e i x))
          (gradFun (g i) (v i) (e i x)) -
        2 * (g i).inner (e i x) (gradFun (g i) (u i) (e i x))
          (gradFun (g i) (v i) (e i x)) := by
      simp only [map_sub, _root_.sub_apply]
      rw [(g i).symm (e i x) (gradFun (g i) (v i) (e i x))]
      ring
    simp_rw [hpoint]
    rw [integral_sub, integral_add, integral_const_mul] <;>
      first | rfl | exact hu i | exact hv i | exact (hu i).add (hv i) |
        exact (huv i).const_mul 2
  have hnonneg (i : ℕ) : 0 ≤ a i + b i - 2 * c i := by
    rw [← hid i]
    exact integral_nonneg fun x => metric_inner_self_nonneg (g i) (e i x) _
  have hlow : Tendsto (fun i => 2 * c i - b i) atTop (𝓝 A) := by
    simpa only [c, b, show (2 : ℝ) * A - A = A by ring] using
      (hpairing.const_mul 2).sub hreference
  have ha : Tendsto a atTop (𝓝 A) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      filter_upwards [hlow.eventually (lt_mem_nhds hl)] with i hi
      have hh := hnonneg i
      linarith
    · intro r hr
      filter_upwards [henergy ((r - A) / 2) (by linarith)] with i hi
      change a i ≤ A + (r - A) / 2 at hi
      linarith
  refine ⟨ha, ?_⟩
  have hzero : Tendsto (fun i => a i + b i - 2 * c i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [a, b, c, show A + A - (2 : ℝ) * A = 0 by ring] using
      (ha.add hreference).sub (hpairing.const_mul 2)
  exact hzero.congr fun i => (hid i).symm
end DifferentialGeometry
