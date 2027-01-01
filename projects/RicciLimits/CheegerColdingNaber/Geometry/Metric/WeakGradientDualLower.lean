/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Actual metric pairings give variational lower energy tests for tangent fields. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Reference energies tending to A and actual cross pairings tending to B
force the sharp dual lower bound 2B-A. The source need not have the same limit
as the reference field, and no source energy upper bound is assumed. -/
theorem eventually_integral_metric_energy_ge_of_dual_pairing
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (e : ∀ i, X i → M i) (u v : ∀ i, ∀ x : M i, TangentSpace I x)
    (hu : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (u i (e i x)) (u i (e i x))) (μ i))
    (hv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (v i (e i x)) (v i (e i x))) (μ i))
    (huv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (u i (e i x)) (v i (e i x))) (μ i))
    {A B : ℝ}
    (hreference : Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (v i (e i x)) (v i (e i x)) ∂μ i)
      atTop (𝓝 A))
    (hpairing : Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (u i (e i x)) (v i (e i x)) ∂μ i)
      atTop (𝓝 B)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (2 * B - A) - ε ≤ (∫ x, (g i).inner (e i x) (u i (e i x))
        (u i (e i x)) ∂μ i) := by
  let a := fun i => ∫ x, (g i).inner (e i x)
    (u i (e i x)) (u i (e i x)) ∂μ i
  let b := fun i => ∫ x, (g i).inner (e i x)
    (v i (e i x)) (v i (e i x)) ∂μ i
  let c := fun i => ∫ x, (g i).inner (e i x)
    (u i (e i x)) (v i (e i x)) ∂μ i
  have hid (i : ℕ) : (∫ x, (g i).inner (e i x)
      (u i (e i x) - v i (e i x))
      (u i (e i x) - v i (e i x)) ∂μ i) =
        a i + b i - 2 * c i := by
    have hpoint (x : X i) : (g i).inner (e i x)
        (u i (e i x) - v i (e i x))
        (u i (e i x) - v i (e i x)) =
        (g i).inner (e i x) (u i (e i x))
          (u i (e i x)) +
        (g i).inner (e i x) (v i (e i x))
          (v i (e i x)) -
        2 * (g i).inner (e i x) (u i (e i x))
          (v i (e i x)) := by
      simp only [map_sub, _root_.sub_apply]
      rw [(g i).symm (e i x) (v i (e i x))]
      ring
    simp_rw [hpoint]
    rw [integral_sub, integral_add, integral_const_mul] <;>
      first | rfl | exact hu i | exact hv i | exact (hu i).add (hv i) |
        exact (huv i).const_mul 2
  have hnonneg (i : ℕ) : 0 ≤ a i + b i - 2 * c i := by
    rw [← hid i]
    exact integral_nonneg fun x => metric_inner_self_nonneg (g i) (e i x) _
  have hlow : Tendsto (fun i => 2 * c i - b i) atTop (𝓝 (2 * B - A)) :=
    (hpairing.const_mul 2).sub hreference
  intro ε hε
  filter_upwards [hlow.eventually
    (lt_mem_nhds (show (2 * B - A) - ε < 2 * B - A by linarith))] with i hi
  have hh := hnonneg i
  change (2 * B - A) - ε ≤ a i
  linarith
end DifferentialGeometry
