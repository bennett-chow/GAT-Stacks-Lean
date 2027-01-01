/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceWindow
import OriginalCompletedEdgeSources

/-! # Trace windows and finite comparison on physical rows -/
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
variable {U : Type*} [MeasurableSpace U]

/-- Test values, variances and action use the very same physical classes
at each lag. Concentration is only required at fixed regular pairs. -/
def nativeFiniteComparisonContract {X Q : Type*} [MetricSpace X] [MetricSpace Q]
    (G : Set X) (p : X → Q) (μ : ℝ → Measure U) (k : ∀ r, X → Lp ℝ 2 (μ r)) : Prop :=
  Dense G → Function.Surjective p → LipschitzWith 1 p →
  (∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y) →
  ∀ (T n B M R : ℝ) (τ : ℝ → U → ℝ) (f : X → U → ℝ),
    let ν := fun z r => nativeRowMeasure (μ r) (k r z)
    let A := fun z q => ∫ x, τ (T - q) x ∂ν z (T - q)
    let u := fun x q z => ∫ y, f x y ∂ν z (T - q)
    0 ≤ n → 0 ≤ M → 0 < R → R ≤ 1 →
    (∀ q ∈ Ioo 0 R, nativeProjectedEdge (μ (T - q)) p q (k (T - q))) →
    (∀ z ∈ G, ∀ q ∈ Ioo 0 R, ∃ E, nativeJointTraceBound (T - q) T n B (ν z) E τ) →
    (∀ z ∈ G, ∀ q ∈ Ioo 0 R, 0 ≤ A z q) →
    (∀ x ∈ G, ∀ q ∈ Ioo 0 R, AEStronglyMeasurable (f x) (μ (T - q)) ∧
      ∀ᵐ y ∂μ (T - q), |f x y| ≤ M) →
    (∀ x ∈ G, ∀ z ∈ G, Tendsto (fun q => u x q z) (𝓝[>] 0) (𝓝 (dist x z))) →
    (∀ x ∈ G, ∀ z ∈ G, ∀ q ∈ Ioo 0 R,
      ((∫ y, (f x y) ^ 2 ∂ν z (T - q)) - u x q z ^ 2) / (2 * q) ≤ A z q) →
    regularHeatTraceBounds G p n B M R A u ∧ ∀ x y, dist x y ≤ Real.sqrt n * dist (p x) (p y)

/-- The only limiting distance on each edge is the projected distance.
Concentration identifies the two fixed endpoint values. -/
theorem native_finite_comparison {X Q : Type*} [MetricSpace X] [MetricSpace Q]
    (G : Set X) (p : X → Q) (μ : ℝ → Measure U) (k : ∀ r, X → Lp ℝ 2 (μ r)) :
    nativeFiniteComparisonContract G p μ k := by
  intro hG hp hl hgeo T n B M R τ f ν A u hn hM hR hR' hedge hj ha hf ht hv
  have htrace : regularHeatTraceBounds G p n B M R A u := by
    refine ⟨ht, ?_, ?_⟩
    · intro z hz ε he
      exact native_trace_window T n B ε (ν z) τ he.1 (he.2.le.trans hR') (hj z hz ε he)
        (fun q hq => ha z hz q ⟨hq.1, hq.2.trans he.2⟩)
    intro x hx z hz w _ q hq
    obtain ⟨hm, hb⟩ := hf x hx q hq
    have hpos := hq.1
    refine ⟨ha z hz q hq, (hedge q hq M (f x) hM hm hb z w).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine add_le_add (hv x hx z hz q hq) (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) dist_nonneg
  exact ⟨htrace, incoming_finite_comparison hG hp hl hgeo hn hR htrace⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_finite_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
