/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanCover
import RicciFlow.Analysis.Elliptic.JointChartStep

/-! # Joint positivity from local spatial smoothing -/

open Set Filter Function AddCircle Real
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- Derive the global spatial density used in the joint step from
local smoothing with a controlled bump and mean tests on the regular set. -/
theorem HasPositiveJointCurrent.of_local_smoothing
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {A : Type*} {D : A → LeviMean Y}
    {core K O : ℕ → Set Y} {d : ℕ} {τ : Measure X} {frame : RegularMassChart X Y d}
    (data : frame.HasMeanData D τ P m)
    (cover : ∀ y ∈ range frame.inclusion, ∃ i, y ∈ core i)
    (reg : ∀ i, K i ⊆ range frame.inclusion)
    (tail : ∀ y ∈ range frame.inclusion, ∃ i, ∀ᶠ z in 𝓝 y, ∀ j ≥ i, z ∉ K j)
    (loc : ∀ i, HasLocalSmoothing D
      (SmoothInCharts frame.inclusion (fun x => frame.inclusion ∘ frame.chart x))
      (range frame.inclusion) (core i) (K i) (O i))
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hb : 0 ≤ B) (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B)
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    (meas : ∀ r, Measurable (fun x => v x r)) (hm : IsLocalFixedMass P m)
    (weak : IsWeaklyContinuousMass P m)
    (inputs : ∀ r, HasDenseStepAt P m σ h (fun x => v x r))
    (ν : Measure (AddCircle (2 * R) × AddCircle (2 * R))) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (product :
      let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
      ∀ (C K : ℝ), 0 < C →
      (∃ t : ℝ, 0 < t ∧ t < R ∧ ∀ x r, t ≤ |r| → |r| ≤ R → Real.stripCap v C K x r = -K) →
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i)
        (fun x r => Real.stripCap v C K (ι i x) r + 2 * C * r ^ 2)) →
      ∀ V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Measurable (uncurry V) →
      (∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = Real.stripCap v C K x r) →
      (∀ z, HasDenseStepAt P m σ h (fun x => V x z)) ∧
      ∀ᶠ M in atTop, ∃ Q n, IsLocalFixedMass Q n ∧ IsWeaklyContinuousMass Q n ∧
        frame.HasProductVolumes τ ν M Q n ∧
        ∀ i, HasRegularProductInputs H (U i) R J (b i) (ι i)
          (squareQuotient (2 * R)) Q n (σ.prod ν) h M C V) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  exact HasPositiveJointCurrent.of_chart_volumes (data.dense_of_local cover reg tail loc)
    H hr hh ho charts pos bg old hb bound hl lip meas hm weak inputs ν product

end MeasureTheory
