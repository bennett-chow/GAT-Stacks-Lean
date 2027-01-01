/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChartProductLaw
import RicciFlow.Analysis.Elliptic.JointRegularStep

/-! # Joint positivity with the product identity derived from volume -/

open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- A fixed step from geometric volume descriptions. Spatial density
uses the coordinate volume τ. The right sides of the exponential
equations use σ instead. No factorization of the measure operator and
no directional Ricci equation are assumed. -/
theorem HasPositiveJointCurrent.of_chart_volumes
    {Y : Type*} [TopologicalSpace Y] {d : ℕ} {τ : Measure X} {frame : RegularMassChart X Y d}
    (dense : frame.HasDenseSpatialVolumes τ P m)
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
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  refine HasPositiveJointCurrent.of_regular_products H hr hh ho charts pos bg old hb bound
    hl lip meas hm weak inputs ν ?_
  intro _ C K hc collar current V hv same
  obtain ⟨slices, nearby⟩ := product C K hc collar current V hv same
  refine ⟨slices, ?_⟩
  filter_upwards [nearby, eventually_gt_atTop 0] with M hM posM
  obtain ⟨Q, n, mass, closed, volume, data⟩ := hM
  exact ⟨Q, n, mass, closed,
    IsProductMassOn.of_chart_volumes dense volume hm mass weak closed posM, data⟩

end MeasureTheory
