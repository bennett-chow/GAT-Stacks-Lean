/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MomentModel
import RicciFlow.Analysis.Elliptic.JointChartStep

/-! # Joint positivity with spatial and product moment models -/

open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X] [T2Space X] [SigmaCompactSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- The chart models supply the approximation and weak convergence
steps on both spaces. The elliptic existence and regularity data,
including the pole and metric bounds, are still required. -/
theorem HasPositiveJointCurrent.of_moment_charts
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} {frame : RegularMassChart X Y d}
    (model : frame.HasMomentModel F D τ P m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hb : 0 ≤ B) (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B)
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    (meas : ∀ r, Measurable (fun x => v x r))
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
      ∀ᶠ M in atTop, ∃ Q n,
        (∃ (A' : Type*) (T : A' → Real.LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
          (τ' : Measure (X × AddCircle (2 * R) × AddCircle (2 * R)))
          (pc : RegularMassChart (X × AddCircle (2 * R) × AddCircle (2 * R))
            (Y × AddCircle (2 * R) × AddCircle (2 * R)) (d + 1)),
          pc.HasMomentModel (F × ℂ) T τ' Q n) ∧
        frame.HasProductVolumes τ ν M Q n ∧
        ∀ i, HasRegularProductInputs H (U i) R J (b i) (ι i)
          (squareQuotient (2 * R)) Q n (σ.prod ν) h M C V) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  refine HasPositiveJointCurrent.of_chart_volumes model.spatial H hr hh ho charts pos bg old
    hb bound hl lip meas model.fixed model.weak inputs ν ?_
  intro _ C K hc collar current V hv same
  obtain ⟨slices, nearby⟩ := product C K hc collar current V hv same
  refine ⟨slices, ?_⟩
  filter_upwards [nearby] with M hM
  obtain ⟨Q, n, ⟨_, _, _, _, pm⟩, volume, data⟩ := hM
  exact ⟨Q, n, pm.fixed, pm.weak, volume, data⟩

end MeasureTheory
