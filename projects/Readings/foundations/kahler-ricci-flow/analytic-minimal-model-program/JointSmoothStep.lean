/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatApproximation
import RicciFlow.Analysis.Elliptic.WeakNode
import RicciFlow.Analysis.Elliptic.JointMeasureStep

/-! # A joint step starting with approximating equations

The spatial and product equations for the actual inputs are obtained by
weak closure. Product approximations at one fixed scale need only share
their stability constants within each chart.
-/

open Set Filter Function AddCircle

namespace MeasureTheory

/-- An equation can be solved after arbitrarily small changes of the old
input. Nothing about solvability at that input is part of this definition. -/
def HasDenseStepAt {X : Type*} [MeasurableSpace X] (P : Set (X → ℝ))
    (m : (X → ℝ) → Measure X) (μ : Measure X) (h : ℝ) (v : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : X → ℝ, Measurable a ∧
    (∀ᵐ x ∂μ, |a x - v x| ≤ ε) ∧ SolvesExponentialStep P m μ h a b

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- Construct the new spatial family, preserving joint positivity and the
old Lipschitz constant. Neither the spatial equations at the original
inputs nor the product equations at the capped inputs need solutions
as hypotheses. The mass laws, nearby equations, lower bounds, and local
geometric data of the smooth product nodes remain assumptions. -/
theorem HasPositiveJointCurrent.of_smooth_inputs
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hb : 0 ≤ B) (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B)
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    (meas : ∀ r, Measurable (fun x => v x r)) (hm : IsLocalFixedMass P m)
    (weak : IsWeaklyContinuousMass P m)
    (inputs : ∀ r, HasDenseStepAt P m σ h (fun x => v x r))
    (ν : Measure (AddCircle (2 * R) × AddCircle (2 * R))) [SFinite ν] [ν.IsOpenPosMeasure]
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
        IsProductMassOn P (flatPositive (2 * R) M) Q m (normalizedFlatVolume ν M) n ∧
        ∀ i, HasFlatSmoothInputs H (U i) R J (b i) (ι i)
          (squareQuotient (2 * R)) Q n (σ.prod ν) h M C V) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  choose f hf using fun r => weak.solve_of_approximation hm hh (inputs r)
  let u : X → ℝ → ℝ := fun x r => f r x
  refine ⟨u, hf, HasPositiveJointCurrent.of_measure_step hr hh ho charts pos bg old hb bound
    hl lip meas hm hf ν ?_⟩
  intro _ C K hc collar current V hv same
  obtain ⟨slices, smooth⟩ := product C K hc collar current V hv same
  refine ⟨fun z => weak.solve_of_approximation hm hh (slices z), ?_⟩
  have quotient : Continuous (squareQuotient (2 * R)) :=
    ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' _).comp continuous_snd)
  let ready (M : ℝ) (W : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ) : Prop :=
    ∃ Q n, IsLocalFixedMass Q n ∧
      IsProductMassOn P (flatPositive (2 * R) M) Q m (normalizedFlatVolume ν M) n ∧
      SolvesExponentialStep Q n (σ.prod ν) h (uncurry V) (uncurry W) ∧
      ∀ i, HasFlatProductApproximations (U i) R J (b i) (ι i)
        (squareQuotient (2 * R)) h M C W
  refine Eventually.choice (r := ready) ?_
  filter_upwards [smooth] with M dataM
  obtain ⟨Q, n, localMass, closed, split, data⟩ := dataM
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have dense : HasDenseStepAt Q n (σ.prod ν) h (uncurry V) := by
    obtain ⟨_, _, approx⟩ := data i₀
    intro ε he
    obtain ⟨a, b', _, ha, err, sol, -⟩ := approx ε he
    exact ⟨a, b', ha, err, sol⟩
  obtain ⟨w, sol⟩ := closed.solve_of_approximation localMass hh dense
  have sol' : SolvesExponentialStep Q n (σ.prod ν) h (uncurry V) (uncurry (curry w)) := by
    simpa using sol
  exact ⟨curry w, Q, n, localMass, split, sol', fun i =>
    (data i).approximate (ho i) (charts i) quotient hh localMass hv sol'⟩

end MeasureTheory
