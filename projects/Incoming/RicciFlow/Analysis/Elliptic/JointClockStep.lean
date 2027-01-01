/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ClockBounds
import RicciFlow.Analysis.Elliptic.ClockSlices
import RicciFlow.Analysis.Elliptic.ShortProduct
import RicciFlow.Analysis.Elliptic.ChartProductLaw

/-! # Joint positivity from regular strict solvers on intermediate classes -/

open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X] [T2Space X] [SigmaCompactSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- The spatial solver and each product solver need only handle regular
strict inputs at intermediate times. Only the new class carries a mass
operator. The product input must pass the mean tests in the subtracted
background. Bounds at regular product nodes may depend on that node. -/
theorem HasPositiveJointCurrent.of_strict_solvers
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
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    {A₀ : Type*} {D₀ : A₀ → Real.LeviMean Y} (semi : ∀ i, 0 ≤ (D₀ i).background)
    (spatial : Real.HasMomentCover F D₀ frame.inclusion
      (fun x => frame.inclusion ∘ frame.chart x) (range frame.inclusion))
    (inputs : ∀ r, frame.HasWeakInput D₀ (fun x => v x r))
    (solver : frame.SolvesStrictInputs D₀ P m σ h (fun _ _ _ => True))
    (ν : Measure (AddCircle (2 * R) × AddCircle (2 * R))) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (product :
      let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
      ∀ (C K : ℝ), 0 < C →
      (∃ t : ℝ, 0 < t ∧ t < R ∧ ∀ x r, t ≤ |r| → |r| ≤ R → Real.stripCap v C K x r = -K) →
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i)
        (fun x r => Real.stripCap v C K (ι i x) r + 2 * C * r ^ 2)) →
      ∀ V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Measurable (uncurry V) →
      (∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = Real.stripCap v C K x r) →
      ∀ᶠ M in atTop, ∃ Q n, frame.HasProductVolumes τ ν M Q n ∧
        ∃ (A' A'' : Type*) (T : A' → Real.LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
          (S : A'' → Real.LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
          (τ' : Measure (X × AddCircle (2 * R) × AddCircle (2 * R)))
          (pc : RegularMassChart (X × AddCircle (2 * R) × AddCircle (2 * R))
            (Y × AddCircle (2 * R) × AddCircle (2 * R)) (d + 1)),
          pc.HasMomentModel (F × ℂ) T τ' Q n ∧
          Real.HasMomentCover (F × ℂ) S pc.inclusion
            (fun x => pc.inclusion ∘ pc.chart x) (range pc.inclusion) ∧
          pc.HasWeakInput S (uncurry V) ∧
          pc.SolvesStrictInputs S Q n (σ.prod ν) h (fun k a u => ∀ i,
            HasExactProductChart H (U i) R J (b i) (ι i) (squareQuotient (2 * R))
              n (σ.prod ν) M C k a u)) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  obtain ⟨B, hb, bound⟩ := (inputs 0).strip_bound hl hr lip
  have meas (r : ℝ) := ((inputs r).continuous model.inducing.continuous).measurable
  have solve {f : X → ℝ} (a : frame.HasWeakInput D₀ f) : ∃ u, SolvesExponentialStep P m σ h f u :=
    model.weak.solve_of_approximation model.fixed hh
      ((solver.short model.inducing.continuous model.centers spatial a).dense model.fixed
        (boundedClass_of_meanClass model.admissible) hh)
  choose f hf using fun r => solve (inputs r)
  let u : X → ℝ → ℝ := fun x r => f r x
  refine ⟨u, hf, HasPositiveJointCurrent.of_measure_step hr hh ho charts pos bg old hb bound
    hl lip meas model.fixed hf ν ?_⟩
  intro _ C K hc collar current V hv same
  refine ⟨fun z => solve (RegularMassChart.weakInput_torus hr semi inputs same z), ?_⟩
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
  filter_upwards [product C K hc collar current V hv same, eventually_gt_atTop 0] with M hM posM
  obtain ⟨Q, n, volume, _, _, _, _, _, _, pm, cover, input, productSolve⟩ := hM
  have split := IsProductMassOn.of_chart_volumes model.spatial volume model.fixed pm.fixed
    model.weak pm.weak posM
  have short := productSolve.short pm.inducing.continuous pm.centers cover input
  have bounded := boundedClass_of_meanClass pm.admissible
  obtain ⟨w, sol⟩ := pm.weak.solve_of_approximation pm.fixed hh (short.dense pm.fixed bounded hh)
  have sol' : SolvesExponentialStep Q n (σ.prod ν) h (uncurry V) (uncurry (curry w)) := by
    simpa using sol
  refine ⟨curry w, Q, n, pm.fixed, split, sol', fun i => ?_⟩
  apply HasShortSolutions.approximate (H := H) _ (ho i) (charts i) quotient hh
    pm.fixed bounded hv sol'
  exact short.weaken fun _ _ _ data => data i

end MeasureTheory
