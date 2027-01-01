/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitFamily
import RicciFlow.Analysis.Elliptic.FlatMeasure
import RicciFlow.Analysis.Elliptic.TorusCap
import RicciFlow.Analysis.Elliptic.JointStep

/-! # The joint current from the spatial and product measure equations

The input family can be extended constantly past the two ends of the
parameter interval. No comparison principle for the solutions is assumed.
The product measures and the approximating trace data must concern the
same product outputs.
-/

open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B L : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v u : X → ℝ → ℝ}

/-- Joint positivity and the original Lipschitz bound propagate through a
step with the stated measure laws, product existence and trace approximations.
For the product equation the measure is normalized by the degree and scale. -/
theorem HasPositiveJointCurrent.of_measure_step
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hb : 0 ≤ B) (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B)
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    (meas : ∀ r, Measurable (fun x => v x r)) (hm : IsLocalFixedMass P m)
    (node : ∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r))
    (ν : Measure (AddCircle (2 * R) × AddCircle (2 * R))) [SFinite ν] [ν.IsOpenPosMeasure]
    (product :
      let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
      ∀ (C K : ℝ), 0 < C →
      (∃ t : ℝ, 0 < t ∧ t < R ∧ ∀ x r, t ≤ |r| → |r| ≤ R → Real.stripCap v C K x r = -K) →
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i)
        (fun x r => Real.stripCap v C K (ι i x) r + 2 * C * r ^ 2)) →
      ∀ V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Measurable (uncurry V) →
      (∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = Real.stripCap v C K x r) →
      (∀ z, ∃ w, SolvesExponentialStep P m σ h (fun x => V x z) w) ∧
      ∃ W : ℝ → X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ,
        ∀ᶠ M in atTop, ∃ Q n, IsLocalFixedMass Q n ∧
          IsProductMassOn P (flatPositive (2 * R) M) Q m (normalizedFlatVolume ν M) n ∧
          SolvesExponentialStep Q n (σ.prod ν) h (uncurry V) (uncurry (W M)) ∧
          ∀ i, HasFlatProductApproximations (U i) R J (b i) (ι i)
            (squareQuotient (2 * R)) h M C (W M)) :
    (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  obtain ⟨cont, slope⟩ := SolvesExponentialStep.continuous_family hm hh node meas lip
  refine ⟨?_, slope⟩
  have existsOp (a : X → ℝ) : ∃ f, (∃ g, SolvesExponentialStep P m σ h a g) →
      SolvesExponentialStep P m σ h a f := by
    by_cases ex : ∃ g, SolvesExponentialStep P m σ h a g
    · exact ⟨ex.choose, fun _ => ex.choose_spec⟩
    · exact ⟨0, fun h => (ex h).elim⟩
  obtain ⟨T, ht⟩ := Classical.axiomOfChoice existsOp
  have idn (r : ℝ) : (fun x => u x r) = T (fun y => v y r) :=
    (node r).unique (ht _ ⟨_, node r⟩) hm hh (meas r)
  refine HasPositiveJointCurrent.elliptic_step hr hh ho pos old hb bound T
    (squareQuotient (2 * R)) (fun r _ x => congrFun (idn r) x) ?_ ?_ bg ?_
  · intro r _ d x
    have translated := (ht _ ⟨_, node r⟩).add_const hm d
    exact congrFun ((ht _ ⟨_, translated⟩).unique translated hm hh
      ((meas r).add measurable_const)) x
  · intro i
    exact cont.comp (((charts i).comp continuous_fst).prodMk continuous_snd)
  intro C K hc collar current
  have seam (x : X) : Real.stripCap v C K x (-R) = Real.stripCap v C K x R := by
    obtain ⟨t, _, tr, same⟩ := collar
    have left : |-R| = R := by rw [abs_neg, abs_of_pos hr]
    have right := abs_of_pos hr
    exact (same x (-R) (by rw [left]; exact tr.le) left.le).trans
      (same x R (by rw [right]; exact tr.le) right.le).symm
  obtain ⟨V, mv, same, cost⟩ := Real.exists_torus_stripCap hr hl hc.le
    (fun r _ => meas r) (fun x r s _ _ => lip x r s) seam
  obtain ⟨slices, W, eq⟩ := product C K hc collar current V mv same
  refine ⟨V, W, chordSq, chordSqLevi, ((L + 4 * C * R) * R) ^ 2,
    (2 * Real.pi / (2 * R)) ^ 2 / 8, same, sq_nonneg _, ?_, abs_chordSqLevi_le, cost, ?_, ?_⟩
  · intro z
    simp [chordSq]
  · filter_upwards [eq, eventually_gt_atTop 0] with M he hm'
    obtain ⟨Q, n, localMass, split, sol, _⟩ := he
    exact split.chordComparison localMass hh hm' mv (fun z => ht _ (slices z))
      (fun z => (hm.continuous _ (ht _ (slices z)).1).measurable) sol
  · intro i
    filter_upwards [eq] with M he
    obtain ⟨Q, n, _, _, _, reg⟩ := he
    exact reg i

end MeasureTheory
