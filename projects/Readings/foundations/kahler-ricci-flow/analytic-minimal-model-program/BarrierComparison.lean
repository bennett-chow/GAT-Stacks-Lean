/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProductDensity
import RicciFlow.Analysis.Elliptic.FlatBarriers

/-! # Both signs of the separated comparison

The same candidate is an exact solution for a modified input. Its
residual is the difference of this input from the prescribed one.
-/

open Set Filter Function

namespace MeasureTheory

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z]
  [OpensMeasurableSpace (X × Z)]
  {P : Set (X → ℝ)} {Q : Set (Z → ℝ)} {R : Set (X × Z → ℝ)}
  {m : (X → ℝ) → Measure X} {n : (Z → ℝ) → Measure Z}
  {p : (X × Z → ℝ) → Measure (X × Z)}
  {μ : Measure X} {ν : Measure Z} [SFinite ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
  {h M : ℝ} {V W w : X → Z → ℝ} {ρ κ : Z → Z → ℝ}

/-- The normalized split formula, the scalar measure of a penalty and
the two node equations imply comparison with every separated barrier.
The solution on the product need not be smooth. -/
theorem IsProductMassOn.separatedComparison
    (split : IsProductMassOn P Q R m n p) (locality : IsLocalFixedMass R p)
    (hh : 0 < h) (input : Measurable (uncurry V))
    (spatial : ∀ z, SolvesExponentialStep P m μ h (fun x => V x z) (fun x => w x z))
    (hw : ∀ z, Measurable (fun x => w x z))
    (product : SolvesExponentialStep R p (μ.prod ν) h (uncurry V) (uncurry W))
    (hr : ∀ z, Measurable (ρ z)) (hk : ∀ z, Measurable (κ z))
    (curve : ∀ z d t, (∀ y, 0 < 1 + t * κ z y / M) →
      (fun y => d + t * ρ z y) ∈ Q ∧
      n (fun y => d + t * ρ z y) = ν.withDensity
        (fun y => ENNReal.ofReal (1 + t * κ z y / M))) :
    Real.HasSeparatedComparison h M ρ κ V W w := by
  intro z d t pos
  let r := fun y => d + t * ρ z y
  let q := fun y => 1 + t * κ z y / M
  have mr : Measurable r := measurable_const.add (measurable_const.mul (hr z))
  have mq : Measurable q := measurable_const.add ((measurable_const.mul (hk z)).div_const M)
  have me : Measurable (fun y => r y - 2 * h * Real.log (q y)) :=
    mr.sub (measurable_const.mul mq.log)
  obtain ⟨mem, eq⟩ := curve z d t pos
  have penalty := SolvesExponentialStep.of_density hh mem pos eq
  have mv : Measurable (fun x => V x z) :=
    input.comp (measurable_id.prodMk measurable_const)
  have candidate := split.solve (spatial z) penalty mv (hw z) me mr
  constructor
  · intro upper x y
    have le : uncurry V ≤ᵐ[μ.prod ν]
        fun a => V a.1 z + (r a.2 - 2 * h * Real.log (q a.2)) := by
      refine Eventually.of_forall ?_
      rintro ⟨i, j⟩
      change V i j ≤ V i z + (d + t * ρ z j - 2 * h * Real.log (1 + t * κ z j / M))
      linarith [upper i j]
    rw [add_assoc]
    exact product.mono candidate locality hh input le (x, y)
  · intro lower x y
    have le : (fun a : X × Z => V a.1 z + (r a.2 - 2 * h * Real.log (q a.2))) ≤ᵐ[μ.prod ν]
        uncurry V := by
      refine Eventually.of_forall ?_
      rintro ⟨i, j⟩
      change V i z + (d + t * ρ z j - 2 * h * Real.log (1 + t * κ z j / M)) ≤ V i j
      linarith [lower i j]
    have meas : Measurable (fun a : X × Z => V a.1 z + (r a.2 - 2 * h * Real.log (q a.2))) :=
      (mv.comp measurable_fst).add (me.comp measurable_snd)
    rw [add_assoc]
    exact candidate.mono product locality hh meas le (x, y)

end MeasureTheory
