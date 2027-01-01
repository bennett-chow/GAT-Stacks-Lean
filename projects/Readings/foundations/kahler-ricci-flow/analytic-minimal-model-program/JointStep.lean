/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointMaximum
import RicciFlow.Analysis.Elliptic.StripCap
import RicciFlow.Analysis.Elliptic.FlatProduct

/-! # The joint current at the next elliptic node

The same constants must work in every spatial chart. The analytic
hypothesis concerns the product equation for the capped data, including
comparison and the estimates for smoothing at fixed scale.
-/

open Set Filter

namespace MeasureTheory

variable {I E X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h B : ℝ} {J : E → E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v u : X → ℝ → ℝ}

/-- The capped datum in a local flat potential. The branches need not
be differentiable and the background is allowed to be degenerate. -/
theorem HasPositiveJointCurrent.stripCap {D : Set E} {A : E → E → ℝ} {f : E → ℝ → ℝ}
    (old : HasPositiveJointCurrent μ D R J A f) (ho : IsOpen D)
    (pos : ∀ x ∈ D, ∀ e, 0 ≤ A x e) {C : ℝ} (hc : 0 ≤ C) (K : ℝ) :
    HasPositiveJointCurrent μ D R J A
      (fun x r => Real.stripCap f C K x r + 2 * C * r ^ 2) := by
  have eq : (fun x r => Real.stripCap f C K x r + 2 * C * r ^ 2) =
      (fun x r => Max.max (f x r) (-K + 2 * C * r ^ 2)) := by
    funext x r
    unfold Real.stripCap
    rcases le_total (f x r - 2 * C * r ^ 2) (-K) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : f x r ≤ -K + 2 * C * r ^ 2)]
    · rw [max_eq_left h, max_eq_left (by linarith : -K + 2 * C * r ^ 2 ≤ f x r)]
      ring
  rw [eq]
  exact old.max (.quadratic R J old.2.1 pos hc K) ho

/-- One step on the whole open strip. The product construction is requested
only after verifying a constant collar and input positivity in every chart.
Its comparison and regular estimates refer to the same product outputs.
The spatial operator T is used on the actual slices and their translates. -/
theorem HasPositiveJointCurrent.elliptic_step (hr : 0 < R) (hh : 0 < h)
    (ho : ∀ i, IsOpen (U i)) (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e)
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hb : 0 ≤ B) (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B)
    (T : (X → ℝ) → X → ℝ) (ζ : ℝ × ℝ → Z)
    (node : ∀ r ∈ Ioo (-R) R, ∀ x, u x r = T (fun y => v y r) x)
    (shift : ∀ r ∈ Ioo (-R) R, ∀ d x,
      T (fun y => v y r + d) x = T (fun y => v y r) x + d)
    (hu : ∀ i, Continuous (fun p : E × ℝ => u (ι i p.1) p.2))
    (bg : ∀ i e, Continuous (fun x => b i x e))
    (product : ∀ (C K : ℝ), 0 < C →
      (∃ t : ℝ, 0 < t ∧ t < R ∧ ∀ x r, t ≤ |r| → |r| ≤ R → Real.stripCap v C K x r = -K) →
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i)
        (fun x r => Real.stripCap v C K (ι i x) r + 2 * C * r ^ 2)) →
      ∃ (V : X → Z → ℝ) (W : ℝ → X → Z → ℝ) (ρ κ : Z → Z → ℝ) (L D : ℝ),
        (∀ x r, |r| ≤ R → ∀ q, V x (ζ (r, q)) = Real.stripCap v C K x r) ∧
        0 ≤ L ∧ (∀ z, ρ z z = 0) ∧ (∀ z y, |κ z y| ≤ D) ∧
        (∀ x z y, (V x y - V x z) ^ 2 ≤ L * ρ z y) ∧
        (∀ᶠ M in atTop, Real.HasSeparatedComparison h M ρ κ V (W M)
          (fun x z => T (fun y => V y z) x)) ∧
        ∀ i, ∀ᶠ M in atTop,
          HasFlatProductApproximations (U i) R J (b i) (ι i) ζ h M C (W M)) :
    ∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x)) := by
  intro i
  apply HasPositiveJointCurrent.of_smaller_strips hr
  intro s hs sr
  obtain ⟨t, C, K, st, tr, hc, core, collar⟩ := Real.exists_stripCap hs.le sr hb bound
  obtain ⟨V, W, ρ, κ, L, D, same, hl, zero, curv, mod, comp, regular⟩ :=
    product C K hc ⟨t, hs.trans st, tr, collar⟩
      (fun j => (old j).stripCap (ho j) (pos j) hc.le K)
  have sub : Ioo (-s) s ⊆ Ioo (-R) R :=
    Ioo_subset_Ioo (neg_le_neg sr.le) sr.le
  have reg : ∀ᶠ M in atTop,
      HasFlatProductApproximations (U i) s J (b i) (ι i) ζ h M C (W M) := by
    filter_upwards [regular i] with M hm
    obtain ⟨c, pc, app⟩ := hm
    exact ⟨c, pc, fun A hA tiny => app A hA (fun y hy =>
      ⟨(tiny hy).1, sub (tiny hy).2.1, trivial⟩)⟩
  apply HasPositiveJointCurrent.of_flat_products (hu i) (bg i) hh hl zero curv mod comp reg
  intro x _ r rs q
  have eq : (fun y => V y (ζ (r, q))) = (fun y => v y r + -(2 * C * r ^ 2)) := by
    funext y
    rw [same y r (abs_lt.mpr (sub rs)).le, core y r (abs_lt.mpr rs).le, sub_eq_add_neg]
  rw [eq, shift r (sub rs), node r (sub rs), sub_eq_add_neg]

end MeasureTheory
