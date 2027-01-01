/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointApproximation
import RicciFlow.Analysis.Distribution.LeviQuadratic
import RicciFlow.Analysis.Elliptic.FlatBarriers
import RicciFlow.Analysis.Elliptic.FlatTrace

/-! # Recovering the joint current from one elliptic product step

The regular product has points in X × Z. The chart maps into it by ι and ζ.
Smooth approximations are taken at fixed flat scale M. Only their values
must converge and only the fixed-scale lower bound must be uniform.
-/

open Set Filter Function
open scoped ContDiff

namespace MeasureTheory

variable {E X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Analytic inputs on the regular product for a fixed elliptic problem.
F extends the smooth approximating potential across the chart boundary
by a cutoff. The last inequality is the dual norm inequality for dz in
the approximating metric. S is its squared dual norm. -/
def HasFlatProductApproximations (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ)
    (ι : E → X) (ζ : ℝ × ℝ → Z) (h M C : ℝ) (W : X → Z → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : Set (E × ℝ × ℝ), IsCompact K → K ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ) →
    ∀ ε : ℝ, 0 < ε → ∃ (S : X × Z → ℝ) (F : E × ℝ × ℝ → ℝ),
      Real.FlatTraceComparison h (M - C) ε c S ∧ ContDiff ℝ ∞ F ∧
      ∀ p ∈ K, |F p - W (ι p.1) (ζ p.2)| ≤ ε ∧
        ∀ (v : E) (a d : ℝ), a ^ 2 + d ^ 2 ≤ S (ι p.1, ζ p.2) *
          (b p.1 v / 2 + Real.leviTest J F v a d p.1 p.2.1 p.2.2 + M * (a ^ 2 + d ^ 2))

variable {U : Set E} {R h M C L B : ℝ} {J : E → E} {b : E → E → ℝ}
  {ι : E → X} {ζ : ℝ × ℝ → Z} {ρ κ : Z → Z → ℝ} {V w : X → Z → ℝ}

/-- Remove the loss at fixed M. The corrected potential has an arbitrarily
small Levi deficit in each prescribed direction. The bound c can depend on M. -/
theorem HasFlatProductApproximations.corrected {W : X → Z → ℝ}
    (data : HasFlatProductApproximations U R J b ι ζ h M C W)
    (hh : 0 < h) (hm : C < M)
    {K : Set (E × ℝ × ℝ)} (hc : IsCompact K) (hs : K ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ))
    (v : E) (a d : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ G : E × ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ p ∈ K,
      |G p - (W (ι p.1) (ζ p.2) + 2 * C * p.2.1 ^ 2)| ≤ δ ∧
      -δ ≤ b p.1 v / 2 + Real.leviTest J G v a d p.1 p.2.1 p.2.2 := by
  obtain ⟨c, pos, approx⟩ := data
  let A := M - C
  let z := a ^ 2 + d ^ 2
  have ha : 0 < A := sub_pos.mpr hm
  have hz : 0 ≤ z := by unfold z; positivity
  let ε := min δ (δ * c / (1 + A * z))
  have he : 0 < ε := by unfold ε; positivity
  have small : ε / c * (A * z) ≤ δ := by
    have hε : ε * (1 + A * z) ≤ δ * c :=
      (le_div_iff₀ (by positivity : 0 < 1 + A * z)).mp (min_le_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith
  obtain ⟨S, F, tr, hf, ctrl⟩ := approx K hc hs ε he
  refine ⟨fun p => F p + 2 * C * p.2.1 ^ 2, by fun_prop, ?_⟩
  intro p hp
  obtain ⟨val, dual⟩ := ctrl p hp
  refine ⟨by rw [add_sub_add_right_eq_sub]; exact val.trans (min_le_left _ _), ?_⟩
  let y := (ι p.1, ζ p.2)
  let N := b p.1 v / 2 + Real.leviTest J F v a d p.1 p.2.1 p.2.2 + M * z
  have rel : z ≤ S y * N := dual v a d
  have hn : 0 ≤ N := nonneg_of_mul_nonneg_right (hz.trans rel) (tr.1 y)
  have ht := tr.trace_le hh ha he.le pos y
  have lower := (Real.rank_one_dominates ha (div_nonneg he.le pos.le) hz hn rel ht).2
  rw [Real.leviTest_add_quadratic J hf]
  unfold N A z at lower
  unfold A z at small
  linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ → ℝ}

/-- Joint positivity of the spatial output from the scalar product
comparison, the fixed-scale trace hypotheses and the frozen slice identity.
No mixed estimate on the spatial output is a hypothesis. -/
theorem HasPositiveJointCurrent.of_flat_products {W : ℝ → X → Z → ℝ}
    (hu : Continuous (uncurry u)) (hb : ∀ v, Continuous (fun x => b x v))
    (hh : 0 < h) (hl : 0 ≤ L) (zero : ∀ z, ρ z z = 0) (curv : ∀ z y, |κ z y| ≤ B)
    (modulus : ∀ x z y, (V x y - V x z) ^ 2 ≤ L * ρ z y)
    (compare : ∀ᶠ M in atTop, Real.HasSeparatedComparison h M ρ κ V (W M) w)
    (regular : ∀ᶠ M in atTop, HasFlatProductApproximations U R J b ι ζ h M C (W M))
    (frozen : ∀ x ∈ U, ∀ r ∈ Ioo (-R) R, ∀ q, w (ι x) (ζ (r, q)) = u x r - 2 * C * r ^ 2) :
    HasPositiveJointCurrent μ U R J b u := by
  have limit := Real.tendstoUniformly_of_separated_comparison compare hh hl zero curv modulus
  apply HasPositiveJointCurrent.of_smooth_approximation hu hb
  intro K hc hs v a d δ hd
  have near := Metric.tendstoUniformly_iff.mp limit (δ / 2) (half_pos hd)
  obtain ⟨M, hM, app, err⟩ := ((eventually_gt_atTop C).and (regular.and near)).exists
  obtain ⟨G, hg, ctrl⟩ := app.corrected hh hM hc hs v a d (half_pos hd)
  refine ⟨G, hg, ?_⟩
  rintro ⟨x, r, q⟩ hp
  obtain ⟨fit, lower⟩ := ctrl _ hp
  have step := err (ι x, ζ (r, q))
  rw [Real.dist_eq] at step
  change |w (ι x) (ζ (r, q)) - W M (ι x) (ζ (r, q))| < δ / 2 at step
  rw [frozen x (hs hp).1 r (hs hp).2.1] at step
  dsimp only at fit lower ⊢
  refine ⟨abs_le.mpr ?_, by linarith⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp fit
  obtain ⟨h₃, h₄⟩ := abs_lt.mp step
  constructor <;> linarith

end MeasureTheory
