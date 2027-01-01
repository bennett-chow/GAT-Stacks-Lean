module

public import Mathlib

/-!
# Statements of Section 12 (`lem:packing-clocks`, weighted packing, and the 1D counterexample)

This file formalizes the `Prop`-valued target statements of Section 12 of
`paper/generic-type-i.tex` (lines 13060--13178).  The proofs are in
`GenericTypeI.SurvivingClockPairs.PackingClocks`.

The ambient Euclidean space is `EuclideanSpace ℝ (Fin k)`, so that `‖y - x‖` is the
manuscript's Euclidean distance `|y - x|`, and the unit sphere is `‖e‖ = 1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set
open scoped Topology

/-- Lemma `lem:packing-clocks`, high-dimensional part (`paper/generic-type-i.tex`,
lines 13075--13083).

Let `D` be dense in an open set `V ⊆ ℝ^k` and let `F : D → ℝ^q` be bounded, with
`1 ≤ q < k`.  For every `p ∈ V` there are `x_i, y_i ∈ D` tending to `p`, with
`γ_i = ‖y_i - x_i‖ > 0`,
`‖F(y_i) - F(x_i)‖ = o(γ_i)`, and `(y_i - x_i)/γ_i → e` for some unit vector `e`. -/
def LemPackingClocksHighDimStatement : Prop :=
  ∀ (k q : ℕ), 1 ≤ q → q < k →
    ∀ (V : Set (EuclideanSpace ℝ (Fin k))), IsOpen V →
      ∀ (D : Set (EuclideanSpace ℝ (Fin k))), D ⊆ V → V ⊆ closure D →
        ∀ (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)),
          Bornology.IsBounded (F '' D) →
            ∀ p ∈ V,
              ∃ (x y : ℕ → EuclideanSpace ℝ (Fin k)),
                ∃ e : EuclideanSpace ℝ (Fin k),
                  ‖e‖ = 1 ∧
                  (∀ i, x i ∈ D ∧ y i ∈ D) ∧
                  Tendsto x atTop (𝓝 p) ∧
                  Tendsto y atTop (𝓝 p) ∧
                  (∀ i, 0 < ‖y i - x i‖) ∧
                  Tendsto (fun i => ‖F (y i) - F (x i)‖ / ‖y i - x i‖)
                    atTop (𝓝 0) ∧
                  Tendsto (fun i => (‖y i - x i‖)⁻¹ • (y i - x i)) atTop (𝓝 e)

/-- Lemma `lem:packing-clocks`, one-dimensional part (`paper/generic-type-i.tex`,
lines 13084--13086 and 13100--13117).

When `q = k = 1`, every open subinterval `(a,b) ⊆ V` contains pairs `x_i, y_i ∈ D`
with `|y_i - x_i| → 0` and `|F(y_i) - F(x_i)| = O(|y_i - x_i|)`. -/
def LemPackingClocksOneDimStatement : Prop :=
  ∀ (V : Set ℝ), IsOpen V →
    ∀ (D : Set ℝ), D ⊆ V → V ⊆ closure D →
      ∀ (F : ℝ → ℝ), Bornology.IsBounded (F '' D) →
        ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ V →
          ∃ C : ℝ, ∃ x y : ℕ → ℝ,
            (∀ i, x i ∈ D ∩ Set.Ioo a b) ∧
            (∀ i, y i ∈ D ∩ Set.Ioo a b) ∧
            (∀ i, 0 < |y i - x i|) ∧
            Tendsto (fun i => |y i - x i|) atTop (𝓝 0) ∧
            (∀ i, |F (y i) - F (x i)| ≤ C * |y i - x i|)

/-- Lemma `lem:packing-clocks` (`paper/generic-type-i.tex`, lines 13069--13086):
the high-dimensional statement together with the one-dimensional statement. -/
def LemPackingClocksStatement : Prop :=
  LemPackingClocksHighDimStatement ∧ LemPackingClocksOneDimStatement

/-- The "common limit need not be prescribable" assertion after `lem:packing-clocks`
(`paper/generic-type-i.tex`, lines 13119--13128).

There are a bounded continuous strictly increasing `F : ℝ → ℝ` on `(0,1)` and a dense
`G_δ` set `D ⊆ (0,1)` such that at every `p ∈ D` no bounded-slope secant sequences in
`D` converge to `p`.  The manuscript's stronger local statement is that for every
`N` there is a neighbourhood of `p` on which every distinct pair has slope at least
`N + 1`; the conclusion below is the stated consequence. -/
def OneDimUnprescribableLimitStatement : Prop :=
  ∃ F : ℝ → ℝ,
    Bornology.IsBounded (F '' Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn F (Set.Ioo (0 : ℝ) 1) ∧
    StrictMonoOn F (Set.Ioo (0 : ℝ) 1) ∧
    ∃ D : Set ℝ,
      D ⊆ Set.Ioo (0 : ℝ) 1 ∧
      IsGδ D ∧
      Set.Ioo (0 : ℝ) 1 ⊆ closure D ∧
      ∀ p ∈ D,
        ¬ ∃ (C : ℝ) (x y : ℕ → ℝ),
          (∀ i, x i ∈ D) ∧
          (∀ i, y i ∈ D) ∧
          Tendsto x atTop (𝓝 p) ∧
          Tendsto y atTop (𝓝 p) ∧
          (∀ i, 0 < |y i - x i|) ∧
          (∀ i, |F (y i) - F (x i)| ≤ C * |y i - x i|)

/-- Weighted packing, equation `eq:weighted-packing` (`paper/generic-type-i.tex`,
lines 13157--13177).

Let `F = (F_1,…,F_q)` be bounded on a dense subset `D` of an open set
`V ⊆ ℝ^k`.  If `d_i > 0` and `∑_i d_i < k`, then for every `p ∈ V` one can choose
`x_j, y_j ∈ D` tending to `p` with
`|F_i(y_j) - F_i(x_j)| = o(‖y_j - x_j‖^{d_i})` for every `i`, and with the unit
chord directions converging. -/
def WeightedPackingStatement : Prop :=
  ∀ (k q : ℕ), 1 ≤ k → 1 ≤ q →
    ∀ d : Fin q → ℝ, (∀ r, 0 < d r) → (∑ r, d r) < (k : ℝ) →
      ∀ (V : Set (EuclideanSpace ℝ (Fin k))), IsOpen V →
        ∀ (D : Set (EuclideanSpace ℝ (Fin k))), D ⊆ V → V ⊆ closure D →
          ∀ F : EuclideanSpace ℝ (Fin k) → (Fin q → ℝ),
            (∀ r, Bornology.IsBounded ((fun z => F z r) '' D)) →
              ∀ p ∈ V,
                ∃ (x y : ℕ → EuclideanSpace ℝ (Fin k)),
                  ∃ e : EuclideanSpace ℝ (Fin k),
                    ‖e‖ = 1 ∧
                    (∀ j, x j ∈ D ∧ y j ∈ D) ∧
                    Tendsto x atTop (𝓝 p) ∧
                    Tendsto y atTop (𝓝 p) ∧
                    (∀ j, 0 < ‖y j - x j‖) ∧
                    (∀ r : Fin q,
                      Tendsto (fun j => |F (y j) r - F (x j) r| /
                        ‖y j - x j‖ ^ (d r)) atTop (𝓝 0)) ∧
                    Tendsto (fun j => (‖y j - x j‖)⁻¹ • (y j - x j)) atTop (𝓝 e)

end GenericTypeI
