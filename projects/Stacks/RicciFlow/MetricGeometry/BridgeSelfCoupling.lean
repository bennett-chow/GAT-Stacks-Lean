/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridges: how much distortion a self-coupling of the two-point law can see

Source page: `metric-geometry/metric-measure-spaces/bridges.html` ("Simultaneous placement of
two metric spaces"), the details fold-out `#independent` ("How much do independent draws
miss?"), in the two-point example of the section `#choice`.

**Setting.** Take `X = Y = {0, 1}` (here `Bool`) with the discrete distance `δ`
(`δ(i, j) = 0` if `i = j`, else `1`). A pair `p = (x, y)` is of *same* kind if `x = y` and of
*flip* kind otherwise. The law `π_u` (`law u`) gives mass `(1 - u)/2` to each same pair and
`u/2` to each flip pair. The distortion of two pairs is `D(p, q) = |δ(x, x') - δ(y, y')|`
(`distortion`). It equals `1` exactly when `p` and `q` are of different kinds, and `0` otherwise
(`distortion_eq`).

**Result.** A self-coupling of `π_u` is a nonnegative table `γ(p, q)` on pairs of pairs whose two
marginals are both `π_u`. For every such `γ`,
`∑_{p,q} γ(p, q) D(p, q) ≤ 2 min(u, 1 - u)` (`selfCoupling_distortion_le`).
The proof is the page's remark that no law can use the minority kind more than once in each
position: the mass on (same, flip) is at most the total same mass `1 - u` (first marginal) and at
most the total flip mass `u` (second marginal), and likewise for (flip, same). Only `γ ≥ 0` and
the two marginal equations are used; `0 ≤ u ≤ 1` is not assumed.

The bound is attained. For `0 ≤ u ≤ 1` the "most unlike" table `mostUnlike u` puts mass
`a = min(u, 1 - u)` on each order of unlike kinds, the residues `1 - u - a` and `u - a` on two
copies of the same kind, and spreads each mass uniformly over the pairs of the indicated kinds. It
is nonnegative (`mostUnlike_nonneg`), has both marginals `π_u` (`mostUnlike_fst`,
`mostUnlike_snd`; these hold for every real `u`) and its distortion is exactly `2 min(u, 1 - u)`
(`mostUnlike_distortion`). So `2 min(u, 1 - u)` is the greatest distortion of a self-coupling
(`isGreatest_selfCoupling_distortion`). The independent coupling `π_u ⊗ π_u` sees only
`2u(1 - u)` (`independent_distortion`); at `u = 1/2` this is `1/2` against `1`, the factor two of
the page.

Companion: the one-bridge formula, the gluing of `X ⊔ Y` and the bound `min_le_mean` for crossing
tables in this example are in `RicciFlow.MetricGeometry.BridgeGluing` (the related development, not
imported here; the definitions `δ` and `distortion` below repeat its formulas for `Bool`).
Not proved here: the general inequality `∫ D dγ ≤ 2C` for an arbitrary coupling and common bound
`C`, and anything about the limit argument or the flow applications.
-/

namespace RicciFlow.MetricGeometry.BridgeSelfCoupling

/-- The discrete distance on the two-point set `{0, 1}` (here `Bool`): `0` on equal labels and
`1` on different ones. -/
def δ (i j : Bool) : ℝ := if i = j then 0 else 1

/-- The distortion `D(p, q) = |δ(x, x') - δ(y, y')|` of two pairs `p = (x, y)`, `q = (x', y')`
of the two-point example. -/
def distortion (p q : Bool × Bool) : ℝ := |δ p.1 q.1 - δ p.2 q.2|

/-- The law `π_u` on pairs: mass `(1 - u)/2` on each equal pair `(i, i)` ("same" kind) and
`u/2` on each unequal pair `(i, !i)` ("flip" kind). For `0 ≤ u ≤ 1` it is a probability law. -/
noncomputable def law (u : ℝ) (p : Bool × Bool) : ℝ := if p.1 = p.2 then (1 - u) / 2 else u / 2

/-- The "most unlike" self-coupling of `π_u`: with `a = min(u, 1 - u)`, it puts mass `a` on each
ordered pair of unlike kinds, the residues `1 - u - a` on (same, same) and `u - a` on
(flip, flip), and spreads each kind-pair mass uniformly over its `2 × 2` pairs. -/
noncomputable def mostUnlike (u : ℝ) (p q : Bool × Bool) : ℝ :=
  (if p.1 = p.2 then (if q.1 = q.2 then 1 - u - min u (1 - u) else min u (1 - u))
    else (if q.1 = q.2 then min u (1 - u) else u - min u (1 - u))) / 4

/-- A sum over the four pairs in `Bool × Bool`, written out. -/
lemma sum_pairs (f : Bool × Bool → ℝ) :
    (∑ p, f p) = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- The distortion is `1` exactly when `p` and `q` are of different kinds (one same, one flip),
and `0` when they are of the same kind. -/
theorem distortion_eq :
    ∀ p q : Bool × Bool, distortion p q = if (p.1 = p.2 ↔ q.1 = q.2) then 0 else 1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [distortion, δ]

/-- **No self-coupling sees more than `2 min(u, 1 - u)`.** If `γ ≥ 0` has both marginals equal to
`π_u`, then `∑ γ(p, q) D(p, q) ≤ 2 min(u, 1 - u)`. The (same, flip) mass is bounded by the same
row sums of the first marginal, `1 - u`, and by the flip column sums of the second, `u`; the
(flip, same) mass likewise. Nonnegativity of `γ` drops the remaining entries. -/
theorem selfCoupling_distortion_le :
    ∀ (u : ℝ) (γ : Bool × Bool → Bool × Bool → ℝ), (∀ p q, 0 ≤ γ p q) →
      (∀ p, (∑ q, γ p q) = law u p) → (∀ q, (∑ p, γ p q) = law u q) →
      (∑ p, ∑ q, γ p q * distortion p q) ≤ 2 * min u (1 - u) := by
  intro u γ hγ h1 h2
  have h : ∀ a b c d : Bool, 0 ≤ γ (a, b) (c, d) := fun a b c d => hγ _ _
  have r1 := h1 (true, true); have r2 := h1 (true, false)
  have r3 := h1 (false, true); have r4 := h1 (false, false)
  have c1 := h2 (true, true); have c2 := h2 (true, false)
  have c3 := h2 (false, true); have c4 := h2 (false, false)
  simp only [sum_pairs, law] at r1 r2 r3 r4 c1 c2 c3 c4
  norm_num at r1 r2 r3 r4 c1 c2 c3 c4
  rcases min_cases u (1 - u) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
    simp only [sum_pairs, distortion, δ] <;> norm_num <;>
    linarith [h true true true true, h true true true false, h true true false true,
      h true true false false, h true false true true, h true false true false,
      h true false false true, h true false false false, h false true true true,
      h false true true false, h false true false true, h false true false false,
      h false false true true, h false false true false, h false false false true,
      h false false false false]

/-- The independent coupling `π_u ⊗ π_u` has distortion `2u(1 - u)`: the chance that two
independent draws are of different kinds. -/
theorem independent_distortion :
    ∀ u : ℝ, (∑ p, ∑ q, law u p * law u q * distortion p q) = 2 * u * (1 - u) := by
  intro u
  simp only [sum_pairs, law, distortion, δ]
  norm_num
  ring

/-- For `0 ≤ u ≤ 1` the most unlike table is nonnegative: `a = min(u, 1 - u)` lies between `0`
and both `u` and `1 - u`. -/
theorem mostUnlike_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ p q, 0 ≤ mostUnlike u p q := by
  have ha : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
  have hau : min u (1 - u) ≤ u := min_le_left _ _
  have ha1 : min u (1 - u) ≤ 1 - u := min_le_right _ _
  intro p q
  unfold mostUnlike
  split_ifs <;> linarith

/-- The first marginal of the most unlike table is `π_u` (for every real `u`). -/
theorem mostUnlike_fst : ∀ (u : ℝ) (p : Bool × Bool), (∑ q, mostUnlike u p q) = law u p := by
  rintro u ⟨a, b⟩
  cases a <;> cases b <;> simp only [sum_pairs, mostUnlike, law] <;> norm_num <;> ring

/-- The second marginal of the most unlike table is `π_u` (for every real `u`). -/
theorem mostUnlike_snd : ∀ (u : ℝ) (q : Bool × Bool), (∑ p, mostUnlike u p q) = law u q := by
  rintro u ⟨a, b⟩
  cases a <;> cases b <;> simp only [sum_pairs, mostUnlike, law] <;> norm_num <;> ring

/-- The most unlike table attains the bound: its distortion is `2 min(u, 1 - u)`. -/
theorem mostUnlike_distortion :
    ∀ u : ℝ, (∑ p, ∑ q, mostUnlike u p q * distortion p q) = 2 * min u (1 - u) := by
  intro u
  simp only [sum_pairs, mostUnlike, distortion, δ]
  norm_num
  ring

/-- **The greatest distortion of a self-coupling of `π_u` is `2 min(u, 1 - u)`** for
`0 ≤ u ≤ 1`: it bounds every self-coupling (`selfCoupling_distortion_le`) and the most unlike
table attains it (`mostUnlike_distortion`). -/
theorem isGreatest_selfCoupling_distortion {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsGreatest {s : ℝ | ∃ γ : Bool × Bool → Bool × Bool → ℝ, (∀ p q, 0 ≤ γ p q) ∧
      (∀ p, (∑ q, γ p q) = law u p) ∧ (∀ q, (∑ p, γ p q) = law u q) ∧
      s = ∑ p, ∑ q, γ p q * distortion p q} (2 * min u (1 - u)) := by
  refine ⟨⟨mostUnlike u, mostUnlike_nonneg hu0 hu1, mostUnlike_fst u, mostUnlike_snd u,
    (mostUnlike_distortion u).symm⟩, ?_⟩
  rintro s ⟨γ, h0, h1, h2, rfl⟩
  exact selfCoupling_distortion_le u γ h0 h1 h2

end RicciFlow.MetricGeometry.BridgeSelfCoupling
