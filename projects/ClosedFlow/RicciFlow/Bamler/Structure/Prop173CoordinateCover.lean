/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173TransverseDisk

/-! # The coordinate covering for Proposition 17.3 on one row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, main proof of
`Prop_eps_reg_codim_4_weaker` (~7322) and `Prop_Slicing` (~6425–6452).

The frozen sequential `TwoSplitCoordinateCoverStatement` is reduced to one
single-row statement with explicit tolerance, `TwoSplitRowCoverStatement`: for
each entropy budget `A` there are a tolerance `δ₀ > 0` and one potential bound
`F₀` such that every single normalized two-split static selfsimilar row with
tolerance `δ ≤ δ₀` covers the open radius-four disk at every time of `[-2,-1]` by
points of potential at most `F₀`.

Both directions are proved here (`twoSplitCoordinateCover_of_row` and
`twoSplitRowCover_of_coordinateCover`), so the single-row child is exactly as
strong as the frozen statement: it is true precisely when the frozen statement is.

## Why a measure-only route does not give exact covering

On one fixed row the weak pushforward heat equation for the conjugate measure
`y(t)_# ν_t` has error `‖∇²φ‖_∞ · δ` against a test function `φ`. Positive
mass of `y(t)⁻¹ (B(z, r))` therefore follows only for `r` above a scale
depending on the fixed `δ`, not for every `r > 0`; the step
"density + compact image ⇒ covering" needs every `r`. Exact covering needs
pointwise `C¹` control of `y(t)` near a regular point (local smooth convergence
and a quantitative inverse function theorem), which is the source route.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Child (single-row coordinate covering).** Bamler III, main proof of
`Prop_eps_reg_codim_4_weaker` (~7322) with `Prop_Slicing` (~6425–6452), stated on
one row with an explicit tolerance. For each entropy budget `A` there are a
tolerance `δ₀ > 0` and a potential bound `F₀` such that every row with pole time
`0`, a regular kernel slab containing the splitting band, entropy at least `-A`,
two strong coordinates, almost selfsimilarity and almost staticity at one
tolerance `δ ∈ (0, min δ₀ (1/4)]` has: at every `t ∈ [-2,-1]`, every point of the
open radius-four disk is `y(t)(x)` for some `x` with `f(x,t) ≤ F₀`. It is
equivalent to `TwoSplitCoordinateCoverStatement`
(`twoSplitRowCover_of_coordinateCover`). -/
def TwoSplitRowCoverStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ A : ℝ, ∃ δ₀ F₀ : ℝ, 0 < δ₀ ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
    X.time = 0 → 0 < δ → δ ≤ 1 / 4 → δ ≤ δ₀ →
    X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular → -A ≤ X.entropy →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    IsAlmostSelfsimilar X.data.S X.kernel 0 δ 1 X.data.basepoint →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 4 →
      ∃ x : X.data.M, WithLp.toLp 2 (fun j => y j t x) = z ∧
        kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ F₀

/-- The frozen sequential covering from the single-row covering: the tolerances
tend to zero, so a tail lies below the single-row tolerance. -/
theorem twoSplitCoordinateCover_of_row (hrow : TwoSplitRowCoverStatement.{u} E) :
    TwoSplitCoordinateCoverStatement.{u} E := by
  intro hdim A X δ y hrows
  obtain ⟨δ₀, F₀, hδ₀, hcov⟩ := hrow hdim A
  refine ⟨F₀, ?_⟩
  have hev : ∀ᶠ i in atTop, δ i ≤ δ₀ :=
    hrows.tolerance_tendsto.eventually (ge_mem_nhds hδ₀)
  filter_upwards [hev] with i hi
  exact hcov (X i) (δ i) (y i) (hrows.time_eq i) (hrows.tolerance_pos i)
    (hrows.tolerance_le i) hi (hrows.kernel_start i) (hrows.regular i) (hrows.entropy i)
    (hrows.split i) (hrows.selfsimilar i) (hrows.static i)

/-- The single-row covering from the frozen sequential covering, by a diagonal
argument: rows failing with tolerance `1/(k+1)` and bound `k` would form a
normalized sequence with no common potential bound on any tail. -/
theorem twoSplitRowCover_of_coordinateCover
    (hcover : TwoSplitCoordinateCoverStatement.{u} E) :
    TwoSplitRowCoverStatement.{u} E := by
  classical
  intro hdim A
  by_contra hne
  push Not at hne
  have hbad : ∀ k : ℕ, ∃ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ)
      (y : Fin 2 → ℝ → X.data.M → ℝ),
      X.time = 0 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ 1 / ((k : ℝ) + 1) ∧
      X.kernelStart ≤ splittingStart 0 δ 1 ∧
      Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -A ≤ X.entropy ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y ∧
      IsAlmostSelfsimilar X.data.S X.kernel 0 δ 1 X.data.basepoint ∧
      X.almostStatic δ ∧
      ∃ t ∈ Icc (-2 : ℝ) (-1), ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 4 ∧
        ∀ x : X.data.M, WithLp.toLp 2 (fun j => y j t x) = z →
          (k : ℝ) < kernelPotential X.data.S.base.metric X.kernel t 0
            X.data.basepoint x := by
    intro k
    obtain ⟨X, δ, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, t, ht, z, hz, hx⟩ :=
      hne (1 / ((k : ℝ) + 1)) k (by positivity)
    exact ⟨X, δ, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, t, ht, z, hz, hx⟩
  choose X δ y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t ht z hz hx using hbad
  have htend : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (h2 k).le) h4 ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hrows : NormalizedTwoSplitRows A X δ y :=
    ⟨h1, h2, htend, h3, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨F₀, hev⟩ := hcover hdim A X δ y hrows
  obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop ⌈F₀⌉₊)).exists
  obtain ⟨x, hxz, hxF⟩ := hk.1 (t k) (ht k) (z k) (hz k)
  have hF : F₀ ≤ (k : ℝ) := (Nat.le_ceil F₀).trans (by exact_mod_cast hk.2)
  exact absurd (hx k x hxz) (not_lt.mpr (hxF.trans hF))

/-- The coordinate covering, closed over the single-row child
`TwoSplitRowCoverStatement` (equivalent to it). -/
theorem twoSplitCoordinateCover (hrow : TwoSplitRowCoverStatement.{u} E) :
    TwoSplitCoordinateCoverStatement.{u} E :=
  twoSplitCoordinateCover_of_row hrow


end RicciFlow.Bamler.Structure
