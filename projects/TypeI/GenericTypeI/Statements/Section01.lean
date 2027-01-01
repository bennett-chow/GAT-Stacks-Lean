/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Geometry.Metric.SpaceOfMetrics.Baire
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Statements of Sections 1 and 3 (`thm:main`, `thm:criterion`, and `all-horizon-category`)

This file formalizes the `Prop`-valued target statements of Sections 1 and 3 of
`paper/generic-type-i.tex` (none of them proved here):
- `ThmMainTypeIStatement`, `ThmMainBryantMeagreStatement`, `ThmMainBryantNowhereDenseStatement`,
  `ThmMainEquivMeagreStatement`, `ThmMainEquivNowhereDenseStatement`, and `ThmMainStatement`
  (Proposed Theorem `thm:main`, lines 68–83);
- `ThmCriterionPart1Statement`, `ThmCriterionPart2Statement`, `ThmCriterionPart3Statement`, and
  `ThmCriterionStatement` (Theorem `thm:criterion`, lines 332–344);
- `allHorizonTheta`, `allHorizonFunctional`, `allHorizonSublevel`, and `AllHorizonCategoryStatement`
  (the `all-horizon-category` argument, lines 519–579).

The unnumbered "Topological exclusion of Bryant blow-ups" (line 312) depends on Section 5 terminal
kernels and is omitted here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics

universe u

section Section01

/-- Generic Type I first singularities on a closed three-manifold `M`: there is a residual subset
of `Met(M)` such that every metric `g` in it with `T(g) < ∞` has a Type I first singularity
(`paper/generic-type-i.tex`, lines 69–75). -/
def ThmMainTypeIStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
    maximalTime g.toMetric < ⊤ → HasTypeISingularity g.toMetric

section Section01Vars

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- Meagre formulation of generic Bryant blow-up exclusion on `M`: the set of initial metrics
producing a pointed smooth Bryant blow-up at a finite first singular time is meagre in `Met(M)`
(`paper/generic-type-i.tex`, lines 76–78). -/
def ThmMainBryantMeagreStatement : Prop :=
  IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric}

/-- Nowhere-dense formulation of generic Bryant blow-up exclusion on `M`: the set of initial
metrics producing a Bryant blow-up is nowhere dense in `Met(M)` (`paper/generic-type-i.tex`,
lines 78–82). -/
def ThmMainBryantNowhereDenseStatement : Prop :=
  IsNowhereDense {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric}

/-- Equivalence between generic Type I first singularities and meagreness of Bryant-producing
metrics on `M` (`paper/generic-type-i.tex`, lines 76–78). -/
def ThmMainEquivMeagreStatement : Prop :=
  ThmMainTypeIStatement M ↔ ThmMainBryantMeagreStatement M

/-- Equivalence between meagreness and nowhere denseness of Bryant-producing metrics on `M`
(`paper/generic-type-i.tex`, lines 78–82 and `all-horizon-category` lines 519–553). -/
def ThmMainEquivNowhereDenseStatement : Prop :=
  ThmMainBryantMeagreStatement M ↔ ThmMainBryantNowhereDenseStatement M

/-- Proposed Theorem `thm:main` (`paper/generic-type-i.tex`, lines 68–83): for every closed smooth
three-manifold `M : Type u`, generic Type I first singularities, meagreness and nowhere denseness
of Bryant blow-ups, and the two stated equivalences all hold. -/
def ThmMainStatement : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N] [CompactSpace N] [T2Space N],
    ThmMainTypeIStatement N ∧
    ThmMainBryantMeagreStatement N ∧
    ThmMainBryantNowhereDenseStatement N ∧
    ThmMainEquivMeagreStatement N ∧
    ThmMainEquivNowhereDenseStatement N

/-- Part 1 of Theorem `thm:criterion` (`paper/generic-type-i.tex`, line 335): a finite first
singularity produces a Bryant blow-up if and only if it is Type II. (Both predicates already
incorporate `maximalTime g.toMetric < ⊤`.) -/
def ThmCriterionPart1Statement : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
    HasBryantBlowUp g.toMetric ↔ HasTypeIISingularity g.toMetric

/-- Part 2 of Theorem `thm:criterion` (`paper/generic-type-i.tex`, lines 336–341): Bryant-producing
metrics are meagre in `Met(M)` iff for each `N > 0` and nonempty open `U ⊆ Met(M)` there are a
nonempty open `V ⊆ U` and `C : ℝ` bounding `(v - u) * K_g(u)` for all `g ∈ V` and rationals
`0 ≤ u < v < N` with `v < T(g)`. -/
def ThmCriterionPart2Statement : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} ↔
    ∀ (N : ℕ), 0 < N →
      ∀ (U : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)), IsOpen U → U.Nonempty →
        ∃ (V : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
          ∃ C : ℝ, ∀ g ∈ V, ∀ (u v : ℚ),
            0 ≤ u → u < v → (v : ℚ) < N → ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric →
              ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ) ≤ C

/-- The set `B_N` of metrics producing a Bryant blow-up at a first singular time at most `N`
(`paper/generic-type-i.tex`, line 342). -/
def bryantBlowUpByTime (N : ℕ) : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  {g | HasBryantBlowUp g.toMetric ∧ maximalTime g.toMetric ≤ (N : ℝ≥0∞)}

end Section01Vars

/-- The set `W_{N, A}` of metrics admitting a rational regular-time test `(v - u) * K_g(u) > A`
with `0 ≤ u < v < N` and `v < T(g)` (`paper/generic-type-i.tex`, lines 342 and 501). -/
def regularTestGtSet
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (N : ℕ) (A : ℝ) : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  {g | ∃ u v : ℚ, 0 ≤ u ∧ u < v ∧ (v : ℚ) < N ∧
    ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric ∧
    A < ((v : ℝ) - (u : ℝ)) * curvatureMax g.toMetric (u : ℝ)}

section Section01Tail

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- Part 3 of Theorem `thm:criterion` (`paper/generic-type-i.tex`, line 342): if generic exclusion
fails, there exist `N > 0` and a nonempty open `U ⊆ Met(M)` in which `B_N ∩ U` is a dense `Gδ`
subset of `U`, and in particular for every `A : ℝ` the metrics in `U` admitting a regular-time test
of value `> A` form an open dense subset of `U`. -/
def ThmCriterionPart3Statement : Prop :=
  ¬ IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} →
    ∃ (N : ℕ) (_hN : 0 < N) (U : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
      IsOpen U ∧ U.Nonempty ∧
      IsGδ ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
        bryantBlowUpByTime M N) ∧
      Dense ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
        bryantBlowUpByTime M N) ∧
      ∀ A : ℝ,
        IsOpen ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
          regularTestGtSet M N A) ∧
        Dense ((Subtype.val : U → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ⁻¹'
          regularTestGtSet M N A)

/-- Theorem `thm:criterion` (`paper/generic-type-i.tex`, lines 332–344): conjunction of Parts 1–3
on every closed smooth three-manifold `M : Type u`. -/
def ThmCriterionStatement : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N] [CompactSpace N] [T2Space N],
    ThmCriterionPart1Statement N ∧
    ThmCriterionPart2Statement N ∧
    ThmCriterionPart3Statement N

end Section01Tail

end Section01

section Section03

/-- The compactifying map `θ : [0, ∞] → ℝ` defined by `θ(t) = t / (1 + t)` for finite `t` and
`θ(∞) = 1` (`paper/generic-type-i.tex`, lines 522–523). -/
def allHorizonTheta (t : ℝ≥0∞) : ℝ :=
  if t = ⊤ then 1 else t.toReal / (1 + t.toReal)

@[simp]
lemma allHorizonTheta_top : allHorizonTheta ⊤ = 1 := by
  simp [allHorizonTheta]

lemma allHorizonTheta_ofReal {r : ℝ} (hr : 0 ≤ r) :
    allHorizonTheta (ENNReal.ofReal r) = r / (1 + r) := by
  simp [allHorizonTheta, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- The all-horizon lower semicontinuous functional
`P(g) = sup_{u, v ∈ ℚ, 0 ≤ u < v < T(g)} (1 + u)² K_g(u) (θ(v) - θ(u))` in `ℝ≥0∞`
(`paper/generic-type-i.tex`, lines 524–527). -/
def allHorizonFunctional
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : ℝ≥0∞ :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ⨆ (u : ℚ) (_hu : 0 ≤ u) (v : ℚ) (_huv : u < v)
    (_hvT : ENNReal.ofReal (v : ℝ) < maximalTime g.toMetric),
    ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 * curvatureMax g.toMetric (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) - allHorizonTheta (ENNReal.ofReal (u : ℝ))))

/-- The closed sublevel set `D_m = {g ∈ Met(M) | P(g) ≤ m}` (`paper/generic-type-i.tex`,
line 532). -/
def allHorizonSublevel
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (m : ℕ) : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  {g | allHorizonFunctional M g ≤ (m : ℝ≥0∞)}

/-- The real-time supremum formula for the all-horizon functional (`paper/generic-type-i.tex`,
lines 532–536): `sup_{0 ≤ u < T(g)} (1 + u)² K_g(u) (θ(T(g)) - θ(u))`. -/
def allHorizonRealSup
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : ℝ≥0∞ :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ⨆ (u : ℝ) (_hu : 0 ≤ u) (_huT : ENNReal.ofReal u < maximalTime g.toMetric),
    ENNReal.ofReal ((1 + u) ^ 2 * curvatureMax g.toMetric u *
      (allHorizonTheta (maximalTime g.toMetric) - allHorizonTheta (ENNReal.ofReal u)))

/-- The open union of interiors `⋃_{m : ℕ} interior (D_m)` (`paper/generic-type-i.tex`,
lines 543–548 and 575–579): each point lies in an open neighborhood with a common curvature
constant `m` and continuous lifespan `T`. -/
def allHorizonOpenDenseUnion
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  ⋃ m : ℕ, interior (allHorizonSublevel M m)

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- The `all-horizon-category` statements in Section 3 (`paper/generic-type-i.tex`, lines
519–579):
1. `P` is lower semicontinuous on `Met(M)`, and each `D_m = {P ≤ m}` is closed in `Met(M)`.
2. Real-time supremum formula: `P(g) = allHorizonRealSup M g` for every `g`.
3. `{P = ∞} = {HasBryantBlowUp}` and is a `Gδ` set in `Met(M)`.
4. Meagreness of `{HasBryantBlowUp}` is equivalent to nowhere denseness, and to density of the
   open union `allHorizonOpenDenseUnion M = ⋃ m, interior (D_m)`.
5. On `D_m`, for every regular time `0 ≤ t < T(g)`,
   `K_g(t) ≤ m * (1 / (1 + t) + (T(g) - t)⁻¹)` with `(∞ - t)⁻¹ = 0`.
6. `T : D_m → (0, ∞]` is continuous in the relative topology on `D_m`. -/
def AllHorizonCategoryStatement : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  (LowerSemicontinuous (allHorizonFunctional M) ∧ ∀ m : ℕ, IsClosed (allHorizonSublevel M m)) ∧
  (∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
    allHorizonFunctional M g = allHorizonRealSup M g) ∧
  ({g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | allHorizonFunctional M g = ⊤} =
      {g | HasBryantBlowUp g.toMetric} ∧
    IsGδ {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | allHorizonFunctional M g = ⊤}) ∧
  ((IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} ↔
      IsNowhereDense {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric}) ∧
    IsOpen (allHorizonOpenDenseUnion M) ∧
    (IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M | HasBryantBlowUp g.toMetric} ↔
      Dense (allHorizonOpenDenseUnion M))) ∧
  (∀ (m : ℕ) (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M), g ∈ allHorizonSublevel M m →
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < maximalTime g.toMetric →
      curvatureMax g.toMetric t ≤ (m : ℝ) * (1 / (1 + t) +
        if maximalTime g.toMetric = ⊤ then 0 else 1 / ((maximalTime g.toMetric).toReal - t))) ∧
  (∀ m : ℕ, Continuous (fun g : allHorizonSublevel M m => maximalTime g.1.toMetric))

end Section03

end GenericTypeI
