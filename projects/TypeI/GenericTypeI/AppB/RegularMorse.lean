module

public import GenericTypeI.Statements.Appendices

/-!
# Appendix B: generic critical points of scalar curvature (`thm:regular-morse`)

This file audits and formalizes the statement and the proof skeleton of
`paper/generic-type-i.tex`, lines 27235--27392 (Theorem `thm:regular-morse`,
`ThmRegularMorseStatement` in `GenericTypeI/Statements/Appendices.lean`).

## Fidelity audit (three encoding problems; the third is only partly formalized)

1. **`IsBirthOrDeathAt` carries no birth/death content.**  In `Appendices.lean` the body is written
   as `∃ U ∈ 𝓝 x, ∃ ε, 0 < ε ∧ (A ∧ B) ∨ (C ∧ D)`.  Since `∧` binds tighter
   than `∨`, the positivity of `ε` scopes only over the first alternative.
   With `ε = 0` both time intervals are empty and the second alternative is
   automatic.  Hence `IsBirthOrDeathAt` is equivalent to mere degeneracy
   (`isBirthOrDeathAt_iff_isDegenerateScalarCriticalPointAt`), and the
   birth/death clause of `ThmRegularMorseStatement` is true for every metric
   (`isBirthOrDeathAt_of_mem_degenerateScalarSpacetime`).  The faithful repair
   is `IsBirthOrDeathAtFixed`, with `0 < ε` scoped over the whole disjunction.
2. **The `toReal` guard is empty for immortal flows.**  When
   `maximalTime g = ⊤`, the interval `(0, (maximalTime g).toReal)` is empty,
   so the "Morse off `E`" clause of `ThmRegularMorseStatement` is vacuous.
   The repaired guard `MorseTimeGuard T t := 0 < t ∧ ENNReal.ofReal t < T`
   agrees with the written one for finite `T`.
3. **Global `LocallyFiniteTimeSet` is stronger than the paper.**  The paper
   proves local finiteness only on the open flow interval `(0,T)`.  The
   statement layer demands it at the endpoints `0` and `T` as well.
   `LocallyFiniteOnFlow` is the faithful predicate; the model set
   `{1/(n+2)}` is locally finite on `(0,1)` but not at `0`
   (`locallyFiniteOnFlow_not_imp_locallyFiniteTimeSet`).

## What is proved here

* The audit lemmas above, including the formal counterexample separating the
  two local-finiteness predicates.
* The compactness core "a closed discrete subset of a compact set is finite"
  (`finite_of_isCompact_of_isClosed_of_nhds_singleton`), the exact step
  quoted at line 27299 of the manuscript.
* The finite-dimensional openness core: the Morse condition on a two-jet is
  open (`isOpen_morseJet`), and a continuous jet section over a compact space
  stays in it on an open set of parameters
  (`isOpen_setOf_forall_mem_open`, `isOpen_setOf_forall_morseJet`), including
  the `Met`-topology version `isOpen_setOf_isMorseScalarAt_of_jet` from a
  continuous scalar-jet model.
* The transverse-zero finiteness core
  (`finite_zeroSet_of_surjective_fderiv`): a `C¹` map whose differential is
  surjective at every zero has finite zero set on a compact set, by the
  inverse function theorem and the compactness lemma.
* The faithful repaired predicates `IsBirthOrDeathAtFixed` and
  `IsBirthOrDeathAtLocal`, with the proved implication `Local -> Fixed`, and
  the flow guard on every time quantifier.
* A conditional fixed headline `thmRegularMorseStatementFixed_of_density`,
  from two open-dense hypotheses: `FixedTimeMorseDensity` and
  `SlabClosedDiscreteDensity`.  The conclusion uses `LocallyFiniteOnFlow`,
  `MorseTimeGuard`, and the written `IsBirthOrDeathAt` clause, which is
  automatic for degenerate points.

The written `ThmRegularMorseStatement` is **not** claimed.  Its global
`LocallyFiniteTimeSet` needs endpoint finiteness at `0` and at a finite `T`,
which the compact-slab argument does not give; no genuine metric counterexample
is available either.

## What is not proved here

* `FixedTimeMorseDensity` and `SlabClosedDiscreteDensity` are the missing
  infinite-dimensional density/openness steps: the scalar two-jet section and
  its continuity on `Met`, the `MorseJet` bridge, the strata `W₁`/`W₂`/`W₃`,
  their codimensions, and the compact-slab transversality argument.
* The stronger local birth/death normal form (`F_zt ≠ 0`, `F_zzz ≠ 0`,
  two-versus-zero) is not proved.  The written birth/death clause is automatic,
  so it is **not** assumed in the conditional headline.
* The scalar two-jet construction and the endpoint clause of the written
  statement are not formalized.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Morse
open scoped Topology ENNReal Manifold ContDiff

universe u

/-! ## Fidelity audit of the statement layer -/

section Audit

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

omit [CompactSpace M] [ConnectedSpace M] in
/-- `IsMorseScalarAt g t` says that every critical point of `R(g(t))` is
nondegenerate; this is exactly the absence of a degenerate critical point at
time `t` (`Appendices.lean`, `IsMorseScalarAt` and
`IsDegenerateScalarCriticalPointAt`; manuscript line 27236). -/
theorem isMorseScalarAt_iff_not_exists_degenerate
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t : ℝ) :
    IsMorseScalarAt (M := M) g0 t ↔
      ¬ ∃ x : M, IsDegenerateScalarCriticalPointAt (M := M) g0 x t := by
  simp only [IsMorseScalarAt, IsDegenerateScalarCriticalPointAt, not_exists, not_and, not_not]

omit [CompactSpace M] [ConnectedSpace M] in
/-- The complement of `degenerateScalarTimes` is exactly the set of times at
which `R(g(t))` is Morse. -/
theorem not_mem_degenerateScalarTimes_iff
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t : ℝ) :
    t ∉ degenerateScalarTimes (M := M) g0 ↔ IsMorseScalarAt (M := M) g0 t := by
  rw [isMorseScalarAt_iff_not_exists_degenerate]
  rfl

omit [CompactSpace M] [ConnectedSpace M] in
/-- A birth or death is in particular a degenerate critical point
(`Appendices.lean`, `IsBirthOrDeathAt`; manuscript lines 27238--27239). -/
theorem isDegenerateScalarCriticalPointAt_of_isBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAt (M := M) g0 x t) :
    IsDegenerateScalarCriticalPointAt (M := M) g0 x t :=
  h.1

/-! ## Local finiteness: the global predicate and the paper's relative predicate -/

/-- Local finiteness of a set of times *inside the flow interval*: this is the
paper's assertion at line 27237, "except for a locally finite set of times",
read on `(0,T)` (the paper only ever states finiteness on compact subintervals
of `(0,T)`).

The statement layer uses the stronger global predicate `LocallyFiniteTimeSet`,
which also demands local finiteness at the endpoints `0` and `T`.  See
`locallyFiniteTimeSet_implies_locallyFiniteOnFlow` and the discussion in
`the project notes`. -/
def LocallyFiniteOnFlow (E : Set ℝ) (T : ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T →
    ∃ U : Set ℝ, U ∈ 𝓝 t ∧ (E ∩ U).Finite

/-- The global `LocallyFiniteTimeSet` implies local finiteness on the flow
interval. -/
theorem locallyFiniteTimeSet_implies_locallyFiniteOnFlow {E : Set ℝ} {T : ℝ≥0∞}
    (h : LocallyFiniteTimeSet E) : LocallyFiniteOnFlow E T :=
  fun t _ _ => h t

/-- A finite set of times is locally finite. -/
theorem locallyFiniteTimeSet_of_finite {E : Set ℝ} (h : E.Finite) :
    LocallyFiniteTimeSet E :=
  fun _ => ⟨univ, univ_mem, by simpa using h⟩

/-- Local finiteness is monotone. -/
theorem LocallyFiniteTimeSet.mono {E F : Set ℝ} (h : LocallyFiniteTimeSet E)
    (hEF : F ⊆ E) : LocallyFiniteTimeSet F := by
  intro t
  obtain ⟨U, hU, hfin⟩ := h t
  exact ⟨U, hU, hfin.subset (fun x hx => ⟨hEF hx.1, hx.2⟩)⟩

/-! ### The `toReal` endpoint defect

`maximalTime g` is an `ℝ≥0∞`.  The statement layer writes the Morse clause for
`t ∈ Set.Ioo 0 (maximalTime g.toMetric).toReal`.  When `maximalTime g = ⊤`
this interval is empty, so the clause says nothing, while `ENNReal.ofReal t ⊤`
is true for every `t`.  The paper's `(0,T)` is the whole half-line in that
case, so the encoding is strictly weaker than the manuscript for immortal
flows (for example flat metrics on the three-torus, whose scalar curvature is
constant and hence not Morse). -/

omit [CompactSpace M] [ConnectedSpace M] in
/-- When the maximal time is `⊤`, the interval `(0, (maximalTime g).toReal)` is
empty. -/
theorem Ioo_zero_maximalTime_toReal_eq_empty_of_eq_top
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (h : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 = ⊤) :
    Set.Ioo (0 : ℝ) (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal
      = ∅ := by
  simp [h]

omit [CompactSpace M] [ConnectedSpace M] in
/-- Consequently, for an immortal flow the first (Morse-off-`E`) clause of
`ThmRegularMorseStatement` has an unsatisfiable time guard and imposes no
condition at all. -/
theorem morseClauseGuard_vacuous_of_maximalTime_eq_top
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (h : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 = ⊤) :
    ¬ ∃ t : ℝ,
      ENNReal.ofReal t < maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 ∧
        t ∈ Set.Ioo (0 : ℝ)
          (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal := by
  simp [h]

/-- The repaired time guard: the time lies in
the open flow interval, expressed directly on `ℝ≥0∞` so that it is meaningful
when `maximalTime g = ⊤`. -/
def MorseTimeGuard (T : ℝ≥0∞) (t : ℝ) : Prop :=
  0 < t ∧ ENNReal.ofReal t < T

omit [ConnectedSpace M] in
/-- For a finite maximal time the repaired guard is exactly the statement
layer's `t ∈ (0, (maximalTime g).toReal)`. -/
theorem morseTimeGuard_iff_mem_Ioo_toReal
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {t : ℝ}
    (h : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 ≠ ⊤) :
    MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) t ↔
      t ∈ Set.Ioo (0 : ℝ)
        (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal := by
  have hq : 0 < (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal :=
    ENNReal.toReal_pos
      (ne_of_gt (maximalTime_pos (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0)) h
  constructor
  · rintro ⟨h0, ht⟩
    refine ⟨h0, ?_⟩
    rw [← ENNReal.ofReal_toReal h] at ht
    exact (ENNReal.ofReal_lt_ofReal_iff hq).1 ht
  · rintro ⟨h0, ht⟩
    refine ⟨h0, ?_⟩
    rw [← ENNReal.ofReal_toReal h]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).2 ht

/-! ## The degenerate time set and the compact-slab good condition -/

/-- The times in the maximal flow interval at which `R(g(t))` has at least one
degenerate critical point.  This is the exceptional set `E` of
`ThmRegularMorseStatement`, restricted to the flow interval (the unrestricted
`degenerateScalarTimes` also contains junk times outside the interval, where
`maximalFlowMetric` is the initial metric by definition). -/
def degenerateFlowTimes
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Set ℝ :=
  {t | 0 < t ∧
    ENNReal.ofReal t < maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 ∧
    ∃ x : M, IsDegenerateScalarCriticalPointAt (M := M) g0 x t}

/-! ## Encoding defect in `IsBirthOrDeathAt`: the positivity of `ε` is misplaced

In `Appendices.lean` the body of `IsBirthOrDeathAt` is written as

`∃ U ∈ 𝓝 x, ∃ ε, 0 < ε ∧ (A ∧ B) ∨ (C ∧ D)`.

Since `∧` binds tighter than `∨`, this parses as

`∃ U ∈ 𝓝 x, ∃ ε, (0 < ε ∧ A ∧ B) ∨ (C ∧ D)`:

the hypothesis `0 < ε` scopes only over the first (birth) alternative.  Taking
`ε = 0` makes both time intervals `Ioo (t-ε) t` and `Ioo t (t+ε)` empty, so the
second alternative holds vacuously.  Consequently the statement layer's
`IsBirthOrDeathAt` is *equivalent to mere degeneracy* and carries no birth/death
information.  `IsBirthOrDeathAtFixed` below scopes `0 < ε` over the whole
disjunction, which is the manuscript's claim. -/

omit [CompactSpace M] [ConnectedSpace M] in
/-- The statement layer's `IsBirthOrDeathAt` is equivalent to
`IsDegenerateScalarCriticalPointAt`: the `0 < ε` conjunct is scoped only over
the first disjunct, and the second disjunct is vacuous at `ε = 0`. -/
theorem isBirthOrDeathAt_iff_isDegenerateScalarCriticalPointAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) (t : ℝ) :
    IsBirthOrDeathAt (M := M) g0 x t ↔
      IsDegenerateScalarCriticalPointAt (M := M) g0 x t := by
  constructor
  · exact fun h => h.1
  · intro hdeg
    refine ⟨hdeg, univ, univ_mem, 0, ?_⟩
    right
    constructor <;> simp

omit [CompactSpace M] [ConnectedSpace M] in
/-- Consequently the birth/death clause of the statement layer is *true for
every metric*: membership in `degenerateScalarSpacetime` already gives
`IsBirthOrDeathAt` by the equivalence above.  This is the formal form of the
encoding defect: the clause carries no genericity content. -/
theorem isBirthOrDeathAt_of_mem_degenerateScalarSpacetime
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {a b : ℝ}
    {p : M × ℝ} (hp : p ∈ degenerateScalarSpacetime (M := M) g0 a b) :
    IsBirthOrDeathAt (M := M) g0 p.1 p.2 :=
  (isBirthOrDeathAt_iff_isDegenerateScalarCriticalPointAt (M := M) g0 p.1 p.2).2 hp.2

/-- Faithful repair of `IsBirthOrDeathAt`: `0 < ε` scopes over both
alternatives.  This is the manuscript's "on one side two nearby critical
points, on the other none" (lines 27238--27239 and 27311--27320). -/
def IsBirthOrDeathAtFixed
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) (t : ℝ) :
    Prop :=
  IsDegenerateScalarCriticalPointAt (M := M) g0 x t ∧
    ∃ U : Set M, U ∈ 𝓝 x ∧ ∃ ε : ℝ, 0 < ε ∧
      (((∀ s ∈ Set.Ioo (t - ε) t,
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 2) ∧
        (∀ s ∈ Set.Ioo t (t + ε),
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 0)) ∨
      ((∀ s ∈ Set.Ioo (t - ε) t,
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 0) ∧
        (∀ s ∈ Set.Ioo t (t + ε),
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 2)))

omit [CompactSpace M] [ConnectedSpace M] in
/-- The repaired predicate implies the statement layer's predicate. -/
theorem IsBirthOrDeathAtFixed.toIsBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAtFixed (M := M) g0 x t) :
    IsBirthOrDeathAt (M := M) g0 x t :=
  (isBirthOrDeathAt_iff_isDegenerateScalarCriticalPointAt (M := M) g0 x t).2 h.1

/-! ## A faithful "arbitrarily near `x`" reading of birth/death

`IsBirthOrDeathAt` asks for *one* neighbourhood `U` of `x` in which the counts
are `2` and `0`.  This does not force the two critical points to converge to
`x` as the time approaches `t`: a large `U` may contain a birth/death somewhere
else.  The manuscript's "nearby" is the stronger statement that the counts
occur in arbitrarily small neighbourhoods of `x`.  The predicate
`IsBirthOrDeathAtLocal` below records that stronger reading; it implies the
statement layer's predicate, so the theorem as written is weaker than the
manuscript's claim, not stronger. -/

/-- The faithful "arbitrarily near `x`" birth/death predicate: every
neighbourhood `V` of `x` contains a smaller neighbourhood `U` on which the
counts are `2` and `0`, with a single `ε > 0` valid for all times on each side.
The quantifier order is `V`, then `U`, then `ε`; this is the convergence
statement that the pair of critical points tends to `x` as `s -> t`. -/
def IsBirthOrDeathAtLocal
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) (t : ℝ) :
    Prop :=
  IsDegenerateScalarCriticalPointAt (M := M) g0 x t ∧
    ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∃ ε : ℝ, 0 < ε ∧
      (((∀ s ∈ Set.Ioo (t - ε) t,
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 2) ∧
        (∀ s ∈ Set.Ioo t (t + ε),
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 0)) ∨
      ((∀ s ∈ Set.Ioo (t - ε) t,
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 0) ∧
        (∀ s ∈ Set.Ioo t (t + ε),
          MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) s →
            CriticalPointCountNear (M := M) g0 U s 2)))

omit [CompactSpace M] [ConnectedSpace M] in
/-- The local reading implies the single-neighbourhood fixed reading: apply
the local condition to the whole manifold.  The same `U` and `ε` witness the
fixed predicate, because the local counts are uniform in `s` for each `U`. -/
theorem IsBirthOrDeathAtLocal.toIsBirthOrDeathAtFixed
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAtLocal (M := M) g0 x t) :
    IsBirthOrDeathAtFixed (M := M) g0 x t := by
  obtain ⟨hdeg, hV⟩ := h
  obtain ⟨U, hU, _hUV, ε, hε, hcase⟩ := hV univ univ_mem
  exact ⟨hdeg, U, hU, ε, hε, hcase⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- The local reading implies the statement layer's existential reading. -/
theorem IsBirthOrDeathAtLocal.toIsBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAtLocal (M := M) g0 x t) :
    IsBirthOrDeathAt (M := M) g0 x t :=
  (h.toIsBirthOrDeathAtFixed g0).toIsBirthOrDeathAt g0

omit [CompactSpace M] [ConnectedSpace M] in
/-- Given `ENNReal.ofReal b < maximalTime g0`, there is a rational `b' > b`
still below the maximal time.  This is the rational-slab approximation used in
the last paragraph of the manuscript's proof. -/
theorem exists_rat_gt_of_lt_maximalTime
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {b : ℝ}
    (hb : ENNReal.ofReal b <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) :
    ∃ b' : ℚ, b < (b' : ℝ) ∧
      ENNReal.ofReal (b' : ℝ) <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 := by
  by_cases hT : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 = ⊤
  · obtain ⟨b', hb'⟩ := exists_rat_gt b
    exact ⟨b', hb', by simp [hT]⟩
  · have hpos : 0 < maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 :=
      lt_of_le_of_lt (show (0 : ℝ≥0∞) ≤ _ from zero_le) hb
    have hq : 0 < (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal :=
      ENNReal.toReal_pos (ne_of_gt hpos) hT
    have hbT : b <
        (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal := by
      rw [← ENNReal.ofReal_toReal hT] at hb
      exact (ENNReal.ofReal_lt_ofReal_iff hq).1 hb
    obtain ⟨b', hbb', hb'T⟩ := exists_rat_btwn hbT
    exact ⟨b', hbb', by
      rw [← ENNReal.ofReal_toReal hT]
      exact (ENNReal.ofReal_lt_ofReal_iff hq).2 hb'T⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Conversely, being a degenerate flow time implies being a degenerate
critical time in the unrestricted sense. -/
theorem degenerateFlowTimes_subset_degenerateScalarTimes
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    degenerateFlowTimes (M := M) g0 ⊆ degenerateScalarTimes (M := M) g0 := by
  rintro t ⟨_ht0, _htT, x, hx⟩
  exact ⟨x, hx⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Off the degenerate flow times, `R(g(t))` is Morse. -/
theorem isMorseScalarAt_of_not_mem_degenerateFlowTimes
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {t : ℝ}
    (ht0 : 0 < t)
    (htT : ENNReal.ofReal t <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0)
    (ht : t ∉ degenerateFlowTimes (M := M) g0) :
    IsMorseScalarAt (M := M) g0 t := by
  rw [isMorseScalarAt_iff_not_exists_degenerate]
  intro hdeg
  exact ht ⟨ht0, htT, hdeg⟩



omit [ConnectedSpace M] in
/-- The written time guard implies the repaired guard. -/
theorem morseTimeGuard_of_mem_Ioo_toReal
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ)
      (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal) :
    MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) t := by
  by_cases hT : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 = ⊤
  · exact absurd ht (by simp [hT])
  · exact (morseTimeGuard_iff_mem_Ioo_toReal (M := M) g0 hT).2 ht

/-! ## Topological and counting cores -/

/-- A compact set, each of whose points is isolated in the set (there is a
neighbourhood meeting the set only at that point), is finite.  This is the
compactness step quoted at `paper/generic-type-i.tex`, line 27299: "The
degenerate critical points form a closed discrete subset of `M × [a,b]`, hence
there are finitely many." -/
theorem finite_of_isCompact_of_nhds_singleton {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsCompact S)
    (h : ∀ x ∈ S, ∃ U : Set α, U ∈ 𝓝 x ∧ S ∩ U ⊆ {x}) : S.Finite := by
  have h' : ∀ x : S, ∃ U : Set α, U ∈ 𝓝 (x : α) ∧ S ∩ U ⊆ {(x : α)} :=
    fun x => h x.1 x.2
  choose U hU hUsub using h'
  choose V hVU hVopen hxV using fun x : S => mem_nhds_iff.mp (hU x)
  have hcover : S ⊆ ⋃ x : S, V x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover V hVopen hcover
  refine Set.Finite.subset (t.finite_toSet.image Subtype.val) ?_
  intro y hy
  obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hyU : y ∈ U i := hVU i hiy
  have hsingle : y ∈ ({(i : α)} : Set α) := hUsub i ⟨hy, hyU⟩
  have hyi : y = (i : α) := by simpa using hsingle
  exact (Set.mem_image Subtype.val (t : Set S) y).mpr ⟨i, hi, hyi.symm⟩

/-- A closed subset of a compact set in which every point is isolated in the
subset is finite.  This is the exact form used in the proof of
`thm:regular-morse`. -/
theorem finite_of_isCompact_of_isClosed_of_nhds_singleton {α : Type*}
    [TopologicalSpace α] {K S : Set α} (hK : IsCompact K) (hSclosed : IsClosed S)
    (hSK : S ⊆ K)
    (h : ∀ x ∈ S, ∃ U : Set α, U ∈ 𝓝 x ∧ S ∩ U ⊆ {x}) : S.Finite :=
  finite_of_isCompact_of_nhds_singleton (hK.of_isClosed_subset hSclosed hSK) h

omit [CompactSpace M] [ConnectedSpace M] in
/-- Finiteness of the set of degenerate *times* on a slab follows from
finiteness of the degenerate spacetime set: the former is the projection of the
latter. -/
theorem finite_degenerateScalarTimes_of_slab
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {a b : ℝ}
    (h : (degenerateScalarSpacetime (M := M) g0 a b).Finite) :
    (degenerateScalarTimes (M := M) g0 ∩ Set.Icc a b).Finite := by
  refine Set.Finite.subset (h.image (fun p : M × ℝ => p.2)) ?_
  rintro t ⟨⟨x, hx⟩, ht⟩
  exact ⟨(x, t), ⟨ht, hx⟩, rfl⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- A nonzero critical-point count produces an actual critical point in the
neighbourhood. -/
theorem CriticalPointCountNear.exists_criticalPoint
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {U : Set M} {t : ℝ} {n : ℕ} (hn : 0 < n)
    (h : CriticalPointCountNear (M := M) g0 U t n) :
    ∃ x ∈ U, IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) y) x := by
  obtain ⟨xs, hxs, _hinj, _hcover⟩ := h
  exact ⟨xs ⟨0, hn⟩, (hxs _).1, (hxs _).2.2⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- `CriticalPointCountNear U t 2` gives exactly two distinct nondegenerate
critical points in `U`, and every critical point of `U` is one of them.  This
pins down the counting predicate used in `IsBirthOrDeathAt`. -/
theorem CriticalPointCountNear.two
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {U : Set M} {t : ℝ} (h : CriticalPointCountNear (M := M) g0 U t 2) :
    ∃ x y : M, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧
      IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun z => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) z) x ∧
      IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun z => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) z) y ∧
      ∀ z ∈ U, IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun w => scalarCurvatureAt (M := M) (maximalFlowMetric g0 t) w) z →
        z = x ∨ z = y := by
  obtain ⟨xs, hxs, hinj, hcover⟩ := h
  refine ⟨xs 0, xs 1, (hxs 0).1, (hxs 1).1, ?_, ?_, ?_, ?_⟩
  · intro h01
    have h01' : (0 : Fin 2) = 1 := hinj 0 1 h01
    exact absurd h01' (by decide)
  · exact (hxs 0).2.1 rfl
  · exact (hxs 1).2.1 rfl
  · intro z hz hzc
    obtain ⟨i, hi⟩ := hcover z hz hzc
    fin_cases i <;> simp_all

omit [CompactSpace M] [ConnectedSpace M] in
/-- A birth or death at `(x,t)` is incompatible with `R(g(t))` being Morse. -/
theorem not_isMorseScalarAt_of_isBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAt (M := M) g0 x t) :
    ¬ IsMorseScalarAt (M := M) g0 t := by
  rw [isMorseScalarAt_iff_not_exists_degenerate]
  exact fun hno => hno ⟨x, h.1⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- A birth or death at `(x,t)` puts `t` in the degenerate time set. -/
theorem mem_degenerateScalarTimes_of_isBirthOrDeathAt
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {x : M} {t : ℝ}
    (h : IsBirthOrDeathAt (M := M) g0 x t) :
    t ∈ degenerateScalarTimes (M := M) g0 :=
  ⟨x, h.1⟩



/-! ## The two local-finiteness predicates are not equivalent -/

/-! ## The abstract Baire-category step -/

/-- Countable intersections of residual sets are residual.  This is the
Baire-category step; it is stated
separately to record that no completeness argument is hidden. -/
theorem eventually_residual_countable_forall {α : Type*} [TopologicalSpace α]
    {ι : Type*} [Countable ι] {p : ι → α → Prop}
    (h : ∀ i, ∀ᶠ x in residual α, p i x) :
    ∀ᶠ x in residual α, ∀ i, p i x :=
  (eventually_countable_forall).2 h

end Audit

/-! ## A formal separation of the two local-finiteness predicates

The manuscript only proves local finiteness on the open flow interval `(0,T)`.
The statement layer's global `LocallyFiniteTimeSet` also demands it at the
endpoints.  The following model set, contained in `(0,1)`, is locally finite on
`(0,1)` but not at the endpoint `0`; this is a formal witness that the two
predicates are not equivalent and that `locallyFiniteTimeSet_implies_
locallyFiniteOnFlow` cannot be reversed. -/

/-- The set `{1/(n+2) : n : ℕ} ⊂ (0,1)`, accumulating at `0`. -/
def oneDivSuccSet : Set ℝ := Set.range (fun n : ℕ => (1 : ℝ) / (n + 2))

theorem oneDivSuccSet_subset_Ioo : oneDivSuccSet ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro x ⟨n, rfl⟩
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

theorem injective_oneDivSucc : Function.Injective (fun n : ℕ => (1 : ℝ) / (n + 2)) := by
  intro a b hab
  have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have h : (a : ℝ) + 2 = (b : ℝ) + 2 := by
    field_simp [ha.ne', hb.ne'] at hab
    linarith
  have h' : (a : ℝ) = (b : ℝ) := by linarith
  exact_mod_cast h'

theorem tendsto_oneDivSucc :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (Filter.tendsto_add_atTop_nat 1)
  have heq : (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) =
      fun n : ℕ => (1 : ℝ) / (n + 2) := by
    funext n
    push_cast
    ring_nf
  change Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) at h
  rwa [heq] at h

/-- `{1/(n+2)}` is locally finite on the flow interval `(0,1)`. -/
theorem locallyFiniteOnFlow_oneDivSuccSet : LocallyFiniteOnFlow oneDivSuccSet 1 := by
  intro t ht0 _ht1
  have ht2 : 0 < t / 2 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 2) < t / 2 :=
    tendsto_oneDivSucc.eventually (Iio_mem_nhds ht2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have htlt : t / 2 < t := by nlinarith
  refine ⟨Set.Ioi (t / 2), isOpen_Ioi.mem_nhds htlt, ?_⟩
  refine Set.Finite.subset ((Set.finite_Iio N).image (fun n : ℕ => (1 : ℝ) / (n + 2))) ?_
  rintro x ⟨⟨n, rfl⟩, hx⟩
  refine (Set.mem_image (fun n : ℕ => (1 : ℝ) / (n + 2)) (Set.Iio N)
    ((1 : ℝ) / (n + 2))).mpr ⟨n, ?_, rfl⟩
  by_contra h
  exact absurd hx (not_lt.mpr (le_of_lt (hN n (not_lt.mp h))))

/-- `{1/(n+2)}` is *not* globally locally finite: every neighbourhood of `0`
meets it infinitely often. -/
theorem not_locallyFiniteTimeSet_oneDivSuccSet : ¬ LocallyFiniteTimeSet oneDivSuccSet := by
  intro h
  obtain ⟨U, hU, hfin⟩ := h 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 2) ∈ U :=
    tendsto_oneDivSucc.eventually (mem_of_superset (Metric.ball_mem_nhds 0 hε) hball)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let g : ℕ → ℝ := fun k => (1 : ℝ) / ((k + N) + 2)
  have hinjg : Function.Injective g := by
    intro a b hab
    have h' : a + N = b + N :=
      injective_oneDivSucc (by simpa [g, Nat.cast_add, add_assoc] using hab)
    omega
  have hmem : ∀ k : ℕ, g k ∈ oneDivSuccSet ∩ U := by
    intro k
    refine ⟨⟨k + N, by simp [g]⟩, ?_⟩
    simpa [g, Nat.cast_add, add_assoc] using hN (k + N) (Nat.le_add_left N k)
  exact (Set.infinite_of_injective_forall_mem hinjg hmem) hfin

/-- The model counterexample packages the separation: local finiteness on
`(0,1)` does not imply global local finiteness. -/
theorem locallyFiniteOnFlow_not_imp_locallyFiniteTimeSet :
    ¬ (∀ E : Set ℝ, LocallyFiniteOnFlow E 1 → LocallyFiniteTimeSet E) := by
  intro h
  exact not_locallyFiniteTimeSet_oneDivSuccSet
    (h oneDivSuccSet locallyFiniteOnFlow_oneDivSuccSet)


/-! ## Finite-dimensional openness and transversality cores

These are the finite-dimensional cores of the manuscript's Appendix B proof:
openness of a section lying in the Morse set, and finiteness of a transverse
zero set of a map whose target dimension is at least the source dimension.
They are stated for an abstract continuous jet family and an abstract `C¹`
map; the geometric instantiation is the infinite-dimensional step. -/

section OpennessCore

/-- If a section `jet p : X → J` depends jointly continuously on `p` and `x`,
`X` is compact, and `U` is open in `J`, then the set of parameters whose whole
section lies in `U` is open. -/
theorem isOpen_setOf_forall_mem_open
    {P X J : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace J] {U : Set J} (hU : IsOpen U)
    {jet : P → X → J} (hcont : Continuous (Function.uncurry jet)) :
    IsOpen {p : P | ∀ x : X, jet p x ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h : ∀ x : X, ∀ᶠ q : P × X in 𝓝 (p, x), jet q.1 q.2 ∈ U := by
    intro x
    exact hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (hp x))
  have h' := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := p) (K := (Set.univ : Set X))
    (P := fun q x => jet q x ∈ U) (fun x _ => h x)
  filter_upwards [h'] with q hq x
  exact hq x (Set.mem_univ x)

/-- The scalar two-jet: value, differential and Hessian. -/
abbrev Jet2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))

/-- The Morse condition on a two-jet: either the differential is nonzero, or
the Hessian is injective.  This is exactly "every critical point is
nondegenerate". -/
def MorseJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Jet2 E) :=
  {q | q.2.1 ≠ 0 ∨ Function.Injective q.2.2}

/-- The Morse condition on a two-jet is open. -/
theorem isOpen_morseJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsOpen (MorseJet E) := by
  change IsOpen ({q : Jet2 E | q.2.1 ≠ 0} ∪ {q : Jet2 E | Function.Injective q.2.2})
  have h1 : IsOpen {q : Jet2 E | q.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have h2 : IsOpen {q : Jet2 E | Function.Injective q.2.2} :=
    ContinuousLinearMap.isOpen_injective.preimage (continuous_snd.comp continuous_snd)
  exact h1.union h2

/-- Openness of the Morse condition for a continuous jet family over a compact
space. -/
theorem isOpen_setOf_forall_morseJet
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {jet : P → X → Jet2 E} (hcont : Continuous (Function.uncurry jet)) :
    IsOpen {p : P | ∀ x : X, jet p x ∈ MorseJet E} :=
  isOpen_setOf_forall_mem_open (isOpen_morseJet) hcont

end OpennessCore

section TransverseZeroCore

/-- A transverse zero set of a `C¹` map `f : E → F` with
`dim E ≤ dim F` is finite on a compact set.  If `dim F > dim E`, a surjective
differential is impossible and the zero set is empty; if the dimensions agree,
the inverse function theorem makes `f` a local homeomorphism at every zero, so
the zero set is closed and discrete, hence finite on a compact set. -/
theorem finite_zeroSet_of_surjective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {K : Set E} (hK : IsCompact K) (hf : ContDiff ℝ 1 f)
    (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    (htrans : ∀ x ∈ K, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    (f ⁻¹' {0} ∩ K).Finite := by
  by_cases hlt : Module.finrank ℝ E < Module.finrank ℝ F
  · have hempty : f ⁻¹' {0} ∩ K = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨x, hx0, hxK⟩
      have hsurj := htrans x hxK hx0
      have hle : Module.finrank ℝ F ≤ Module.finrank ℝ E :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      omega
    rw [hempty]
    exact Set.finite_empty
  · have heq : Module.finrank ℝ E = Module.finrank ℝ F :=
      le_antisymm hdim (not_lt.mp hlt)
    have hlocal : ∀ x ∈ f ⁻¹' {0} ∩ K,
        ∃ U : Set E, U ∈ 𝓝 x ∧ (f ⁻¹' {0} ∩ K) ∩ U ⊆ {x} := by
      rintro x ⟨hx0, hxK⟩
      have hsurj := htrans x hxK hx0
      have hbij : Function.Bijective (fderiv ℝ f x) :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩
      let T : E ≃L[ℝ] F :=
        (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv
      have hderiv : HasFDerivAt f (T : E →L[ℝ] F) x := by
        have hdiff : DifferentiableAt ℝ f x :=
          (hf.contDiffAt (x := x)).differentiableAt (by norm_num)
        have h : HasFDerivAt f (fderiv ℝ f x) x := hdiff.hasFDerivAt
        convert h using 1
        rfl
      let e := (hf.contDiffAt (x := x)).toOpenPartialHomeomorph f hderiv (by norm_num)
      have hxsrc : x ∈ e.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source (hf.contDiffAt (x := x)) hderiv
          (by norm_num)
      refine ⟨e.source, e.open_source.mem_nhds hxsrc, ?_⟩
      rintro y ⟨⟨hy0, hyK⟩, hye⟩
      have hyx : e y = e x := by
        have hy : e y = f y := rfl
        have hx : e x = f x := rfl
        rw [hy, hx, hy0, hx0]
      exact e.injOn hye hxsrc hyx
    have hZclosed : IsClosed (f ⁻¹' {0} ∩ K) :=
      (isClosed_singleton.preimage hf.continuous).inter hK.isClosed
    have hZcomp : IsCompact (f ⁻¹' {0} ∩ K) :=
      hK.of_isClosed_subset hZclosed Set.inter_subset_right
    exact finite_of_isCompact_of_nhds_singleton hZcomp hlocal

end TransverseZeroCore


section MetOpenness

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- **Openness of the Morse metric set in the `Met` topology**, from a
continuous scalar two-jet model and the identification of its Morse condition
with `IsMorseScalarAt`.  The continuity of the jet map and the identification
are the two analytic inputs; the openness itself is proved by the compactness
argument `isOpen_setOf_forall_morseJet`. -/
theorem isOpen_setOf_isMorseScalarAt_of_jet
    (q : ℝ) (jet : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M → M →
      Jet2 (EuclideanSpace ℝ (Fin 3)))
    (hcont : Continuous (Function.uncurry jet))
    (hbridge : ∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
      IsMorseScalarAt (M := M) g.toMetric q ↔
        ∀ x : M, jet g x ∈ MorseJet (EuclideanSpace ℝ (Fin 3))) :
    IsOpen {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      IsMorseScalarAt (M := M) g.toMetric q} := by
  have h := isOpen_setOf_forall_morseJet (E := EuclideanSpace ℝ (Fin 3)) hcont
  convert h using 1
  ext g
  exact hbridge g

end MetOpenness


/-! ## Conditional fixed statement from density/openness hypotheses

The following is the non-circular conditional assembly.  The two `Prop`s are
open-dense statements, not residual conclusions:

* `FixedTimeMorseOpenDense q`: an open dense set of metrics has `R(g(q))` Morse.
* `SlabClosedDiscreteOpenDense a b`: an open dense set of metrics has a closed,
  discrete degenerate spacetime set on `[a,b]`.

The first is the fixed-time openness/density step; the second is the compact-slab
transversality/discreteness step.  The written birth/death clause is the
automatic `IsBirthOrDeathAt` and is not assumed; the stronger local normal form
is not part of this assembly.
-/

section DensityAssembly

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- An open dense set of metrics at which `R(g(q))` is Morse. -/
def FixedTimeMorseOpenDense (q : ℝ) : Prop :=
  ∃ O : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
    IsOpen O ∧ Dense O ∧
      O ⊆ {g | ENNReal.ofReal q <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric} ∧
      ∀ g ∈ O, IsMorseScalarAt (M := M) g.toMetric q

/-- An open dense set of metrics whose degenerate spacetime set on `[a,b]` is
closed and discrete. -/
def SlabClosedDiscreteOpenDense (a b : ℝ) : Prop :=
  ∃ O : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
    IsOpen O ∧ Dense O ∧
      O ⊆ {g | ENNReal.ofReal b <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric} ∧
      ∀ g ∈ O,
      IsClosed (degenerateScalarSpacetime (M := M) g.toMetric a b) ∧
        ∀ p ∈ degenerateScalarSpacetime (M := M) g.toMetric a b,
          ∃ U : Set (M × ℝ), U ∈ 𝓝 p ∧
            (degenerateScalarSpacetime (M := M) g.toMetric a b ∩ U) ⊆ {p}

omit [ConnectedSpace M] in
/-- Closed and discrete implies finite on a compact slab. -/
theorem finite_degenerateScalarSpacetime_of_closed_discrete
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) {a b : ℝ}
    (hclosed : IsClosed (degenerateScalarSpacetime (M := M) g0 a b))
    (hdiscrete : ∀ p ∈ degenerateScalarSpacetime (M := M) g0 a b,
      ∃ U : Set (M × ℝ), U ∈ 𝓝 p ∧
        (degenerateScalarSpacetime (M := M) g0 a b ∩ U) ⊆ {p}) :
    (degenerateScalarSpacetime (M := M) g0 a b).Finite := by
  have hK : IsCompact (Set.univ ×ˢ Set.Icc a b : Set (M × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  have hsub : degenerateScalarSpacetime (M := M) g0 a b ⊆
      Set.univ ×ˢ Set.Icc a b := fun p hp => ⟨Set.mem_univ _, hp.1⟩
  exact finite_of_isCompact_of_nhds_singleton
    (hK.of_isClosed_subset hclosed hsub) hdiscrete

omit [CompactSpace M] [ConnectedSpace M] in
/-- Arbitrary compact-slab finiteness from rational-slab finiteness. -/
theorem finite_degenerateScalarSpacetime_of_ratFin
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hfin : ∀ (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < (b : ℝ) →
      ENNReal.ofReal (b : ℝ) <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 →
      (degenerateScalarSpacetime (M := M) g0 (a : ℝ) (b : ℝ)).Finite)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ENNReal.ofReal b <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) :
    (degenerateScalarSpacetime (M := M) g0 a b).Finite := by
  obtain ⟨a', ha'0, ha'a⟩ := exists_rat_btwn ha
  obtain ⟨b', hbb', hb'T⟩ := exists_rat_gt_of_lt_maximalTime (M := M) g0 hb
  have ha'b' : (a' : ℝ) < (b' : ℝ) := lt_trans ha'a (lt_trans hab hbb')
  refine Set.Finite.subset (hfin a' b' ha'0 ha'b' hb'T) ?_
  intro p hp
  exact ⟨⟨le_trans ha'a.le hp.1.1, le_trans hp.1.2 hbb'.le⟩, hp.2⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Arbitrary compact-slab birth/death from rational-slab birth/death. -/
theorem isBirthOrDeathAtLocal_of_ratLocal
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hbd : ∀ (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < (b : ℝ) →
      ENNReal.ofReal (b : ℝ) <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 →
      ∀ p ∈ degenerateScalarSpacetime (M := M) g0 (a : ℝ) (b : ℝ),
        IsBirthOrDeathAtLocal (M := M) g0 p.1 p.2)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ENNReal.ofReal b <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0)
    {p : M × ℝ} (hp : p ∈ degenerateScalarSpacetime (M := M) g0 a b) :
    IsBirthOrDeathAtLocal (M := M) g0 p.1 p.2 := by
  obtain ⟨a', ha'0, ha'a⟩ := exists_rat_btwn ha
  obtain ⟨b', hbb', hb'T⟩ := exists_rat_gt_of_lt_maximalTime (M := M) g0 hb
  have ha'b' : (a' : ℝ) < (b' : ℝ) := lt_trans ha'a (lt_trans hab hbb')
  exact hbd a' b' ha'0 ha'b' hb'T p
    ⟨⟨le_trans ha'a.le hp.1.1, le_trans hp.1.2 hbb'.le⟩, hp.2⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Local finiteness on the flow interval from rational-slab finiteness. -/
theorem locallyFiniteOnFlow_degenerateFlowTimes_of_ratFin
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hfin : ∀ (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < (b : ℝ) →
      ENNReal.ofReal (b : ℝ) <
        maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 →
      (degenerateScalarSpacetime (M := M) g0 (a : ℝ) (b : ℝ)).Finite) :
    LocallyFiniteOnFlow (degenerateFlowTimes (M := M) g0)
      (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0) := by
  intro t ht0 htT
  obtain ⟨a, ha0, hat⟩ := exists_rat_btwn ht0
  obtain ⟨b, htb, hbT⟩ := exists_rat_gt_of_lt_maximalTime (M := M) g0 htT
  have hab : (a : ℝ) < (b : ℝ) := lt_trans hat htb
  refine ⟨Set.Ioo (a : ℝ) (b : ℝ), isOpen_Ioo.mem_nhds ⟨hat, htb⟩, ?_⟩
  refine Set.Finite.subset
    (Set.Finite.image (fun p : M × ℝ => p.2) (hfin a b ha0 hab hbT)) ?_
  rintro s ⟨⟨hs0, _hsT, x, hx⟩, hsat⟩
  exact ⟨(x, s), ⟨⟨le_of_lt hsat.1, le_of_lt hsat.2⟩, hx⟩, rfl⟩

/-- The four non-locality conclusions of the fixed statement. -/
def GoodConjunctsFixed (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (D E : Set ℝ) : Prop :=
  (∀ t : ℝ, 0 < t →
    MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      g.toMetric) t → t ∉ E → IsMorseScalarAt (M := M) g.toMetric t) ∧
  (∀ t ∈ D, 0 < t →
    MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      g.toMetric) t → IsMorseScalarAt (M := M) g.toMetric t) ∧
  (∀ a b : ℝ, 0 < a → a < b →
    ENNReal.ofReal b <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric →
    (degenerateScalarSpacetime (M := M) g.toMetric a b).Finite) ∧
  (∀ a b : ℝ, 0 < a → a < b →
    ENNReal.ofReal b <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric →
    ∀ p ∈ degenerateScalarSpacetime (M := M) g.toMetric a b,
      IsBirthOrDeathAt (M := M) g.toMetric p.1 p.2)

/-- The fixed statement: local finiteness on the flow interval,
`MorseTimeGuard`, and the written `IsBirthOrDeathAt` clause (automatic for
degenerate points).  The stronger `IsBirthOrDeathAtLocal` is not used. -/
def ThmRegularMorseStatementFixed : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (D : Set ℝ), D.Countable →
    ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      ∃ E : Set ℝ,
        LocallyFiniteOnFlow E
          (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric) ∧
        GoodConjunctsFixed (M := M) g D E



omit [ConnectedSpace M] in
/-- Pointwise conditional fixed statement for a fixed manifold. -/
theorem fixedAt_of_density
    (hfix : ∀ q : ℝ, 0 < q → FixedTimeMorseOpenDense (M := M) q)
    (hslab : ∀ a b : ℝ, 0 < a → a < b →
      SlabClosedDiscreteOpenDense (M := M) a b)
    (D : Set ℝ) (hD : D.Countable) :
    ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      ∃ E : Set ℝ,
        LocallyFiniteOnFlow E
          (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric) ∧
        GoodConjunctsFixed (M := M) g D E := by
  have hDtime : ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      ∀ q ∈ D, 0 < q →
        MorseTimeGuard (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := M) g.toMetric) q →
        IsMorseScalarAt (M := M) g.toMetric q := by
    rw [eventually_countable_ball hD]
    intro q _hq
    by_cases hq0 : 0 < q
    · obtain ⟨O, hO, hd, _hsub, hprop⟩ := hfix q hq0
      filter_upwards [residual_of_dense_open hO hd] with g hg
      intro _ ht
      exact hprop g hg
    · exact Eventually.of_forall (fun g h => absurd h hq0)
  have hslabEv : ∀ᶠ g in residual (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      ∀ p : ℚ × ℚ, 0 < (p.1 : ℝ) → (p.1 : ℝ) < (p.2 : ℝ) →
        ENNReal.ofReal (p.2 : ℝ) <
          maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric →
        (degenerateScalarSpacetime (M := M) g.toMetric (p.1 : ℝ) (p.2 : ℝ)).Finite := by
    rw [eventually_countable_forall]
    intro p
    by_cases h0 : 0 < (p.1 : ℝ)
    · by_cases hlt : (p.1 : ℝ) < (p.2 : ℝ)
      · obtain ⟨O1, hO1, hd1, _hsub1, hprop1⟩ := hslab (p.1 : ℝ) (p.2 : ℝ) h0 hlt
        filter_upwards [residual_of_dense_open hO1 hd1] with g hg1
        intro _ _ hb
        exact finite_degenerateScalarSpacetime_of_closed_discrete (M := M)
          g.toMetric (hprop1 g hg1).1 (hprop1 g hg1).2
      · exact Eventually.of_forall (fun g _ hlt' _ => absurd hlt' hlt)
    · exact Eventually.of_forall (fun g h0' _ _ => absurd h0' h0)
  filter_upwards [hDtime, hslabEv] with g hDg hslabg
  refine ⟨degenerateFlowTimes (M := M) g.toMetric, ?_, ?_, ?_, ?_, ?_⟩
  · exact locallyFiniteOnFlow_degenerateFlowTimes_of_ratFin (M := M) g.toMetric
      (fun a b ha hb hbT => hslabg (a, b) ha hb hbT)
  · intro t ht0 htT htE
    exact isMorseScalarAt_of_not_mem_degenerateFlowTimes (M := M) g.toMetric ht0 htT.2 htE
  · intro t htD ht0 htT
    exact hDg t htD ht0 htT
  · intro a b ha hab hb
    exact finite_degenerateScalarSpacetime_of_ratFin (M := M) g.toMetric
      (fun a' b' ha' hb' hbT => hslabg (a', b') ha' hb' hbT) ha hab hb
  · intro a b ha hab hb p hp
    exact isBirthOrDeathAt_of_mem_degenerateScalarSpacetime (M := M) g.toMetric hp

end DensityAssembly

/-- Global fixed-time Morse open-dense hypothesis. -/
def FixedTimeMorseDensity : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M],
    ∀ q : ℝ, 0 < q → FixedTimeMorseOpenDense (M := M) q

/-- Global compact-slab closed/discrete open-dense hypothesis. -/
def SlabClosedDiscreteDensity : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M],
    ∀ a b : ℝ, 0 < a → a < b → SlabClosedDiscreteOpenDense (M := M) a b

/-- **Conditional fixed statement.**  From the two global open-dense
hypotheses, the fixed statement follows by the countable Baire intersection,
rational-slab approximation, and compactness. -/
theorem thmRegularMorseStatementFixed_of_density
    (hfix : FixedTimeMorseDensity.{u})
    (hslab : SlabClosedDiscreteDensity.{u}) :
    ThmRegularMorseStatementFixed.{u} := by
  intro M _ _ _ _ _ _ _ D hD
  exact fixedAt_of_density (M := M) (hfix M) (hslab M) D hD

end GenericTypeI
