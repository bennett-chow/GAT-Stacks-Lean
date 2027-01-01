module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.FlowToBounds
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Maximal existence time and maximal Ricci flow metric

This file defines `maximalTime g0 : ℝ≥0∞` (the maximal smooth existence time `T(g) ∈ (0, ∞]`) and
`maximalFlowMetric g0 t` (the unique maximal Ricci flow metric for `0 ≤ t < T(g)`) on top of DG's
`FlowTo` API, formalizing `paper/generic-type-i.tex`, Section 1, lines 51–58.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

/-- The set of terminal times of Ricci flows starting at `g0`, i.e. the set of `T` for which a
`FlowTo g0 T` exists.  This is the set whose supremum is the maximal existence time. -/
def maximalTimeEnds (g0 : SmoothRiemannianMetric I M) : Set ℝ :=
  {T : ℝ | Nonempty (FlowTo (I := I) (M := M) g0 T)}

/-- The maximal smooth existence time `T(g0)` of the unnormalized Ricci flow with initial metric
`g0` (manuscript lines 51-58).  It is the supremum of the terminal times of all `FlowTo g0 T`, in
`ℝ≥0∞`; the value is `⊤` exactly when flows exist for arbitrarily large times.  We use `ℝ≥0∞`
(rather than `EReal`) because all terminal times are positive, so the supremum has a bottom and a
top and no negative values are involved. -/
def maximalTime (g0 : SmoothRiemannianMetric I M) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' maximalTimeEnds (I := I) (M := M) g0)

omit [SigmaCompactSpace M] in
/-- There is a positive short-time flow, so the maximal time is positive. -/
theorem maximalTime_pos (g0 : SmoothRiemannianMetric I M) :
    0 < maximalTime (I := I) (M := M) g0 := by
  rcases flow_to_seed (I := I) (M := M) g0 with ⟨T, hT⟩
  have hTpos : 0 < T := (Classical.choice hT).time_pos
  have hmem : ENNReal.ofReal T ∈ ENNReal.ofReal '' maximalTimeEnds (I := I) (M := M) g0 :=
    Set.mem_image_of_mem ENNReal.ofReal hT
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hTpos) (le_sSup hmem)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- If `t` is below the maximal time, some flow starting at `g0` exists beyond `t`. -/
theorem exists_flowTo_gt_of_lt_maximalTime (g0 : SmoothRiemannianMetric I M) {t : ℝ}
    (ht : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    ∃ T : ℝ, t < T ∧ Nonempty (FlowTo (I := I) (M := M) g0 T) := by
  rcases lt_sSup_iff.mp ht with ⟨y, hy, hty⟩
  rcases hy with ⟨T, hT, rfl⟩
  have hTpos : 0 < T := (Classical.choice hT).time_pos
  exact ⟨T, (ENNReal.ofReal_lt_ofReal_iff hTpos).mp hty, hT⟩

/-- A chosen terminal time of a flow starting at `g0` that lives beyond `t`. -/
noncomputable def flowEndAfter (g0 : SmoothRiemannianMetric I M) {t : ℝ}
    (h : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) : ℝ :=
  Classical.choose (exists_flowTo_gt_of_lt_maximalTime (I := I) (M := M) g0 h)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- The chosen `flowEndAfter` really lies beyond `t`. -/
theorem flowEndAfter_gt (g0 : SmoothRiemannianMetric I M) {t : ℝ}
    (h : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    t < flowEndAfter (I := I) (M := M) g0 h :=
  (Classical.choose_spec
    (exists_flowTo_gt_of_lt_maximalTime (I := I) (M := M) g0 h)).1

/-- A chosen flow starting at `g0` and living beyond `t`. -/
noncomputable def flowAfter (g0 : SmoothRiemannianMetric I M) {t : ℝ}
    (h : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    FlowTo (I := I) (M := M) g0 (flowEndAfter (I := I) (M := M) g0 h) :=
  Classical.choice
    (Classical.choose_spec
      (exists_flowTo_gt_of_lt_maximalTime (I := I) (M := M) g0 h)).2

/-- The metric at time `t` of the maximal Ricci flow with initial metric `g0`
(manuscript lines 51-58), for `0 ≤ t < maximalTime g0`.  Outside this range the definition
returns the junk value `g0` (this is
documented and is never used in a theorem without the range hypotheses).  The value is well
defined by forward uniqueness of Ricci flow (`flow_to_eq`). -/
noncomputable def maximalFlowMetric (g0 : SmoothRiemannianMetric I M) (t : ℝ) :
    SmoothRiemannianMetric I M :=
  if h : 0 ≤ t ∧ ENNReal.ofReal t < maximalTime (I := I) (M := M) g0 then
    (flowAfter (I := I) (M := M) g0 h.2).S.family.metric t
  else g0

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- The defining value of `maximalFlowMetric` on its domain. -/
theorem maximalFlowMetric_of_mem (g0 : SmoothRiemannianMetric I M) {t : ℝ}
    (h : 0 ≤ t ∧ ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    maximalFlowMetric (I := I) (M := M) g0 t =
      (flowAfter (I := I) (M := M) g0 h.2).S.family.metric t := by
  unfold maximalFlowMetric
  rw [dite_eq_left h]

omit [SigmaCompactSpace M] in
/-- On the domain `0 ≤ t < maximalTime g0`, the maximal-flow metric agrees with every flow
starting at `g0` that lives beyond `t`.  This is the uniqueness statement of the packet. -/
theorem maximalFlowMetric_eq_flow (g0 : SmoothRiemannianMetric I M) {T t : ℝ}
    (F : FlowTo (I := I) (M := M) g0 T) (ht0 : 0 ≤ t) (htT : t < T) :
    maximalFlowMetric (I := I) (M := M) g0 t = F.S.family.metric t := by
  have hmem : T ∈ maximalTimeEnds (I := I) (M := M) g0 := ⟨F⟩
  have hle : ENNReal.ofReal T ≤ maximalTime (I := I) (M := M) g0 :=
    le_sSup (Set.mem_image_of_mem ENNReal.ofReal hmem)
  have hltT : ENNReal.ofReal t < ENNReal.ofReal T :=
    (ENNReal.ofReal_lt_ofReal_iff F.time_pos).mpr htT
  have hlt : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0 :=
    lt_of_lt_of_le hltT hle
  rw [maximalFlowMetric_of_mem (I := I) (M := M) g0 ⟨ht0, hlt⟩]
  exact flow_to_eq (I := I) (M := M) (flowAfter (I := I) (M := M) g0 hlt) F ht0
    (flowEndAfter_gt (I := I) (M := M) g0 hlt) htT

omit [SigmaCompactSpace M] in
/-- The maximal-flow metric at time zero is the initial metric. -/
@[simp] theorem maximalFlowMetric_zero (g0 : SmoothRiemannianMetric I M) :
    maximalFlowMetric (I := I) (M := M) g0 0 = g0 := by
  rcases flow_to_seed (I := I) (M := M) g0 with ⟨T, hT⟩
  let F : FlowTo (I := I) (M := M) g0 T := Classical.choice hT
  rw [maximalFlowMetric_eq_flow (I := I) (M := M) g0 F le_rfl F.time_pos]
  exact F.start

/-- Restricting a flow to a shorter positive time interval. -/
def FlowTo.restrict {g0 : SmoothRiemannianMetric I M} {T T' : ℝ}
    (F : FlowTo (I := I) (M := M) g0 T') (hT : 0 < T) (hle : T ≤ T') :
    FlowTo (I := I) (M := M) g0 T where
  time_pos := hT
  S := { base := { metric := F.S.base.metric } }
  isSolution := by
    refine solutionOn_of_joint (I := I) (M := M) hT F.S.base.metric ?_ ?_
    · intro x0 i j
      exact (F.joint x0 i j).mono
        (Set.prod_mono (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩) (le_refl _))
    · intro t ht x v w
      exact F.pde t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩ x v w
  start := F.start
  joint := fun x0 i j =>
    (F.joint x0 i j).mono
      (Set.prod_mono (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩) (le_refl _))
  pde := fun t ht x v w => F.pde t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩ x v w

omit [SigmaCompactSpace M] in
/-- A flow that is maximal at its terminal time cannot be extended, so no flow starting at the
same metric can live longer than its terminal time. -/
theorem le_of_isMaximalAtTerminalTime {g0 : SmoothRiemannianMetric I M} {Tmax T : ℝ}
    (P : FlowTo (I := I) (M := M) g0 Tmax)
    (hmax : isMaximalAtTerminalTime (I := I) P.time_pos P.S)
    (Q : FlowTo (I := I) (M := M) g0 T) : T ≤ Tmax := by
  by_contra hle
  have hTmaxT : Tmax < T := lt_of_not_ge hle
  let eps : ℝ := T - Tmax
  have heps : 0 < eps := sub_pos.mpr hTmaxT
  have hsum : Tmax + eps = T := by
    dsimp [eps]
    ring
  have hwide : 0 < Tmax + eps := by
    rw [hsum]
    exact lt_trans P.time_pos hTmaxT
  let R : FlowTo (I := I) (M := M) g0 (Tmax + eps) :=
    Q.restrict hwide (by rw [hsum])
  have hagree : SolutionAgreesOn (I := I) P.S R.S (Set.Ico 0 Tmax) := by
    intro t ht
    have hmetric : P.S.family.metric t = R.S.family.metric t :=
      flow_to_eq (I := I) (M := M) P R ht.1 ht.2
        (by rw [hsum]; exact lt_of_lt_of_le ht.2 (le_of_lt hTmaxT))
    refine ⟨hmetric, ?_, ?_⟩
    · change P.S.family.connection t = R.S.family.connection t
      change leviCivitaConnection (I := I) (P.S.family.metric t) =
        leviCivitaConnection (I := I) (R.S.family.metric t)
      exact congrArg (fun g => leviCivitaConnection (I := I) g) hmetric
    · change metricRicci (I := I) (M := M) (P.S.family.metric t) =
        metricRicci (I := I) (M := M) (R.S.family.metric t)
      exact congrArg (fun g => metricRicci (I := I) (M := M) g) hmetric
  exact hmax ⟨eps, heps, hwide, R.S, R.isSolution, hagree⟩

omit [SigmaCompactSpace M] in
/-- The maximal time is exactly the terminal time of any flow that is maximal at its terminal
time. -/
theorem maximalTime_eq_ofReal_of_maximalFlow {g0 : SmoothRiemannianMetric I M} {Tmax : ℝ}
    (P : FlowTo (I := I) (M := M) g0 Tmax)
    (hmax : isMaximalAtTerminalTime (I := I) P.time_pos P.S) :
    maximalTime (I := I) (M := M) g0 = ENNReal.ofReal Tmax := by
  apply le_antisymm
  · rw [maximalTime, sSup_le_iff]
    intro y hy
    rcases hy with ⟨T, hT, rfl⟩
    have hTle : T ≤ Tmax :=
      le_of_isMaximalAtTerminalTime (I := I) P hmax (Classical.choice hT)
    exact ENNReal.ofReal_le_ofReal hTle
  · rw [maximalTime]
    exact le_sSup (Set.mem_image_of_mem ENNReal.ofReal ⟨P⟩)

omit [SigmaCompactSpace M] in
/-- If the maximal time is finite, there is a flow on `[0, maximalTime)` that is maximal at its
terminal time. -/
theorem exists_flowTo_at_maximalTime_of_lt_top (g0 : SmoothRiemannianMetric I M)
    (hfin : maximalTime (I := I) (M := M) g0 < ⊤) :
    ∃ P : FlowTo (I := I) (M := M) g0 ((maximalTime (I := I) (M := M) g0).toReal),
      isMaximalAtTerminalTime (I := I) P.time_pos P.S := by
  have hbdd : BddAbove (maximalTimeEnds (I := I) (M := M) g0) := by
    refine ⟨(maximalTime (I := I) (M := M) g0).toReal, ?_⟩
    intro T hT
    have hle : ENNReal.ofReal T ≤ maximalTime (I := I) (M := M) g0 :=
      le_sSup (Set.mem_image_of_mem ENNReal.ofReal hT)
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hfin)).mp hle
  obtain ⟨Tmax, P, hmax⟩ :=
    exists_maximal_flowTo_of_bddAbove (I := I) (M := M) g0 hbdd
  have hEq : maximalTime (I := I) (M := M) g0 = ENNReal.ofReal Tmax :=
    maximalTime_eq_ofReal_of_maximalFlow (I := I) P hmax
  have hto : (maximalTime (I := I) (M := M) g0).toReal = Tmax := by
    rw [hEq, ENNReal.toReal_ofReal (le_of_lt P.time_pos)]
  refine ⟨?_, ?_⟩
  · exact hto ▸ P
  · simpa using (hto ▸ hmax)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
/-- If the maximal time is infinite, a flow exists on every interval `[0, T)`. -/
theorem exists_flowTo_of_maximalTime_eq_top (g0 : SmoothRiemannianMetric I M)
    (htop : maximalTime (I := I) (M := M) g0 = ⊤) {T : ℝ} (hT : 0 < T) :
    Nonempty (FlowTo (I := I) (M := M) g0 T) := by
  have hlt : ENNReal.ofReal T < maximalTime (I := I) (M := M) g0 := by
    rw [htop]
    exact ENNReal.ofReal_lt_top
  obtain ⟨T', hT'T, hflow⟩ :=
    exists_flowTo_gt_of_lt_maximalTime (I := I) (M := M) g0 hlt
  exact ⟨(Classical.choice hflow).restrict hT (le_of_lt hT'T)⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
/-- The maximal time is infinite exactly when a flow exists on every `[0, T)` with `T > 0`. -/
theorem maximalTime_eq_top_iff (g0 : SmoothRiemannianMetric I M) :
    maximalTime (I := I) (M := M) g0 = ⊤ ↔
      ∀ T : ℝ, 0 < T → Nonempty (FlowTo (I := I) (M := M) g0 T) := by
  constructor
  · intro htop T hT
    exact exists_flowTo_of_maximalTime_eq_top (I := I) (M := M) g0 htop hT
  · intro hall
    rw [maximalTime, sSup_eq_top]
    intro b hb
    let T : ℝ := b.toReal + 1
    have hTpos : 0 < T := by positivity
    refine ⟨ENNReal.ofReal T, Set.mem_image_of_mem ENNReal.ofReal (hall T hTpos), ?_⟩
    rw [ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt hb)]
    dsimp [T]
    linarith

end DifferentialGeometry.RicciFlow
