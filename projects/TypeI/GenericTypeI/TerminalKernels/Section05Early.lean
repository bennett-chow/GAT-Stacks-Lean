module

public import GenericTypeI.Statements.Section05Early
public import GenericTypeI.Blackbox.Perelman
public import GenericTypeI.Blackbox.BamEntropy
public import DGExt.Analysis.Measure.GromovProkhorov.Basic
public import DGExt.Analysis.Measure.GromovProkhorov.Separates
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Metrizable.Basic

/-!
# Section 5 early proofs

This file records verified foundational material for the early results of Section 5 of
`paper/generic-type-i.tex`: `lem:br-terminal-measures`, `lem:weighted-slice-limits`,
`lem:br-entropy-tail` and `lem:br-entropy-tail-regular`.

The formal statements live in `GenericTypeI.Statements.Section05Early`.  The results below
establish the countable determining-family geometry used by the compactness proof and the
metrizability of its induced topology.  The four headline `Prop`s are not proved in this file;
the remaining analytic and compactness obligations are recorded in `the project notes`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

section Variables

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-! ## The countable determining family `s_n = T n/(n+1)` -/

/-- The determining slices `s_n = T n/(n+1)` are strictly increasing. -/
theorem terminalSliceSeq_strictMono (hT : 0 < T) :
    StrictMono (TerminalKernel.terminalSliceSeq T) := by
  intro m n hmn
  unfold TerminalKernel.terminalSliceSeq
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hdiv : (m : ℝ) / ((m : ℝ) + 1) < (n : ℝ) / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hm hn]
    nlinarith
  exact mul_lt_mul_of_pos_left hdiv hT

/-- The determining slices `s_n = T n/(n+1)` tend to the singular time `T`. -/
theorem terminalSliceSeq_tendsto :
    Tendsto (TerminalKernel.terminalSliceSeq T) atTop (𝓝 T) := by
  unfold TerminalKernel.terminalSliceSeq
  simpa only [mul_one] using
    (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).const_mul T

/-- Every determining slice lies in `[0,T)`. -/
theorem terminalSliceSeq_mem (hT : 0 < T) (n : ℕ) :
    TerminalKernel.terminalSliceSeq T n ∈ Set.Ico 0 T :=
  TerminalKernel.terminalSliceSeq_mem hT n

/-- Every past time `s < T` is eventually below the determining sequence. -/
theorem eventually_lt_terminalSliceSeq (_hT : 0 < T) {s : ℝ} (hs : s < T) :
    ∀ᶠ n : ℕ in atTop, s < TerminalKernel.terminalSliceSeq T n :=
  (tendsto_order.1 (terminalSliceSeq_tendsto (T := T))).1 s hs

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The all-slices topology is finer than the topology induced by the determining slices.  This
is the easy half of `TerminalKernel.topologyAgreesWithCountable`; the reverse inequality is the
substantive continuity statement for heat propagation to an arbitrary past slice. -/
theorem topology_le_countableTopology :
    TerminalKernel.topology (S := S) (K := K) ≤
      TerminalKernel.countableTopology (S := S) (K := K) := by
  rw [TerminalKernel.countableTopology, TerminalKernel.topology]
  exact (continuous_pi fun n =>
    (continuous_apply
      (⟨TerminalKernel.terminalSliceSeq T n, terminalSliceSeq_mem hT n⟩ :
        Set.Ico 0 T)).comp
        continuous_induced_dom).le_induced

/-! ## Injectivity of the countable slice family

Two terminal kernels that agree on every determining slice `s_n = T n/(n+1)` agree on every
slice in `[0,T)`: compatibility transports the value at `s_n` down to any `s < s_n`, and
`s_n -> T`.  This is the injectivity half of `TerminalKernel.topologyAgreesWithCountable`;
it does not use any compactness or backward-uniqueness input.
-/

omit [CompleteSpace E] [IsManifold I 1 M] in
theorem measureVal_eq_of_terminalSliceSeq_eq (hT : 0 < T) {z w : TerminalKernel S K}
    (h : ∀ n, z.measureVal (TerminalKernel.terminalSliceSeq T n) =
      w.measureVal (TerminalKernel.terminalSliceSeq T n))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    z.measureVal s = w.measureVal s := by
  have hev : ∀ᶠ n : ℕ in atTop, s < TerminalKernel.terminalSliceSeq T n :=
    (tendsto_order.1 (terminalSliceSeq_tendsto (T := T))).1 s hs.2
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hev
  have htn : s < TerminalKernel.terminalSliceSeq T n := hn n le_rfl
  have ht : TerminalKernel.terminalSliceSeq T n ∈ Set.Ico 0 T :=
    terminalSliceSeq_mem hT n
  have hzflow := IsConjHeatFlowOn.compatible_le (S := S) (K := K)
    (hμ := z.isConjHeatProbFlow) (s := TerminalKernel.terminalSliceSeq T n)
    (s' := s) ht hs htn.le
  have hwflow := IsConjHeatFlowOn.compatible_le (S := S) (K := K)
    (hμ := w.isConjHeatProbFlow) (s := TerminalKernel.terminalSliceSeq T n)
    (s' := s) ht hs htn.le
  simp only [dite_eq_left hs, dite_eq_left ht] at hzflow hwflow
  rw [TerminalKernel.measureVal_of_mem (z := z) hs,
    TerminalKernel.measureVal_of_mem (z := w) hs]
  apply Subtype.ext
  change (z.measure ⟨s, hs⟩ : Measure M) = (w.measure ⟨s, hs⟩ : Measure M)
  rw [hzflow, hwflow]
  congr 1
  have hn_eq : z.measureVal (TerminalKernel.terminalSliceSeq T n) =
      w.measureVal (TerminalKernel.terminalSliceSeq T n) := h n
  have hmeasure : (z.measureVal (TerminalKernel.terminalSliceSeq T n) : Measure M) =
      (w.measureVal (TerminalKernel.terminalSliceSeq T n) : Measure M) :=
    congrArg Subtype.val hn_eq
  rwa [TerminalKernel.measureVal_of_mem (z := z) ht,
    TerminalKernel.measureVal_of_mem (z := w) ht] at hmeasure

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Two terminal kernels agreeing on every determining slice are equal. -/
theorem ext_of_terminalSliceSeq (hT : 0 < T) {z w : TerminalKernel S K}
    (h : ∀ n, z.measureVal (TerminalKernel.terminalSliceSeq T n) =
      w.measureVal (TerminalKernel.terminalSliceSeq T n)) : z = w := by
  refine TerminalKernel.ext fun q => ?_
  have hq := measureVal_eq_of_terminalSliceSeq_eq (S := S) (K := K) (T := T) hT h q.2
  rw [← TerminalKernel.measureVal_of_mem (z := z) q.2,
    ← TerminalKernel.measureVal_of_mem (z := w) q.2]
  exact hq

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The evaluation map at the countable family `s_n = T n/(n+1)` is injective on terminal
kernels.  This is the injectivity used to transfer the compact-metrizable claim of
`lem:br-terminal-measures` from the countable product to the all-slices topology. -/
theorem injective_terminalSliceSeq_measure :
    Function.Injective (fun z : TerminalKernel S K => fun n : ℕ =>
      z.measure ⟨TerminalKernel.terminalSliceSeq T n, terminalSliceSeq_mem hT n⟩) := by
  intro z w h
  refine ext_of_terminalSliceSeq (T := T) (S := S) (K := K) hT ?_
  intro n
  have hn := congrFun h n
  simpa only [TerminalKernel.measureVal_of_mem (z := z) (terminalSliceSeq_mem hT n),
    TerminalKernel.measureVal_of_mem (z := w) (terminalSliceSeq_mem hT n)] using hn



section CountableMetrizable

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] in
/-- The probability measures on a compact Riemannian manifold are metrizable in the weak
topology.  The Riemannian metric supplies the separable metric structure. -/
theorem probabilityMeasureMetrizable (g : SmoothRiemannianMetric I M) :
    TopologicalSpace.MetrizableSpace (ProbabilityMeasure M) :=
  letI : MetricSpace M := inducedMetricSpace g
  haveI : TopologicalSpace.SeparableSpace M := inferInstance
  inferInstance

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The countable topology is metrizable: it is induced by an injective map into the countable
product of the metrizable spaces of probability measures on the compact manifold. -/
theorem metrizableSpace_countableTopology :
    @TopologicalSpace.MetrizableSpace (TerminalKernel S K)
      (TerminalKernel.countableTopology (S := S) (K := K)) :=
  let F : TerminalKernel S K → (ℕ → ProbabilityMeasure M) := fun z n =>
    z.measure ⟨TerminalKernel.terminalSliceSeq T n, terminalSliceSeq_mem hT n⟩
  let hF : Function.Injective F :=
    injective_terminalSliceSeq_measure (S := S) (K := K) (T := T) (hT := hT)
  letI : TopologicalSpace (TerminalKernel S K) :=
    TerminalKernel.countableTopology (S := S) (K := K)
  haveI : TopologicalSpace.MetrizableSpace (ProbabilityMeasure M) :=
    probabilityMeasureMetrizable (I := I) (M := M) (S.base.metric 0)
  haveI : TopologicalSpace.MetrizableSpace (ℕ → ProbabilityMeasure M) := inferInstance
  hF.isEmbedding_induced.metrizableSpace

end CountableMetrizable

end Variables

end GenericTypeI
