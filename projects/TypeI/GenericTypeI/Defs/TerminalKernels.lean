module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Analysis.Measure.Wasserstein.Variance
public import DGExt.Analysis.Measure.GromovProkhorov.Defs
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order
public import Mathlib.Order.Filter.Finite
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Terminal conjugate heat kernels, the topology at the first singular time, and entropy data

This file formalizes the manuscript-specific objects of Section 5 of
`paper/generic-type-i.tex` (Bryant blow-ups at the first singular time):

* `H3Const = π² + 4` (line 664);
* the set `M_T` of terminal kernels as compatible families of conjugate heat probability
  measures with the variance bound `Var_{g(s)}(ν_s) ≤ H_3 (T - s)` (Lemma
  `lem:br-terminal-measures`, lines 667--674, and the Definition "Topology at the first
  singular time", lines 698--711);
* the weak topology on each fixed past slice (lines 672--673);
* the disjoint union `𝒦 = (M × [0,T)) ⊔ M_T` with its neighbourhood basis (lines 698--711),
  together with the sequential characterization of convergence to a terminal point
  (lines 708--710);
* the terminal potential, the pointed Nash entropy `N_z(τ) = ∫ f dν_{T-τ} - 3/2`
  (line 1062), the cylindrical entropy constant `Θ_o = log 2 - 1` (line 1305), the
  entropy deficit `D_z(s) = Θ_z - W_z(e^{-s})` and the squared soliton defect
  `I_z(s) = ∫ |g_s/2 - Ric(g_s) - ∇² f_s|² dν_s` in remaining-time units
  (lines 195--198 and 28594--28595).

All distances and variances on a time slice `s` use DG's Riemannian distance
`DifferentialGeometry.riemannianEDistOf (S.base.metric s)` through
`DifferentialGeometry.inducedMetricSpace`, not an unrelated metric on `M`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 5, lines 659--714, 937--996, 1060--1245,
  and the notation table at lines 28594--28595.
* R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
  arXiv:2008.07093v3, §2.3--§2.4 and §3 (variance).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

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

/-- The manuscript's constant `H_3 = π² + 4` (line 664), used in the terminal variance bound
`Var_{g(s)}(ν_s) ≤ H_3 (T - s)` and in the definition of an `H_3`-center. -/
def H3Const : ℝ := Real.pi ^ 2 + 4

/-- `H_3 = π² + 4` is positive. -/
theorem H3Const_pos : 0 < H3Const := by
  unfold H3Const
  positivity


section SmoothConvergence

universe v vE vH

variable {E' : Type vE} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable [FiniteDimensional ℝ E']
variable {H' : Type vH} [TopologicalSpace H']
variable {I' : ModelWithCorners ℝ E' H'}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- One-sided/local `C^∞` convergence of a sequence of real functions on a manifold `N` on a set
`U`.  For every `x ∈ U` and every ambient compact neighbourhood `K` of the chart image of `x`,
the coordinate functions converge in `C^∞` on `K ∩ chart(U)`.  Taking the intersection with
`chart(U)` (rather than requiring `K ⊆ U`) is essential when `U` has a boundary, e.g. at time
`0` in `[0,T) × M`: an ambient compact neighbourhood of a boundary point always contains
points outside `[0,T)`, but its intersection with the chart image of `[0,T) × M` is one-sided.
This is the local formulation of "densities converge in `C^∞` on `M` times each compact
subinterval of `[0,T)`" used in Lemma `lem:br-terminal-measures` (lines 667--671); taking
`N = ℝ × M` gives the joint statement on the spacetime slab `[0,T) × M`. -/
noncomputable def SmoothConvergesOn
    (U : Set N) (f : ℕ → N → ℝ) (flim : N → ℝ) : Prop :=
  ∀ x ∈ U, ∀ K : Set E', IsCompact K → K ⊆ (extChartAt I' x).target →
    extChartAt I' x x ∈ interior K →
    DifferentialGeometry.CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (K ∩ (extChartAt I' x) '' U)
      (fun i z => f i ((extChartAt I' x).symm z))
      (fun z => flim ((extChartAt I' x).symm z))


end SmoothConvergence


/-- The ambient setting of Section 5: `S` is a Ricci flow on the closed interval `[0,T)` and
`K` is its smooth, strictly positive heat kernel of unit mass.  This bundles the standard
hypotheses used in Lemma `lem:br-terminal-measures` and in the entropy-tail estimates (lines
659--664 and 678--695); it is a hypothesis, not a definitional shortcut. -/
def IsClosedRicciFlowHeatKernel {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  BoundarylessManifold I M ∧
    IsSolutionOn (I := I) S ∧
    IsHeatKernel (I := I) S K ∧
    IsHeatKernelSmooth (I := I) (RealTimeInterval.closedOpen 0 T hT) K ∧
    IsHeatKernelPositive (RealTimeInterval.closedOpen 0 T hT) K ∧
    IsHeatKernelUnitMass (I := I) S K ∧
    IsHeatKernelSemigroup (I := I) S K


/-- A terminal kernel of a Ricci flow `S` on `[0,T)` with heat kernel `K`, i.e. the set `M_T` of
Lemma `lem:br-terminal-measures` (lines 667--674 and 699): a family `(ν_s)_{s ∈ [0,T)}` of Borel
probability measures which is compatible under conjugate heat propagation `P^*` and satisfies
`Var_{g(s)}(ν_s) ≤ H_3 (T - s)` for all `s ∈ [0,T)`, where the variance is computed with the
Riemannian distance of `S.base.metric s`.

The topology on this type is `TerminalKernel.topology` below (induced by all fixed past slices,
lines 672--673).  Smoothness and positivity of the densities are *not* part of this structure:
they are conclusions of Lemma `lem:br-terminal-measures` and are recorded as the predicate
`HasSmoothDensityAt` for the later entropy statements. -/
structure TerminalKernel {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Type u where
  /-- The conjugate heat probability `ν_s` on each slice `s ∈ [0,T)`. -/
  measure : Set.Ico 0 T → ProbabilityMeasure M
  /-- Compatibility under `P^*` on `[0,T)`. -/
  isConjHeatProbFlow : IsConjHeatProbFlowOn S K (Set.Ico 0 T)
    (fun s => if hs : s ∈ Set.Ico 0 T then measure ⟨s, hs⟩ else measure ⟨0, ⟨le_rfl, hT⟩⟩)
  /-- The variance bound `Var_{g(s)}(ν_s) ≤ H_3 (T - s)`. -/
  variance_bound : ∀ s : Set.Ico 0 T,
    letI : MetricSpace M := inducedMetricSpace (S.base.metric s.1)
    varianceSelf (measure s) ≤ ENNReal.ofReal (H3Const * (T - s.1))

namespace TerminalKernel

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Extensionality for `TerminalKernel`: two terminal kernels are equal iff their slice measures
agree on every slice `s ∈ [0,T)`. -/
@[ext]
theorem ext {z₁ z₂ : TerminalKernel S K}
    (h : ∀ s : Set.Ico 0 T, z₁.measure s = z₂.measure s) : z₁ = z₂ := by
  cases z₁
  cases z₂
  congr
  funext s
  exact h s

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The slice-family map `z ↦ z.measure` is injective. -/
theorem measure_injective :
    Function.Injective (fun z : TerminalKernel S K => z.measure) := by
  intro z₁ z₂ h
  exact ext (fun s => congrFun h s)

/-- Totalized slice evaluator: returns `z.measure ⟨s, hs⟩` for `s ∈ [0,T)` and the `s = 0` slice
outside `[0,T)`. Only values for `s ∈ [0,T)` are mathematically meaningful. -/
def measureVal (z : TerminalKernel S K) (s : ℝ) : ProbabilityMeasure M :=
  if hs : s ∈ Set.Ico 0 T then z.measure ⟨s, hs⟩ else z.measure ⟨0, ⟨le_rfl, hT⟩⟩

omit [CompleteSpace E] [IsManifold I 1 M] in
@[simp]
theorem measureVal_of_mem (z : TerminalKernel S K) {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    z.measureVal s = z.measure ⟨s, hs⟩ :=
  dite_eq_left hs

/-- The topology of weak convergence on each fixed past slice `s ∈ [0,T)` (lines 672--673):
the topology induced by `z ↦ z.measure` into the product of `ProbabilityMeasure M` over
`Set.Ico 0 T` with Mathlib's weak topology. -/
@[instance_reducible] def topology : TopologicalSpace (TerminalKernel S K) :=
  TopologicalSpace.induced (fun z : TerminalKernel S K => z.measure) inferInstance

attribute [instance] topology

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Because `TerminalKernel` is indexed strictly on `[0,T)`, its all-slices topology is Hausdorff
(in particular `T0Space`). -/
instance instT2Space : T2Space (TerminalKernel S K) :=
  letI : TopologicalSpace (TerminalKernel S K) := topology (S := S) (K := K)
  letI : MetricSpace M := inducedMetricSpace (S.base.metric 0)
  ⟨by
    intro z₁ z₂ hne
    have hne' : z₁.measure ≠ z₂.measure := fun h => hne (measure_injective h)
    obtain ⟨U, V, hU, hV, hz₁, hz₂, hdisj⟩ := t2_separation hne'
    exact ⟨_, _, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
      hz₁, hz₂, hdisj.preimage _⟩⟩

/-- A canonical countable sequence of past slices tending to `T`: `s_n = T·n/(n+1)`.  This is
the countable determining family used in the proof of Lemma `lem:br-terminal-measures` ("Choose
`s_j ↑ T`", line 681). -/
def terminalSliceSeq (T : ℝ) (n : ℕ) : ℝ := T * ((n : ℝ) / ((n : ℝ) + 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Every term of `terminalSliceSeq T` lies in `[0, T)`. -/
theorem terminalSliceSeq_mem {T : ℝ} (hT : 0 < T) (n : ℕ) :
    terminalSliceSeq T n ∈ Set.Ico 0 T := by
  unfold terminalSliceSeq
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · positivity
  · have hlt : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hden).2 (by linarith)
    nlinarith

/-- The topology induced by the countable family `s_n = T·n/(n+1)`.  The manuscript's proof
of compact metrizability uses this countable family; the topology `TerminalKernel.topology`
above is the packet's product over *all* slices. -/
@[instance_reducible] def countableTopology : TopologicalSpace (TerminalKernel S K) :=
  TopologicalSpace.induced
    (fun z : TerminalKernel S K =>
      fun n : ℕ => z.measure ⟨terminalSliceSeq T n, terminalSliceSeq_mem hT n⟩)
    inferInstance


/-- The all-slices topology and the topology induced by the countable family
`s_n = T·n/(n+1)` agree.  This identification transfers the compact-metrizable claim from the
countable product to the packet's all-slices topology; it is stated as a proposition, not
proved here. -/
def topologyAgreesWithCountable : Prop :=
  topology (S := S) (K := K) = countableTopology (S := S) (K := K)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Convergence in `TerminalKernel.topology` is precisely weak convergence of every fixed past
slice. -/
theorem tendsto_iff {z : TerminalKernel S K} {w : ℕ → TerminalKernel S K} :
    Tendsto w atTop (𝓝 z) ↔
      ∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T),
        Tendsto (fun i => (w i).measure ⟨s, hs⟩) atTop (𝓝 (z.measure ⟨s, hs⟩)) := by
  rw [topology, nhds_induced, tendsto_comap_iff]
  constructor
  · intro h s hs
    exact (tendsto_pi_nhds.mp h) ⟨s, hs⟩
  · intro h
    refine tendsto_pi_nhds.mpr fun s => ?_
    exact h s.1 s.2

end TerminalKernel



/-- The space `𝒦 = (M × [0,T)) ⊔ M_T` of Definition "Topology at the first singular time"
(lines 698--711): regular poles `(x,t)` with `t ∈ [0,T)`, together with terminal kernels. -/
abbrev SpacetimeWithTerminalKernels {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Type u :=
  (M × Set.Ico 0 T) ⊕ TerminalKernel S K

namespace SpacetimeWithTerminalKernels

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- The time of a pole in `𝒦`: the regular time for a regular pole and `T` for a terminal
pole (line 710: "a terminal pole has time `T`"). -/
def time : SpacetimeWithTerminalKernels S K → ℝ
  | Sum.inl q => q.2.1
  | Sum.inr _ => T

/-- A basic neighbourhood of a terminal pole in the sense of lines 699--707: a time `a < T`,
finitely many slices `s_j ∈ [0,T)` with `s_j < a`, continuous test functions `u_j`, and open
intervals `I_j`.  The set consists of the poles `w` of time greater than `a` whose slice
integrals `∫ u_j dν_{w;s_j}` lie in `I_j`; terminal poles have time `T`. -/
def terminalCylinder (a : ℝ) (_ha : a < T) (n : ℕ)
    (s : Fin n → ℝ) (_hs : ∀ j, s j ∈ Set.Ico 0 T) (_hsa : ∀ j, s j < a)
    (u : Fin n → M → ℝ) (_hu : ∀ j, Continuous (u j))
    (I : Fin n → Set ℝ) (_hI : ∀ j, IsOpen (I j)) :
    Set (SpacetimeWithTerminalKernels S K) :=
  {w | match w with
    | Sum.inl q =>
        a < q.2.1 ∧
          ∀ j, (∫ y, u j y ∂conjHeatKernelMeasure S K q.1 q.2.1 (s j)) ∈ I j
    | Sum.inr z =>
        ∀ j, (∫ y, u j y ∂(z.measure ⟨s j, _hs j⟩ : Measure M)) ∈ I j}

/-- The generating family of the topology at the first singular time: the usual product
topology on the regular part `M × [0,T)`, and the basic terminal neighbourhoods of
`terminalCylinder` (lines 698--707). -/
def generatingSet : Set (Set (SpacetimeWithTerminalKernels S K)) :=
  {O | (∃ U : Set (M × Set.Ico 0 T), IsOpen U ∧ O = Sum.inl '' U) ∨
    ∃ (a : ℝ) (ha : a < T) (n : ℕ) (s : Fin n → ℝ)
      (hs : ∀ j, s j ∈ Set.Ico 0 T) (hsa : ∀ j, s j < a)
      (u : Fin n → M → ℝ) (hu : ∀ j, Continuous (u j))
      (I : Fin n → Set ℝ) (hI : ∀ j, IsOpen (I j)),
      O = terminalCylinder a ha n s hs hsa u hu I hI}

/-- The topology of Definition "Topology at the first singular time" (lines 698--711),
generated by the regular product open sets and the terminal basic neighbourhoods. -/
@[instance_reducible] def topology : TopologicalSpace (SpacetimeWithTerminalKernels S K) :=
  TopologicalSpace.generateFrom (generatingSet (S := S) (K := K))

attribute [instance] topology

/-- The probability measure on the slice `s` associated with a pole `w ∈ 𝒦`: for a regular pole
`(x,t)` it is the conjugate heat kernel measure `ν_{x,t;s}`; for a terminal kernel it is its
`sth` measure. -/
def slice
    (hprob : ∀ x t s, t ∈ Set.Ico 0 T → s ∈ Set.Ico 0 T →
      IsProbabilityMeasure (conjHeatKernelMeasure S K x t s))
    (w : SpacetimeWithTerminalKernels S K) (s : ℝ) (hs : s ∈ Set.Ico 0 T) :
    ProbabilityMeasure M :=
  match w with
  | Sum.inl q => ⟨conjHeatKernelMeasure S K q.1 q.2.1 s, hprob q.1 q.2.1 s q.2.2 hs⟩
  | Sum.inr z => z.measure ⟨s, hs⟩

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The neighbourhood characterization of the topology at the first singular time
(lines 708--710): a sequence of poles `w_i ∈ 𝒦` converges to a terminal kernel `z` if and only if
its times tend to `T` and its slice measures converge weakly to `ν_{z;s}` on every fixed past
slice `s ∈ [0,T)`. -/
theorem tendsto_terminal_iff
    (hprob : ∀ x t s, t ∈ Set.Ico 0 T → s ∈ Set.Ico 0 T →
      IsProbabilityMeasure (conjHeatKernelMeasure S K x t s))
    (z : TerminalKernel S K) (w : ℕ → SpacetimeWithTerminalKernels S K) :
    Tendsto w atTop (𝓝 (Sum.inr z)) ↔
      Tendsto (fun i => time (w i)) atTop (𝓝 T) ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T),
          Tendsto (fun i => slice hprob (w i) s hs) atTop (𝓝 (z.measure ⟨s, hs⟩)) := by
  rw [topology, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  constructor
  · intro h
    constructor
    · rw [tendsto_order]
      constructor
      · intro a ha
        have hcyl : terminalCylinder (T := T) (S := S) (K := K) a ha 0
            (fun j : Fin 0 => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
            (fun j : Fin 0 => fun _ => (0 : ℝ)) (fun _ => continuous_const)
            (fun j : Fin 0 => Set.univ) (fun _ => isOpen_univ) ∈
            generatingSet (S := S) (K := K) :=
          Or.inr ⟨a, ha, 0, _, _, _, _, _, _, _, rfl⟩
        have hz : Sum.inr z ∈ terminalCylinder (T := T) (S := S) (K := K) a ha 0
            (fun j : Fin 0 => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
            (fun j : Fin 0 => fun _ => (0 : ℝ)) (fun _ => continuous_const)
            (fun j : Fin 0 => Set.univ) (fun _ => isOpen_univ) := by
          simp [terminalCylinder]
        filter_upwards [h _ hcyl hz] with i hi
        simp only [Set.mem_preimage] at hi
        cases hwi : w i with
        | inl q =>
            rw [hwi] at hi
            exact hi.1
        | inr z' =>
            exact ha
      · intro b hb
        refine Filter.Eventually.of_forall fun i => ?_
        cases hwi : w i with
        | inl q =>
            change (q.2 : ℝ) < b
            exact lt_trans q.2.2.2 hb
        | inr z' =>
            exact hb
    · intro s hs
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro φ
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨a, hsa, haT⟩ := exists_between hs.2
      let I : Fin 1 → Set ℝ :=
        fun _ => Metric.ball (∫ y, (φ : M → ℝ) y ∂(z.measure ⟨s, hs⟩ : Measure M)) ε
      have hI : ∀ j, IsOpen (I j) := fun _ => Metric.isOpen_ball
      have hcyl : terminalCylinder (T := T) (S := S) (K := K) a haT 1
          (fun _ => s) (fun _ => hs) (fun _ => hsa)
          (fun _ => (φ : M → ℝ)) (fun _ => φ.continuous) I hI ∈
          generatingSet (S := S) (K := K) :=
        Or.inr ⟨a, haT, 1, _, _, _, _, _, _, _, rfl⟩
      have hz : Sum.inr z ∈ terminalCylinder (T := T) (S := S) (K := K) a haT 1
          (fun _ => s) (fun _ => hs) (fun _ => hsa)
          (fun _ => (φ : M → ℝ)) (fun _ => φ.continuous) I hI := by
        intro j
        change dist (∫ y, (φ : M → ℝ) y ∂(z.measure ⟨s, hs⟩ : Measure M))
          (∫ y, (φ : M → ℝ) y ∂(z.measure ⟨s, hs⟩ : Measure M)) < ε
        simpa using hε
      rcases Filter.eventually_atTop.1 (h _ hcyl hz) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hmem := hN n hn
      cases hwn : w n with
      | inl q =>
          rw [hwn] at hmem
          exact hmem.2 ⟨0, by simp⟩
      | inr z' =>
          rw [hwn] at hmem
          exact hmem ⟨0, by simp⟩
  · rintro ⟨htime, hslice⟩ O hO hzO
    rcases hO with ⟨U, hU, rfl⟩ | ⟨a, ha, n, s, hs, hsa, u, hu, I, hI, rfl⟩
    · rcases hzO with ⟨q, _, hq⟩
      cases hq
    · have htime' : ∀ᶠ i in atTop, a < time (w i) :=
        (tendsto_order.1 htime).1 a ha
      have hfin : ∀ᶠ i in atTop, ∀ j : Fin n,
          (∫ y, u j y ∂(slice hprob (w i) (s j) (hs j) : Measure M)) ∈ I j := by
        refine Filter.eventually_all.2 fun j => ?_
        have hconv := hslice (s j) (hs j)
        have hbc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv)
          (BoundedContinuousFunction.mkOfCompact ⟨u j, hu j⟩)
        have hmem : (∫ y, u j y ∂(z.measure ⟨s j, hs j⟩ : Measure M)) ∈ I j := hzO j
        have hev := hbc.eventually ((hI j).mem_nhds hmem)
        have hev' : ∀ᶠ i in atTop,
            I j (∫ y, u j y ∂(slice hprob (w i) (s j) (hs j) : Measure M)) := by
          simpa only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
            using hev
        change ∀ᶠ i in atTop,
          (∫ y, u j y ∂(slice hprob (w i) (s j) (hs j) : Measure M)) ∈ I j
        exact hev'
      filter_upwards [htime', hfin] with i hi hfi
      simp only [Set.mem_preimage]
      cases hwi : w i with
      | inl q =>
          simp only [time, hwi] at hi
          simp only [slice, hwi] at hfi
          change a < q.2.1 ∧
            ∀ j, (∫ y, u j y ∂conjHeatKernelMeasure S K q.1 q.2.1 (s j)) ∈ I j
          exact ⟨hi, hfi⟩
      | inr z' =>
          simp only [slice, hwi] at hfi
          change ∀ j, (∫ y, u j y ∂(z'.measure ⟨s j, hs j⟩ : Measure M)) ∈ I j
          exact hfi

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The regular-sequence form of the neighbourhood characterization (lines 708--710): for a
sequence of regular poles `(x_i,t_i)` with `t_i ∈ [0,T)`, convergence to a terminal kernel `z`
is equivalent to `t_i → T` and weak convergence of `ν_{x_i,t_i;s}` to `ν_{z;s}` on every fixed
past slice `s ∈ [0,T)`. -/
theorem tendsto_regular_to_terminal_iff
    (hprob : ∀ x t s, t ∈ Set.Ico 0 T → s ∈ Set.Ico 0 T →
      IsProbabilityMeasure (conjHeatKernelMeasure S K x t s))
    (z : TerminalKernel S K) (x : ℕ → M) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico 0 T) :
    Tendsto (fun i => Sum.inl (x i, ⟨t i, ht i⟩) :
        ℕ → SpacetimeWithTerminalKernels S K) atTop (𝓝 (Sum.inr z)) ↔
      Tendsto t atTop (𝓝 T) ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T), Tendsto
          (fun i => conjHeatKernelProbMeasure S K (x i) (t i) s
            (hprob (x i) (t i) s (ht i) hs))
          atTop (𝓝 (z.measure ⟨s, hs⟩)) := by
  simpa only [time, slice, conjHeatKernelProbMeasure] using
    tendsto_terminal_iff (S := S) (K := K) hprob z
      (fun i => Sum.inl (x i, ⟨t i, ht i⟩))


end SpacetimeWithTerminalKernels

section PotentialsAndEntropy

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

omit [ConnectedSpace M] in
/-- On the carrier `[0,T)`, the conjugate heat kernel measure of a closed Ricci flow with a
smooth positive unit-mass heat kernel is a probability measure.  This is the standard
probability assertion used as the hypothesis `hprob` in the topology characterization. -/
theorem isProbabilityMeasure_conjHeatKernelMeasure_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) {x : M} {t s : ℝ}
    (ht : t ∈ Set.Ico 0 T) (hs : s ∈ Set.Ico 0 T) (hst : s ≤ t) :
    IsProbabilityMeasure (conjHeatKernelMeasure S K x t s) :=
  isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K h.2.2.1
    (fun x t ht y s hs hst => (h.2.2.2.2.1 x t ht y s hs hst).le)
    h.2.2.2.2.2.1 ht hs hst

namespace SpacetimeWithTerminalKernels

omit [ConnectedSpace M] in
/-- The carrier-restricted probability assertion for the conjugate heat kernel measures of a
closed Ricci flow.  For `s ≤ t` it is `isProbabilityMeasure_conjHeatKernelMeasure_of_closed`;
for `s > t` the measure is the Dirac measure at the base point. -/
theorem closedProb
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    ∀ x t s, t ∈ Set.Ico 0 T → s ∈ Set.Ico 0 T →
      IsProbabilityMeasure (conjHeatKernelMeasure S K x t s) := by
  intro x t s ht hs
  by_cases hst : s ≤ t
  · exact isProbabilityMeasure_conjHeatKernelMeasure_of_closed h ht hs hst
  · rw [conjHeatKernelMeasure, ite_eq_right (not_lt.mpr (lt_of_not_ge hst).le)]
    infer_instance

/-- The neighbourhood characterization of lines 708--710 with the probability assertion derived
from the ambient closed-flow/heat-kernel setting, so no separate `hprob` premise is needed. -/
theorem tendsto_terminal_iff_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel S K) (w : ℕ → SpacetimeWithTerminalKernels S K) :
    Tendsto w atTop (𝓝 (Sum.inr z)) ↔
      Tendsto (fun i => time (w i)) atTop (𝓝 T) ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T),
          Tendsto (fun i => slice (closedProb h) (w i) s hs) atTop (𝓝 (z.measure ⟨s, hs⟩)) :=
  tendsto_terminal_iff (closedProb h) z w

/-- Regular-sequence form of `tendsto_terminal_iff_of_closed`, with the probability assertion
derived from the ambient setting. -/
theorem tendsto_regular_to_terminal_iff_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel S K) (x : ℕ → M) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico 0 T) :
    Tendsto (fun i => Sum.inl (x i, ⟨t i, ht i⟩) :
        ℕ → SpacetimeWithTerminalKernels S K) atTop (𝓝 (Sum.inr z)) ↔
      Tendsto t atTop (𝓝 T) ∧
        ∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T), Tendsto
          (fun i => conjHeatKernelProbMeasure S K (x i) (t i) s
            (closedProb h (x i) (t i) s (ht i) hs))
          atTop (𝓝 (z.measure ⟨s, hs⟩)) :=
  tendsto_regular_to_terminal_iff (closedProb h) z x t ht



end SpacetimeWithTerminalKernels



/-- The terminal measure `ν_{z;s}` has a smooth positive density with respect to the Riemannian
volume `dV_{g(s)}`.  This is the regularity conclusion of Lemma `lem:br-terminal-measures`
(lines 667--671); it is kept as a predicate because `TerminalKernel` itself is only the
compatibility-and-variance object `M_T` of lines 667--674. -/
def HasSmoothDensityAt (z : TerminalKernel S K) (s : ℝ) : Prop :=
  ∃ ρ : M → ℝ,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ y : M, 0 < ρ y) ∧
      (z.measureVal s : Measure M) =
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
          (fun y => ENNReal.ofReal (ρ y))

/-- `z` has a smooth positive density on every regular slice of `[0,T)`. -/
def HasSmoothDensity (z : TerminalKernel S K) : Prop :=
  ∀ s ∈ Set.Ico 0 T, HasSmoothDensityAt (S := S) (K := K) z s

/-- The density of `ν_{z;s}` with respect to `dV_{g(s)}`.  If a smooth positive density exists
(the conclusion of Lemma `lem:br-terminal-measures`), it is chosen; otherwise the Radon--Nikodym
derivative with respect to `dV_{g(s)}` is used.  On terminal kernels with `HasSmoothDensityAt`
this is exactly the density `(4πτ)^{-3/2} e^{-f}` of lines 1119--1121. -/
noncomputable def terminalKernelDensity (z : TerminalKernel S K) (s : ℝ) : M → ℝ := by
  classical
  exact
    if h : HasSmoothDensityAt (S := S) (K := K) z s then Classical.choose h
    else fun y =>
      ((z.measureVal s : Measure M).rnDeriv
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) y).toReal

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The chosen density is smooth when a smooth positive density exists. -/
theorem terminalKernelDensity_contMDiff (z : TerminalKernel S K) {s : ℝ}
    (h : HasSmoothDensityAt (S := S) (K := K) z s) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalKernelDensity (S := S) (K := K) z s) := by
  classical
  unfold terminalKernelDensity
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).1

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The chosen density is positive when a smooth positive density exists. -/
theorem terminalKernelDensity_pos (z : TerminalKernel S K) {s : ℝ}
    (h : HasSmoothDensityAt (S := S) (K := K) z s) :
    ∀ y : M, 0 < terminalKernelDensity (S := S) (K := K) z s y := by
  intro y
  classical
  unfold terminalKernelDensity
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2.1 y

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The chosen density represents the terminal measure when a smooth positive density exists. -/
theorem terminalKernelDensity_measure_eq (z : TerminalKernel S K) {s : ℝ}
    (h : HasSmoothDensityAt (S := S) (K := K) z s) :
    (z.measureVal s : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
        (fun y => ENNReal.ofReal (terminalKernelDensity (S := S) (K := K) z s y)) := by
  classical
  unfold terminalKernelDensity
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2.2

/-- The terminal potential `f` on the slice `s`, defined by
`dν_{z;s} = (4π(T-s))^{-3/2} e^{-f} dV_{g(s)}` (line 1062 and lines 1119--1121).
It reuses DG's `perelmanPotential` applied to the terminal density. -/
noncomputable def terminalKernelPotential (z : TerminalKernel S K) (s : ℝ) : M → ℝ :=
  DifferentialGeometry.RicciFlow.Entropy.perelmanPotential 3 (T - s)
    (terminalKernelDensity (S := S) (K := K) z s)

/-- The pointed Nash entropy of a terminal kernel,
`N_z(τ) = ∫ f dν_{T-τ} - 3/2` with `dν_{T-τ} = (4πτ)^{-3/2} e^{-f} dV`
(manuscript line 1062).  The formula is used for `0 < τ ≤ T`; outside this range the value is
set to `0` (the manuscript only evaluates it for `0 < τ < T`, and at `τ = T` when `s = 0`). -/
noncomputable def terminalNashEntropy (z : TerminalKernel S K) (τ : ℝ) : ℝ :=
  if hτ : 0 < τ ∧ τ ≤ T then
    (∫ y, terminalKernelPotential (S := S) (K := K) z (T - τ) y
      ∂(z.measure ⟨T - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩ : Measure M)) - 3 / 2
  else 0

/-- The pointed `W`-entropy `W_z(τ)` of a terminal kernel, i.e. Bamler's `W`-functional evaluated
on the terminal potential at backward time `τ` (line 28594 and line 2611). -/
noncomputable def terminalWEntropy (z : TerminalKernel S K) (τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ ≤ T then
    DifferentialGeometry.RicciFlow.bamlerWFunctional (I := I) (M := M)
      (S.base.metric (T - τ)) (terminalKernelPotential (S := S) (K := K) z (T - τ)) τ
  else 0

/-- The limiting entropy `Θ_z = lim_{τ ↓ 0} N_z(τ)` of a terminal kernel (lines 1024, 2611 and
28594).  It is the limit of `terminalNashEntropy` as `τ ↓ 0`; if the limit does not exist the
chosen value is irrelevant for the later statements. -/
noncomputable def terminalEntropyLimit (z : TerminalKernel S K) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (terminalNashEntropy (S := S) (K := K) z)

/-- The universal cylindrical entropy constant `Θ_o = log 2 - 1` (line 1305, where the
manuscript writes `lim_{b↓0} N_{ẑ}(b) = Θ_o = log 2 - 1`). -/
def cylindricalEntropyTheta : ℝ := Real.log 2 - 1

/-- `Θ_o = log 2 - 1 < 0`. -/
theorem cylindricalEntropyTheta_neg : cylindricalEntropyTheta < 0 := by
  unfold cylindricalEntropyTheta
  have h : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_one_gt_two
  linarith

/-- The entropy deficit with a prescribed limiting entropy `Θ`,
`D_z(s) = Θ - W_z(e^{-s})` (lines 195--198 and 28594). -/
noncomputable def entropyDeficitWith (Θ : ℝ) (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  Θ - terminalWEntropy (S := S) (K := K) z (Real.exp (-s))

/-- The entropy deficit `D_z(s) = Θ_z - W_z(e^{-s})` of a terminal kernel
(lines 195--198 and 28594). -/
noncomputable def entropyDeficit (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  entropyDeficitWith (terminalEntropyLimit (S := S) (K := K) z) z s

/-- The Hessian of a real function as a `(0,2)`-tensor, using DG's total `abstractHessian`.
For a `C²` function this is the usual Hessian; no smoothness is needed for the definition. -/
noncomputable def hessianTensorAt
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    DifferentialGeometry.Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I)
      (M := M) 2 x :=
  (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
    (DifferentialGeometry.Geometry.Connection.abstractHessian (I := I) g f x)).uncurryLeft

/-- The squared soliton defect in remaining-time units,
`I_z(s) = ∫ |g_s/2 - Ric(g_s) - ∇² f_s|² dν_s` (lines 195--198 and 28594--28595).
Here `τ = e^{-s}`, `g_s = τ^{-1} g(T-τ)`, and the displayed density is the same defect
written with the unrescaled metric `g(T-τ)`:
`|g/2 - τ Ric(g) - τ ∇²_g f|²_g`.  This identity uses that `Ric` and `∇²` are invariant under
constant rescaling and that a `(0,2)`-tensor norm scales by `τ²`. -/
noncomputable def solitonDefect (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  if hτ : 0 < Real.exp (-s) ∧ Real.exp (-s) ≤ T then
    let τ : ℝ := Real.exp (-s)
    let g : SmoothRiemannianMetric I M := S.base.metric (T - τ)
    ∫ y, DifferentialGeometry.Tensor0SBundle.normSq0S (I := I) g y 2
      ((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S (I := I) g y -
        τ • DifferentialGeometry.Geometry.Curvature.metricRicciAt (I := I) g y -
        τ • hessianTensorAt g
          (terminalKernelPotential (S := S) (K := K) z (T - τ)) y)
      ∂(z.measure ⟨T - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩ : Measure M)
  else 0

end PotentialsAndEntropy

end GenericTypeI
