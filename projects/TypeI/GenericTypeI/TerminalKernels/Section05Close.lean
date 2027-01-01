module

public import GenericTypeI.TerminalKernels.WeightedSlices
public import GenericTypeI.Statements.Section05Rest
public import GenericTypeI.Blackbox.BamStructure
public import GenericTypeI.TerminalKernels.EntropyTail

/-!
# Section 5 close: compactness and conditional assembly of the terminal-measures lemma

This file contains the genuine partial results of this packet for the terminal-kernel part of
Section 5 of `paper/generic-type-i.tex` (lines 667--696).

* `terminalKernelCompactness_of_endpointContinuous` proves the compactness clause of
  `lem:br-terminal-measures` from a single analytic interface hypothesis: joint continuity of
  the heat kernel `K(x,t;y,s)` in its two space variables at the initial slice `s = 0`.  The
  topology on terminal kernels is the all-slices weak topology of
  `GenericTypeI.Defs.TerminalKernels`; the proof identifies the space with the closed range of
  the slice-evaluation map in the compact product of the spaces of probability measures.
  Closedness uses continuity of conjugate heat transport in the measure variable
  (`continuous_transportProb`) and continuity of the variance functional
  (`continuous_varianceSelf`).
* `terminalKernelCompactMetrizable_of_endpointContinuous` combines this with the already-proved
  metrizability of the all-slices topology.
* `hasSmoothDensityFunction_terminalKernelDensity` repackages an assumed smooth density of a
  terminal kernel into the canonical density function.  It proves no kernel has a density.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Lemma `lem:br-terminal-measures`, lines 667--696.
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

section TerminalCompactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

attribute [local instance] GenericTypeI.instMeasurableSpace_genericTypeI
attribute [local instance] GenericTypeI.instBorelSpace_genericTypeI

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- Joint continuity of the heat kernel in its two space variables on every pair of regular
slices.  This is the analytic input of the compactness argument; for `0 < s < t` it follows
from `IsHeatKernelSmooth.jointSmooth_all`, while the endpoint `s = 0` is recorded separately
because the snapshot's smoothness structure only controls regular times. -/
def HeatKernelPairContinuous
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  ∀ (s' s : Set.Ico 0 T), s'.1 < s.1 →
    Continuous (fun p : M × M => K p.1 s.1 p.2 s'.1)

/-- Endpoint form of `HeatKernelPairContinuous`: joint continuity at the initial slice `0`.
The regular pairs are supplied by `IsHeatKernelSmooth.jointSmooth_all`. -/
def HeatKernelEndpointContinuousAtZero
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T, Continuous (fun p : M × M => K p.1 t p.2 0)

/-- The slice-evaluation map of the terminal-kernel space, into the product over all slices. -/
def terminalKernelSliceMap (z : TerminalKernel S K) :
    Set.Ico 0 T → ProbabilityMeasure M :=
  fun s => z.measure s

omit [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] in
/-- Under the closed-flow heat-kernel setting, continuity at the initial slice together with
the smoothness at regular times gives `HeatKernelPairContinuous`. -/
theorem heatKernelPairContinuous_of_endpoint
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (h0 : HeatKernelEndpointContinuousAtZero (T := T) (K := K)) :
    HeatKernelPairContinuous (T := T) (K := K) := by
  intro s' s hlt
  by_cases hs' : s'.1 = 0
  · have hs'eq : s' = ⟨0, ⟨le_rfl, hT⟩⟩ := Subtype.ext hs'
    subst hs'eq
    exact h0 s.1 s.2
  · have hspos : 0 < s'.1 := lt_of_le_of_ne s'.2.1 (Ne.symm hs')
    have hspos' : 0 < s.1 := lt_trans hspos hlt
    exact continuous_kernel_pair_of_regular h.2.2.2.1
      ⟨hspos, s'.2.2⟩ ⟨hspos', s.2.2⟩ hlt

/-- The variance of the slice measure `f s` at time `s`, with the Riemannian metric of that
slice and the canonical measurable structure on `M`.  This is the exact quantity bounded in the
terminal-kernel structure. -/
noncomputable def terminalSliceVariance
    (f : Set.Ico 0 T → ProbabilityMeasure M) (s : Set.Ico 0 T) : ℝ≥0∞ :=
  @varianceSelf M (inducedMetricSpace (S.base.metric s.1)).toPseudoMetricSpace
    GenericTypeI.instMeasurableSpace_genericTypeI (f s)

/-- The family predicate: compatibility under `P^*` at every pair of slices and the variance
bound `Var(ν_s) ≤ H₃(T-s)`.  Its closedness in the compact product is the compactness clause. -/
def IsTerminalSliceFamily
    (hpair : HeatKernelPairContinuous (T := T) (K := K))
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (f : Set.Ico 0 T → ProbabilityMeasure M) : Prop :=
  (∀ (s' s : Set.Ico 0 T) (hlt : s'.1 < s.1),
    f s' = transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
      (hpair s' s hlt).measurable
      (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
        y s.1 s'.1 s.2 s'.2)
      (f s)) ∧
  (∀ s : Set.Ico 0 T,
    terminalSliceVariance (S := S) (T := T) f s ≤
      ENNReal.ofReal (H3Const * (T - s.1)))

/-- The range of the slice-evaluation map is exactly the set of terminal slice families. -/
theorem range_terminalKernelSliceMap
    (hpair : HeatKernelPairContinuous (T := T) (K := K))
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    Set.range (terminalKernelSliceMap (S := S) (K := K) (T := T)) =
      {f | IsTerminalSliceFamily (S := S) (K := K) (T := T) hpair h f} := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · intro s' s hlt
      apply Subtype.ext
      have hflow := z.isConjHeatProbFlow.compatible s.1 s.2 s'.1 s'.2 hlt
      simp only [dite_eq_left s.2, dite_eq_left s'.2] at hflow
      simp only [terminalKernelSliceMap]
      change (z.measure s' : Measure M) =
        (transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
          (hpair s' s hlt).measurable
          (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
            y s.1 s'.1 s.2 s'.2) (z.measure s) : Measure M)
      rw [show (transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
          (hpair s' s hlt).measurable
          (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
            y s.1 s'.1 s.2 s'.2) (z.measure s) : Measure M) =
          conjHeatPropagate (I := I) S K s'.1 s.1 (z.measure s : Measure M) from rfl]
      exact hflow
    · intro s
      exact z.variance_bound s
  · intro hf
    refine ⟨?_, ?_⟩
    · refine
        { measure := f
          isConjHeatProbFlow := ?_
          variance_bound := ?_ }
      · refine
          { subset_carrier := ?_
            isProbability := ?_
            compatible := ?_ }
        · intro s hs
          exact hs
        · intro s hs
          simp only [dite_eq_left hs]
          change @IsProbabilityMeasure M GenericTypeI.instMeasurableSpace_genericTypeI
            (↑(f ⟨s, hs⟩) : Measure M)
          exact (f ⟨s, hs⟩).property
        · intro s hs s' hs' hlt
          have hcompat := hf.1 ⟨s', hs'⟩ ⟨s, hs⟩ hlt
          have hval := congrArg Subtype.val hcompat
          simp only [dite_eq_left hs', dite_eq_left hs] at hval ⊢
          exact hval
      · intro s
        exact hf.2 s
    · rfl

/-- The family predicate is closed in the product of all slice measures. -/
theorem isClosed_terminalSliceFamily
    (hpair : HeatKernelPairContinuous (T := T) (K := K))
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    IsClosed {f : Set.Ico 0 T → ProbabilityMeasure M |
      IsTerminalSliceFamily (S := S) (K := K) (T := T) hpair h f} := by
  have hcompat : IsClosed {f : Set.Ico 0 T → ProbabilityMeasure M |
      ∀ (s' s : Set.Ico 0 T) (hlt : s'.1 < s.1),
        f s' = transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
          (hpair s' s hlt).measurable
          (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
            y s.1 s'.1 s.2 s'.2)
          (f s)} := by
    rw [show {f : Set.Ico 0 T → ProbabilityMeasure M |
        ∀ (s' s : Set.Ico 0 T) (hlt : s'.1 < s.1),
          f s' = transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
            (hpair s' s hlt).measurable
            (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
              y s.1 s'.1 s.2 s'.2)
            (f s)} =
        ⋂ (p : {p : Set.Ico 0 T × Set.Ico 0 T // p.1.1 < p.2.1}),
          {f : Set.Ico 0 T → ProbabilityMeasure M |
            f p.1.1 = transportProb (S := S) (K := K) (s := p.1.1.1) (t := p.1.2.1)
              (hpair p.1.1 p.1.2 p.2).measurable
              (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
                y p.1.2.1 p.1.1.1 p.1.2.2 p.1.1.2)
              (f p.1.2)} by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hf p
        exact hf p.1.1 p.1.2 p.2
      · intro hf s' s hlt
        exact hf ⟨(s', s), hlt⟩]
    refine isClosed_iInter fun p => ?_
    have hcont : Continuous (fun f : Set.Ico 0 T → ProbabilityMeasure M =>
        transportProb (S := S) (K := K) (s := p.1.1.1) (t := p.1.2.1)
          (hpair p.1.1 p.1.2 p.2).measurable
          (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
            y p.1.2.1 p.1.1.1 p.1.2.2 p.1.1.2)
          (f p.1.2)) :=
      (continuous_transportProb (S := S) (K := K) p.2
        (hpair p.1.1 p.1.2 p.2)
        (fun y z => le_of_lt (h.2.2.2.2.1 y p.1.2.1 p.1.2.2 z p.1.1.1 p.1.1.2 p.2))
        (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
          y p.1.2.1 p.1.1.1 p.1.2.2 p.1.1.2)).comp
        (continuous_apply p.1.2)
    exact isClosed_eq (continuous_apply p.1.1) hcont
  have hvar : IsClosed {f : Set.Ico 0 T → ProbabilityMeasure M |
      ∀ s : Set.Ico 0 T,
        terminalSliceVariance (S := S) (T := T) f s ≤
          ENNReal.ofReal (H3Const * (T - s.1))} := by
    rw [show {f : Set.Ico 0 T → ProbabilityMeasure M |
        ∀ s : Set.Ico 0 T,
          terminalSliceVariance (S := S) (T := T) f s ≤
            ENNReal.ofReal (H3Const * (T - s.1))} =
        ⋂ s : Set.Ico 0 T,
          {f : Set.Ico 0 T → ProbabilityMeasure M |
            terminalSliceVariance (S := S) (T := T) f s ≤
              ENNReal.ofReal (H3Const * (T - s.1))} by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    refine isClosed_iInter fun s => ?_
    have hcompact : @CompactSpace M
        (inducedMetricSpace (S.base.metric s.1)).toUniformSpace.toTopologicalSpace := by
      rw [inducedMetricSpace_toTopologicalSpace]
      infer_instance
    have hcont : Continuous (fun f : Set.Ico 0 T → ProbabilityMeasure M =>
        terminalSliceVariance (S := S) (T := T) f s) :=
      (@GenericTypeI.continuous_varianceSelf M (inducedMetricSpace (S.base.metric s.1))
        hcompact GenericTypeI.instMeasurableSpace_genericTypeI
        (@GenericTypeI.instBorelSpace_genericTypeI M _)).comp (continuous_apply s)
    exact isClosed_le hcont continuous_const
  rw [show {f : Set.Ico 0 T → ProbabilityMeasure M |
      IsTerminalSliceFamily (S := S) (K := K) (T := T) hpair h f} =
      {f : Set.Ico 0 T → ProbabilityMeasure M |
        (∀ (s' s : Set.Ico 0 T) (hlt : s'.1 < s.1),
          f s' = transportProb (S := S) (K := K) (s := s'.1) (t := s.1)
            (hpair s' s hlt).measurable
            (fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
              y s.1 s'.1 s.2 s'.2)
            (f s))} ∩
      {f : Set.Ico 0 T → ProbabilityMeasure M |
        ∀ s : Set.Ico 0 T,
          terminalSliceVariance (S := S) (T := T) f s ≤
            ENNReal.ofReal (H3Const * (T - s.1))} by
    rfl]
  exact hcompat.inter hvar

/-- **The compactness clause of `lem:br-terminal-measures`**, conditional on joint continuity of
the heat kernel in its space variables on every pair of regular slices.  The proof shows that
the terminal-kernel space is the closed range of its slice-evaluation map inside the compact
product of the probability-measure spaces. -/
theorem terminalKernelCompactness_of_pairContinuous
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hpair : HeatKernelPairContinuous (T := T) (K := K)) :
    TerminalKernelCompactness (S := S) (K := K) := by
  let F := terminalKernelSliceMap (S := S) (K := K) (T := T)
  have hF : Function.Injective F := TerminalKernel.measure_injective
  have hclosed : IsClosed (Set.range F) := by
    rw [range_terminalKernelSliceMap (S := S) (K := K) (T := T) hpair h]
    exact isClosed_terminalSliceFamily (S := S) (K := K) (T := T) hpair h
  have hrange : IsCompact (Set.range F) := hclosed.isCompact
  have hEmb : IsEmbedding F := hF.isEmbedding_induced
  have huniv : IsCompact (Set.univ : Set (TerminalKernel S K)) := by
    rw [hEmb.isCompact_iff]
    simpa using hrange
  exact isCompact_univ_iff.mp huniv

/-- Compactness of the terminal-kernel space from endpoint continuity at the initial slice. -/
theorem terminalKernelCompactness_of_endpointContinuous
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (h0 : HeatKernelEndpointContinuousAtZero (T := T) (K := K)) :
    TerminalKernelCompactness (S := S) (K := K) :=
  terminalKernelCompactness_of_pairContinuous (S := S) (K := K) h
    (heatKernelPairContinuous_of_endpoint (S := S) (K := K) h h0)

section TerminalMeasuresAssembly

omit [CompleteSpace E] [SecondCountableTopology M] [IsManifold I 1 M] in
/-- If a terminal kernel has a smooth positive density on every slice, the canonical choice
`terminalKernelDensity` is a single smooth positive density function in the sense of
`HasSmoothDensityFunction`.  This repackages a hypothesis; it proves no density exists. -/
theorem hasSmoothDensityFunction_terminalKernelDensity
    {z : TerminalKernel S K}
    (h : HasSmoothDensity (S := S) (K := K) z) :
    HasSmoothDensityFunction (S := S) (K := K) z
      (terminalKernelDensity (S := S) (K := K) z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact terminalKernelDensity_contMDiff (S := S) (K := K) z (h s hs)
  · intro s hs y
    exact terminalKernelDensity_pos (S := S) (K := K) z (h s hs) y
  · intro s hs
    rw [← TerminalKernel.measureVal_of_mem (z := z) hs]
    exact terminalKernelDensity_measure_eq (S := S) (K := K) z (h s hs)

/-- The compact-metrizable clause of `lem:br-terminal-measures` from endpoint continuity. -/
theorem terminalKernelCompactMetrizable_of_endpointContinuous
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (h0 : HeatKernelEndpointContinuousAtZero (T := T) (K := K)) :
    @CompactSpace (TerminalKernel S K)
        (TerminalKernel.topology (S := S) (K := K)) ∧
      @TopologicalSpace.MetrizableSpace (TerminalKernel S K)
        (TerminalKernel.topology (S := S) (K := K)) :=
  ⟨terminalKernelCompactness_of_endpointContinuous (S := S) (K := K) h h0,
    metrizableSpace_topology_of_closed (S := S) (K := K) h⟩


end TerminalMeasuresAssembly


section BamlerProjections

omit [SecondCountableTopology M] in
/-- The monotonicity and finite-limit part of Bamler's Theorem 2.37, extracted directly from the
project black box `bamStructure_thm2_37`.  This is a genuine use of the black box; it assumes no
target clause. -/
theorem terminalNashEntropy_monotone_and_tendsto_of_bamler
    (hdim : Module.finrank ℝ E = 3)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel S K) :
    (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < T →
      terminalNashEntropy (S := S) (K := K) z τ₂ ≤
        terminalNashEntropy (S := S) (K := K) z τ₁) ∧
    ∃ W₀ : ℝ, W₀ ≤ 0 ∧
      Tendsto (terminalNashEntropy (S := S) (K := K) z) (𝓝[>] 0) (𝓝 W₀) := by
  have h := GenericTypeI.Blackbox.bamStructure_thm2_37
    (E := E) (H := H) (I := I) (M := M)
  obtain ⟨_ε₃, _hε₃, hbody⟩ := h hdim
  obtain ⟨hmono, W₀, hW₀, htend, _⟩ := hbody T hT S K hclosed z
  exact ⟨hmono, W₀, hW₀, htend⟩

omit [SecondCountableTopology M] in
/-- The tangent-limit data of Bamler's Theorem 2.37, extracted directly from the project black
box.  This exposes the terminal-kernel pair, its regular-spacetime data, the constant terminal
entropy `W₀`, and the subsequential `F`-convergence statement.  It is a source-level input for
the still-missing `F`-convergence-to-`SmoothWeightedSliceConverges` adapter. -/
theorem exists_bamStructure_tangentLimit_of_bamler
    (hdim : Module.finrank ℝ E = 3)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel S K) :
    ∃ (W₀ : ℝ) (P_z : MetricFlowPair.{u})
      (R_z : RegularSpacetimePairData P_z 3),
      W₀ ≤ 0 ∧
      Tendsto (terminalNashEntropy (S := S) (K := K) z) (𝓝[>] 0) (𝓝 W₀) ∧
      IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P_z R_z ∧
      IsClosedRicciFlowPairRepresentation 3 P_z R_z ∧
      (∀ τ : ℝ, 0 < τ → τ < T →
        R_z.pairNashEntropy T τ = terminalNashEntropy (S := S) (K := K) z τ) ∧
      BamStructureThm2_37TangentLimit (T := T) (hT := hT) (S := S) (K := K)
        z W₀ P_z R_z := by
  have h := GenericTypeI.Blackbox.bamStructure_thm2_37
    (E := E) (H := H) (I := I) (M := M)
  obtain ⟨_ε₃, _hε₃, hbody⟩ := h hdim
  obtain ⟨_hmono, W₀, hW₀, htend, htangent, _hreg⟩ := hbody T hT S K hclosed z
  obtain ⟨P_z, R_z, hpair, hclosedPair, hentropy, hlim⟩ := htangent
  exact ⟨W₀, P_z, R_z, hW₀, htend, hpair, hclosedPair, hentropy, hlim⟩

end BamlerProjections

end TerminalCompactness

end GenericTypeI
