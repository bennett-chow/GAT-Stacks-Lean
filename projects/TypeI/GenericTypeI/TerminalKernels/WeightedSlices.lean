module

public import GenericTypeI.Statements.Section05Early
public import GenericTypeI.TerminalKernels.Section05Early
public import DGExt.Analysis.Measure.GromovProkhorov.Basic
public import DGExt.Analysis.Measure.GromovProkhorov.Separates
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weighted slices: transport continuity and the terminal-kernel topology

This file develops the analytic infrastructure for Lemma `lem:weighted-slice-limits`
(manuscript lines 937--996) and for the topology clauses of Lemma
`lem:br-terminal-measures` (manuscript lines 667--674) of
`paper/generic-type-i.tex`.

The main new tool is weak continuity of conjugate heat transport in the measure argument
(`continuous_transportProb`).  It is proved from the integral identity
`integral_bind_prob` and joint smoothness of the heat kernel on regular times
(`IsHeatKernelSmooth.jointSmooth_all`).  This continuity is exactly the missing
"positive-slice transport continuity" needed to compare the all-slices topology on
`TerminalKernel` with the topology induced by the countable determining family
`s_n = T n/(n+1)`.

The headline weighted-slice theorem `lem_weighted_slice_limits` is not asserted here; the
remaining analytic bridge from smooth weighted convergence to Gromov--Prokhorov convergence
and the compactness of the terminal-kernel space are recorded in `the project notes`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), lines 667--674 and 937--996.
* R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
  arXiv:2008.07093v3, §2.3 (heat-kernel smoothness and conjugate heat flow).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BoundedContinuousFunction Manifold ContDiff

namespace GenericTypeI

universe u uE uH

section GeneralIntegral

variable {α : Type u} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]

/-- Integration against `Measure.bind` for a nonnegative bounded continuous test function,
when every fibre of the kernel is a probability measure. -/
lemma integral_bind_prob_nonneg
    (μ : ProbabilityMeasure α) (κ : α → Measure α)
    (hκ : Measurable κ) (hprob : ∀ y, IsProbabilityMeasure (κ y))
    (g : α →ᵇ ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∫ z, g z ∂((μ : Measure α).bind κ) =
      ∫ y, (∫ z, g z ∂κ y) ∂(μ : Measure α) := by
  have hκa : AEMeasurable κ (μ : Measure α) := hκ.aemeasurable
  have hprob_bind : IsProbabilityMeasure ((μ : Measure α).bind κ) :=
    isProbabilityMeasure_bind hκa (Filter.Eventually.of_forall hprob)
  have hg_meas : Measurable (fun z => g z) := g.continuous.measurable
  have hg_nonneg : 0 ≤ᵐ[((μ : Measure α).bind κ)] (fun z => g z) :=
    Filter.Eventually.of_forall hg
  rw [integral_eq_lintegral_of_nonneg_ae hg_nonneg hg_meas.aestronglyMeasurable]
  let A : α → ℝ≥0∞ := fun y => ∫⁻ z, ENNReal.ofReal (g z) ∂κ y
  have hlin : ∫⁻ a, ENNReal.ofReal (g a) ∂((μ : Measure α).bind κ) =
      ∫⁻ y, A y ∂(μ : Measure α) := by
    simpa only [A] using Measure.lintegral_bind (m := (μ : Measure α)) (μ := κ)
      (f := fun a => ENNReal.ofReal (g a)) hκa
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable
  rw [hlin]
  have hA_meas : Measurable A :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg_meas)).comp hκ
  have hA_lt_top : ∀ y, A y ≠ ⊤ := by
    intro y
    have hle : A y ≤ ENNReal.ofReal ‖g‖ := by
      calc
        A y ≤ ∫⁻ _z, ENNReal.ofReal ‖g‖ ∂κ y := by
          refine lintegral_mono fun z => ?_
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [Real.norm_eq_abs, abs_of_nonneg (hg z)] using g.norm_coe_le_norm z)
        _ = ENNReal.ofReal ‖g‖ * (κ y Set.univ) := lintegral_const _
        _ = ENNReal.ofReal ‖g‖ * 1 := by rw [(hprob y).measure_univ]
        _ = ENNReal.ofReal ‖g‖ := by simp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hA_nonneg : 0 ≤ᵐ[(μ : Measure α)] (fun y => (A y).toReal) :=
    Filter.Eventually.of_forall fun y => ENNReal.toReal_nonneg
  have hA_ae_meas : AEStronglyMeasurable (fun y => (A y).toReal) (μ : Measure α) :=
    (ENNReal.measurable_toReal.comp hA_meas).aestronglyMeasurable
  have hA_lin : ∫⁻ y, ENNReal.ofReal ((A y).toReal) ∂(μ : Measure α) =
      ∫⁻ y, A y ∂(μ : Measure α) :=
    lintegral_congr fun y => ENNReal.ofReal_toReal (hA_lt_top y)
  rw [← hA_lin, ← integral_eq_lintegral_of_nonneg_ae hA_nonneg hA_ae_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (A y).toReal = ∫ z, g z ∂κ y
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
    hg_meas.aestronglyMeasurable).symm

/-- Integration against `Measure.bind` for a bounded continuous real test function, when every
fibre of the kernel is a probability measure.  This is the signed version of
`integral_bind_prob_nonneg`, proved by adding the constant `‖φ‖`. -/
lemma integral_bind_prob
    (μ : ProbabilityMeasure α) (κ : α → Measure α)
    (hκ : Measurable κ) (hprob : ∀ y, IsProbabilityMeasure (κ y))
    (φ : α →ᵇ ℝ) :
    ∫ z, φ z ∂((μ : Measure α).bind κ) =
      ∫ y, (∫ z, φ z ∂κ y) ∂(μ : Measure α) := by
  have hκa : AEMeasurable κ (μ : Measure α) := hκ.aemeasurable
  have hprob_bind : IsProbabilityMeasure ((μ : Measure α).bind κ) :=
    isProbabilityMeasure_bind hκa (Filter.Eventually.of_forall hprob)
  let C : ℝ := ‖φ‖
  let g : α →ᵇ ℝ := φ + BoundedContinuousFunction.const α C
  have hg : ∀ z, 0 ≤ g z := by
    intro z
    have hz : ‖φ z‖ ≤ C := φ.norm_coe_le_norm z
    have hz' := abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)
    simp only [g, BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.const_apply]
    linarith [hz'.1]
  have h := integral_bind_prob_nonneg μ κ hκ hprob g hg
  have hg_eq : (fun z => g z) = fun z => φ z + C := by
    funext z
    simp [g]
  let κp : α → ProbabilityMeasure α := fun y => ⟨κ y, hprob y⟩
  have hinner_eq : (fun y => ∫ z, φ z ∂κ y) =
      fun y => (∫⁻ z, ENNReal.ofReal (φ z) ∂κ y).toReal -
        (∫⁻ z, ENNReal.ofReal (-φ z) ∂κ y).toReal := by
    funext y
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (φ.integrable (κp y : Measure α))
  have hp_meas : Measurable (fun y => ∫⁻ z, ENNReal.ofReal (φ z) ∂κ y) :=
    (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp φ.continuous.measurable)).comp hκ
  have hn_meas : Measurable (fun y => ∫⁻ z, ENNReal.ofReal (-φ z) ∂κ y) :=
    (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (φ.continuous.neg).measurable)).comp hκ
  have hinner_meas : AEStronglyMeasurable (fun y => ∫ z, φ z ∂κ y) (μ : Measure α) := by
    rw [hinner_eq]
    exact (hp_meas.ennreal_toReal.sub hn_meas.ennreal_toReal).aestronglyMeasurable
  have hinner_bound : ∀ y, ‖∫ z, φ z ∂κ y‖ ≤ C := by
    intro y
    have hle : ‖∫ z, φ z ∂κ y‖ ≤ C * (κp y : Measure α).real Set.univ :=
      norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm z)
    simpa [C] using hle
  have hinner_int : Integrable (fun y => ∫ z, φ z ∂κ y) (μ : Measure α) :=
    Integrable.of_bound hinner_meas C (Filter.Eventually.of_forall hinner_bound)
  have hL : ∫ z, g z ∂((μ : Measure α).bind κ) =
      ∫ z, φ z ∂((μ : Measure α).bind κ) + C := by
    rw [hg_eq]
    rw [integral_add]
    · rw [integral_const]
      simp [Measure.real]
    · exact φ.integrable _
    · exact integrable_const C
  have hR : ∫ y, (∫ z, g z ∂κ y) ∂(μ : Measure α) =
      ∫ y, (∫ z, φ z ∂κ y) ∂(μ : Measure α) + C := by
    have hfun : (fun y => ∫ z, g z ∂κ y) =
        fun y => (∫ z, φ z ∂κ y) + C := by
      funext y
      rw [hg_eq]
      rw [integral_add]
      · rw [integral_const]
        simp [Measure.real]
      · exact φ.integrable _
      · exact integrable_const C
    rw [hfun]
    rw [integral_add]
    · rw [integral_const]
      simp [Measure.real]
    · exact hinner_int
    · exact integrable_const C
  rw [hL, hR] at h
  exact add_right_cancel h

end GeneralIntegral


section VarianceContinuity

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The variance is the integral of the squared distance against the product measure. -/
lemma varianceSelf_eq_ofReal_integral_prod (μ : ProbabilityMeasure X) :
    varianceSelf μ = ENNReal.ofReal
      (∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) := by
  rw [varianceSelf_eq, variance]
  change (∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y ^ 2)
      ∂(μ : Measure X) ∂(μ : Measure X)) =
    ENNReal.ofReal (∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ.prod μ))
  have hmeas : Measurable (fun p : X × X => ENNReal.ofReal (dist p.1 p.2 ^ 2)) := by
    exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous
      (fun p : X × X => dist p.1 p.2 ^ 2)).measurable
  rw [← lintegral_prod (fun p : X × X => ENNReal.ofReal (dist p.1 p.2 ^ 2))
    hmeas.aemeasurable]
  let f : (X × X) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : X × X => dist p.1 p.2 ^ 2, by fun_prop⟩
  have hfi : Integrable (fun p : X × X => dist p.1 p.2 ^ 2)
      (μ.prod μ : Measure (X × X)) :=
    f.integrable (μ.prod μ : Measure (X × X))
  have hnn : 0 ≤ᵐ[(μ.prod μ : Measure (X × X))]
      (fun p : X × X => dist p.1 p.2 ^ 2) :=
    Filter.Eventually.of_forall fun p => sq_nonneg _
  rw [show ((μ : Measure X).prod (μ : Measure X)) = (μ.prod μ : Measure (X × X))
    from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]

/-- Weak continuity of the variance functional on a compact metric space. -/
lemma continuous_varianceSelf :
    Continuous (fun μ : ProbabilityMeasure X => varianceSelf μ) := by
  let f : (X × X) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : X × X => dist p.1 p.2 ^ 2, by fun_prop⟩
  have hprod : Continuous (fun μ : ProbabilityMeasure X =>
      (μ.prod μ : ProbabilityMeasure (X × X))) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hcont : Continuous (fun μ : ProbabilityMeasure X =>
      ∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) := by
    have hcont' : Continuous (fun μ : ProbabilityMeasure X =>
        ∫ p : X × X, f p ∂(μ.prod μ)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hprod
    change Continuous (fun μ : ProbabilityMeasure X =>
      ∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) at hcont'
    exact hcont'
  have hEq : (fun μ : ProbabilityMeasure X => varianceSelf μ) =
      fun μ => ENNReal.ofReal
        (∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) := by
    funext μ
    exact varianceSelf_eq_ofReal_integral_prod μ
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp hcont

end VarianceContinuity

section TerminalKernelTransport

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] [SecondCountableTopology H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance weightedSlicesLocalInst1 : MeasurableSpace M := borel M
local instance weightedSlicesLocalInst2 : BorelSpace M := ⟨rfl⟩

/-- The Riemannian volume measure on the slice `s`, bundled so that its finite-measure
instance is available without a local instance command. -/
noncomputable def terminalSliceVolume (s : ℝ) : Measure M :=
  riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)

instance terminalSliceVolume_isFiniteMeasure (s : ℝ) :
    IsFiniteMeasure (terminalSliceVolume (S := S) s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric s)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology H] [SecondCountableTopology M] in
/-- Joint continuity of the heat kernel `(y,z) ↦ K(y,t;z,s)` at two regular times `s < t`.
This is the continuity consequence of `IsHeatKernelSmooth.jointSmooth_all`. -/
lemma continuous_kernel_pair_of_regular
    (hsm : IsHeatKernelSmooth (I := I)
      (RealTimeInterval.closedOpen 0 T hT) K)
    {s t : ℝ} (hs : s ∈ Set.Ioo 0 T) (ht : t ∈ Set.Ioo 0 T) (hst : s < t) :
    Continuous (fun p : M × M => K p.1 t p.2 s) := by
  have hreg : (RealTimeInterval.closedOpen 0 T hT).regular = Set.Ioo 0 T := by
    rw [(RealTimeInterval.closedOpen_isGenuine hT).regular_eq]
    simp [RealTimeInterval.closedOpen]
  have hsmem : s ∈ (RealTimeInterval.closedOpen 0 T hT).regular := by
    rw [hreg]; exact hs
  have htmem : t ∈ (RealTimeInterval.closedOpen 0 T hT).regular := by
    rw [hreg]; exact ht
  let e : M × M → (ℝ × M) × (ℝ × M) := fun p => ((t, p.1), (s, p.2))
  have he : ContMDiff (I.prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞ e :=
    ((contMDiff_const.prodMk contMDiff_fst).prodMk
      (contMDiff_const.prodMk contMDiff_snd))
  have hcompOn : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => K p.1 t p.2 s) Set.univ :=
    hsm.jointSmooth_all.comp he.contMDiffOn (fun p _ => ⟨hsmem, htmem, hst⟩)
  exact (contMDiffOn_univ.mp hcompOn).continuous

/-- The conjugate heat transport map `P*_{s,t}`, bundled as a self-map of
`ProbabilityMeasure M`.  It is the measure component of the weighted-slice curve. -/
noncomputable def transportProb
    {s t : ℝ}
    (hmeas : Measurable (fun p : M × M => K p.1 t p.2 s))
    (hprob : ∀ y : M, IsProbabilityMeasure
      (conjHeatKernelMeasure (I := I) S K y t s)) :
    ProbabilityMeasure M → ProbabilityMeasure M :=
  fun μ =>
    letI : IsProbabilityMeasure (μ : Measure M) := μ.property
    ⟨conjHeatPropagate (I := I) S K s t (μ : Measure M),
      isProbabilityMeasure_conjHeatPropagate (I := I) S K s t (μ : Measure M)
        hmeas hprob⟩

omit [CompleteSpace E] [SecondCountableTopology H] [IsManifold I 1 M] [ConnectedSpace M] in
/-- Weak continuity of `P*_{s,t}` in the measure argument.  This is the positive-slice
transport continuity needed for the terminal-kernel topology comparison. -/
lemma continuous_transportProb
    {s t : ℝ} (hst : s < t)
    (hKpair : Continuous (fun p : M × M => K p.1 t p.2 s))
    (hnonneg : ∀ y z : M, 0 ≤ K y t z s)
    (hprob : ∀ y : M, IsProbabilityMeasure
      (conjHeatKernelMeasure (I := I) S K y t s)) :
    Continuous (transportProb (S := S) (K := K) (s := s) (t := t)
      hKpair.measurable hprob) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro φ
  have hKcont (y : M) : Continuous (fun z : M => K y t z s) :=
    hKpair.comp (continuous_const.prodMk continuous_id)
  have hFpoint (y : M) : (∫ z, φ z ∂conjHeatKernelMeasure (I := I) S K y t s) =
      ∫ z, φ z * K y t z s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) :=
    integral_conjHeatKernelMeasure_of_lt (I := I) S K hst (hKcont y) (hnonneg y) φ
  obtain ⟨Ck, hCk⟩ := isCompact_univ.exists_bound_of_continuousOn hKpair.continuousOn
  have hFcont : Continuous (fun y : M =>
      ∫ z, φ z ∂conjHeatKernelMeasure (I := I) S K y t s) := by
    rw [funext hFpoint]
    have hjoint : Continuous (fun p : M × M => φ p.2 * K p.1 t p.2 s) :=
      (φ.continuous.comp continuous_snd).mul hKpair
    refine continuous_of_dominated
      (F := fun y z => φ z * K y t z s)
      (μ := terminalSliceVolume (S := S) (s := s))
      (bound := fun _ => ‖φ‖ * Ck) ?_ ?_ ?_ ?_
    · intro y
      exact (hjoint.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · intro y
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul (φ.norm_coe_le_norm z) (hCk (y, z) (Set.mem_univ _))
        (norm_nonneg _) (norm_nonneg _)
    · exact integrable_const _
    · filter_upwards with z
      have hzcont : Continuous (fun y : M => φ z * K y t z s) := by
        fun_prop
      exact hzcont
  let F : M →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hFcont⟩
  have hEq : (fun μ : ProbabilityMeasure M =>
        ∫ z, φ z ∂(transportProb (S := S) (K := K) (s := s) (t := t)
          hKpair.measurable hprob μ : Measure M)) =
      fun μ : ProbabilityMeasure M => ∫ y, F y ∂(μ : Measure M) := by
    funext μ
    change (∫ z, φ z ∂((μ : Measure M).bind
      (fun y => conjHeatKernelMeasure (I := I) S K y t s))) =
      ∫ y, F y ∂(μ : Measure M)
    rw [integral_bind_prob (μ := μ)
      (κ := fun y => conjHeatKernelMeasure (I := I) S K y t s)
      (hκ := measurable_conjHeatKernelMeasure (I := I) S K t s hKpair.measurable)
      (hprob := hprob) (φ := φ)]
    change (∫ y, (∫ z, φ z ∂conjHeatKernelMeasure (I := I) S K y t s)
      ∂(μ : Measure M)) =
      ∫ y, (∫ z, φ z ∂conjHeatKernelMeasure (I := I) S K y t s) ∂(μ : Measure M)
    rfl
  rw [hEq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction F

omit [CompleteSpace E] [IsManifold I 1 M] [SecondCountableTopology H]
  [SecondCountableTopology M] in
/-- Compatibility identifies the slice at any `s < T` with the transport of the slice at a
later countable determining time `s_n = T n/(n+1)`. -/
lemma measure_eq_transport_terminalSliceSeq
    (hT : 0 < T) (z : TerminalKernel S K)
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) {n : ℕ}
    (hsn : s < TerminalKernel.terminalSliceSeq T n) :
    (z.measure ⟨s, hs⟩ : Measure M) =
      conjHeatPropagate (I := I) S K s (TerminalKernel.terminalSliceSeq T n)
        (z.measure ⟨TerminalKernel.terminalSliceSeq T n,
          TerminalKernel.terminalSliceSeq_mem hT n⟩ : Measure M) := by
  have ht : TerminalKernel.terminalSliceSeq T n ∈ Set.Ico 0 T :=
    TerminalKernel.terminalSliceSeq_mem hT n
  have hflow := IsConjHeatFlowOn.compatible_le (S := S) (K := K)
    (hμ := z.isConjHeatProbFlow) (s := TerminalKernel.terminalSliceSeq T n)
    (s' := s) ht hs hsn.le
  simpa only [dite_eq_left hs, dite_eq_left ht] using hflow

omit [SecondCountableTopology H] in
/-- The all-slices topology on terminal kernels is coarser than the topology induced by the
countable determining family `s_n = T n/(n+1)`, for a closed Ricci flow with a smooth
positive unit-mass heat kernel.  This is the substantive half of
`TerminalKernel.topologyAgreesWithCountable`. -/
theorem countableTopology_le_topology_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    TerminalKernel.countableTopology (S := S) (K := K) ≤
      TerminalKernel.topology (S := S) (K := K) := by
  have hdom : @Continuous (TerminalKernel S K) (ℕ → ProbabilityMeasure M)
      (TerminalKernel.countableTopology (S := S) (K := K))
      (Pi.topologicalSpace) (fun z n => z.measure
        ⟨TerminalKernel.terminalSliceSeq T n,
          TerminalKernel.terminalSliceSeq_mem hT n⟩) := by
    rw [TerminalKernel.countableTopology]
    exact continuous_induced_dom
  have hcont : @Continuous (TerminalKernel S K)
      (Set.Ico 0 T → ProbabilityMeasure M)
      (TerminalKernel.countableTopology (S := S) (K := K))
      (Pi.topologicalSpace) (fun z => z.measure) := by
    refine @continuous_pi (TerminalKernel S K) (Set.Ico 0 T)
      (fun _ => ProbabilityMeasure M)
      (TerminalKernel.countableTopology (S := S) (K := K))
      (fun _ => ProbabilityMeasure.instTopologicalSpace)
      (fun z => z.measure) ?_
    intro s
    by_cases hs0 : s.1 = 0
    · have h0 : s = ⟨0, ⟨le_rfl, hT⟩⟩ := Subtype.ext hs0
      rw [h0]
      have hzero : TerminalKernel.terminalSliceSeq T 0 = 0 := by
        simp [TerminalKernel.terminalSliceSeq]
      have hcz : @Continuous (TerminalKernel S K) (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          ProbabilityMeasure.instTopologicalSpace (fun z : TerminalKernel S K =>
          z.measure ⟨TerminalKernel.terminalSliceSeq T 0,
            TerminalKernel.terminalSliceSeq_mem hT 0⟩) :=
        @Continuous.comp (TerminalKernel S K) (ℕ → ProbabilityMeasure M)
          (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          (Pi.topologicalSpace) ProbabilityMeasure.instTopologicalSpace
          (fun z n => z.measure ⟨TerminalKernel.terminalSliceSeq T n,
            TerminalKernel.terminalSliceSeq_mem hT n⟩)
          (fun f : ℕ → ProbabilityMeasure M => f 0)
          (continuous_apply (0 : ℕ)) hdom
      simpa only [hzero] using hcz
    · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
        (eventually_lt_terminalSliceSeq (T := T) hT s.2.2)
      have hsn : s.1 < TerminalKernel.terminalSliceSeq T n := hn n le_rfl
      have htn : 0 < TerminalKernel.terminalSliceSeq T n := lt_trans hspos hsn
      have htmem : TerminalKernel.terminalSliceSeq T n ∈ Set.Ico 0 T :=
        TerminalKernel.terminalSliceSeq_mem hT n
      have hsIoo : s.1 ∈ Set.Ioo 0 T := ⟨hspos, s.2.2⟩
      have htIoo : TerminalKernel.terminalSliceSeq T n ∈ Set.Ioo 0 T :=
        ⟨htn, htmem.2⟩
      have hKpair : Continuous (fun p : M × M =>
          K p.1 (TerminalKernel.terminalSliceSeq T n) p.2 s.1) :=
        continuous_kernel_pair_of_regular (K := K) h.2.2.2.1 hsIoo htIoo hsn
      have hprob : ∀ y : M, IsProbabilityMeasure
          (conjHeatKernelMeasure (I := I) S K y
            (TerminalKernel.terminalSliceSeq T n) s.1) :=
        fun y => SpacetimeWithTerminalKernels.closedProb (S := S) (K := K) h
          y (TerminalKernel.terminalSliceSeq T n) s.1 htmem s.2
      have hnonneg : ∀ y z : M,
          0 ≤ K y (TerminalKernel.terminalSliceSeq T n) z s.1 :=
        fun y z => (h.2.2.2.2.1 y (TerminalKernel.terminalSliceSeq T n) htmem
          z s.1 s.2 hsn).le
      have htrans : Continuous (transportProb (S := S) (K := K)
          (s := s.1) (t := TerminalKernel.terminalSliceSeq T n)
          hKpair.measurable hprob) :=
        continuous_transportProb (S := S) (K := K) hsn hKpair hnonneg hprob
      have hcoord : @Continuous (TerminalKernel S K) (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          ProbabilityMeasure.instTopologicalSpace (fun z : TerminalKernel S K =>
          z.measure ⟨TerminalKernel.terminalSliceSeq T n,
            TerminalKernel.terminalSliceSeq_mem hT n⟩) :=
        @Continuous.comp (TerminalKernel S K) (ℕ → ProbabilityMeasure M)
          (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          (Pi.topologicalSpace) ProbabilityMeasure.instTopologicalSpace
          (fun z n => z.measure ⟨TerminalKernel.terminalSliceSeq T n,
            TerminalKernel.terminalSliceSeq_mem hT n⟩)
          (fun f : ℕ → ProbabilityMeasure M => f n)
          (continuous_apply n) hdom
      have hcomp : @Continuous (TerminalKernel S K) (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          ProbabilityMeasure.instTopologicalSpace (fun z : TerminalKernel S K =>
          transportProb (S := S) (K := K) (s := s.1)
            (t := TerminalKernel.terminalSliceSeq T n) hKpair.measurable hprob
            (z.measure ⟨TerminalKernel.terminalSliceSeq T n,
              TerminalKernel.terminalSliceSeq_mem hT n⟩)) :=
        @Continuous.comp (TerminalKernel S K) (ProbabilityMeasure M)
          (ProbabilityMeasure M)
          (TerminalKernel.countableTopology (S := S) (K := K))
          ProbabilityMeasure.instTopologicalSpace ProbabilityMeasure.instTopologicalSpace
          (fun z : TerminalKernel S K => z.measure
            ⟨TerminalKernel.terminalSliceSeq T n,
              TerminalKernel.terminalSliceSeq_mem hT n⟩)
          (transportProb (S := S) (K := K) (s := s.1)
            (t := TerminalKernel.terminalSliceSeq T n) hKpair.measurable hprob)
          htrans hcoord
      refine @Continuous.congr (TerminalKernel S K) (ProbabilityMeasure M)
        (TerminalKernel.countableTopology (S := S) (K := K))
        ProbabilityMeasure.instTopologicalSpace
        (fun z : TerminalKernel S K =>
          transportProb (S := S) (K := K) (s := s.1)
            (t := TerminalKernel.terminalSliceSeq T n) hKpair.measurable hprob
            (z.measure ⟨TerminalKernel.terminalSliceSeq T n,
              TerminalKernel.terminalSliceSeq_mem hT n⟩))
        (fun z : TerminalKernel S K => z.measure s) hcomp ?_
      intro z
      exact Subtype.ext (measure_eq_transport_terminalSliceSeq
        (S := S) (K := K) (T := T) hT z s.2 hsn).symm
  simpa only [TerminalKernel.topology] using hcont.le_induced

omit [SecondCountableTopology H] in
/-- Under the closed-flow/heat-kernel hypothesis, the all-slices topology on terminal kernels
agrees with the topology induced by the countable determining family `s_n = T n/(n+1)`. -/
theorem topologyAgreesWithCountable_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    TerminalKernel.topology (S := S) (K := K) =
      TerminalKernel.countableTopology (S := S) (K := K) :=
  le_antisymm (topology_le_countableTopology (S := S) (K := K))
    (countableTopology_le_topology_of_closed (S := S) (K := K) h)

omit [SecondCountableTopology H] in
/-- The proposition `TerminalKernel.topologyAgreesWithCountable` holds for a closed Ricci
flow with a smooth positive unit-mass heat kernel. -/
theorem topologyAgreesWithCountable_holds
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    TerminalKernel.topologyAgreesWithCountable (S := S) (K := K) :=
  topologyAgreesWithCountable_of_closed (S := S) (K := K) h

omit [SecondCountableTopology H] in
/-- The all-slices topology on terminal kernels is metrizable, for a closed Ricci flow with a
smooth positive unit-mass heat kernel. -/
theorem metrizableSpace_topology_of_closed
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)) :
    @TopologicalSpace.MetrizableSpace (TerminalKernel S K)
      (TerminalKernel.topology (S := S) (K := K)) := by
  rw [topologyAgreesWithCountable_of_closed (S := S) (K := K) h]
  exact metrizableSpace_countableTopology (S := S) (K := K) (T := T) (hT := hT)


/-- The compactness clause of `lem:br-terminal-measures`, isolated as an explicit proposition.
The unconditional proof requires the closedness of the variance-bounded compatible families
in the product of the spaces of probability measures; see `the project notes`. -/
def TerminalKernelCompactness : Prop :=
  @CompactSpace (TerminalKernel S K)
    (TerminalKernel.topology (S := S) (K := K))

/-- The smooth-density subsequence clause of `lem:br-terminal-measures`, isolated as an
explicit proposition.  It is the part that needs parabolic Schauder regularity and the
diagonal heat-kernel compactness argument of manuscript lines 678--695. -/
def TerminalKernelSmoothDensitySubsequence : Prop :=
  Module.finrank ℝ E = 3 →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    ∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico 0 T) →
      Tendsto t atTop (𝓝 T) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ z : TerminalKernel S K,
          HasSmoothDensity (S := S) (K := K) z ∧
            densityConvergesOnSpacetime (S := S) (K := K)
              (fun i => x (φ i)) (fun i => t (φ i)) z

/-- The converse-realization clause of `lem:br-terminal-measures`, isolated as an explicit
proposition.  It is the part that chooses approximate `H_3`-centers and passes to the
terminal limit of manuscript lines 696--704. -/
def TerminalKernelSmoothDensityRealization : Prop :=
  Module.finrank ℝ E = 3 →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    ∀ z : TerminalKernel S K,
      ∃ (x : ℕ → M) (t : ℕ → ℝ),
        (∀ i, t i ∈ Set.Ico 0 T) ∧ Tendsto t atTop (𝓝 T) ∧
          ∃ ρ : ℝ → M → ℝ,
            HasSmoothDensityFunction (S := S) (K := K) z ρ ∧
              densityConvergesOnSpacetimeWith I T K x t ρ

omit [SecondCountableTopology H] in
/-- Conditional assembly of `lem:br-terminal-measures`: the smooth-density subsequence, the
converse realization, and compactness are isolated as the three propositions above; the
metrizability clause is proved unconditionally from the topology comparison. -/
theorem lem_br_terminal_measures_of_inputs
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hc : TerminalKernelCompactness (S := S) (K := K))
    (hsub : TerminalKernelSmoothDensitySubsequence (S := S) (K := K))
    (hreal : TerminalKernelSmoothDensityRealization (S := S) (K := K)) :
    LemBrTerminalMeasuresStatement (S := S) (K := K) := by
  intro hdim hclosed
  exact ⟨hsub hdim hclosed, hreal hdim hclosed, hc,
    metrizableSpace_topology_of_closed (S := S) (K := K) h⟩

end TerminalKernelTransport

end GenericTypeI
