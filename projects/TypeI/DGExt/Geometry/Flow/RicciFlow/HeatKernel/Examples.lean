module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Analysis.TimeInterval.Genuine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Metric.AddCircle

/-!
# The heat kernel statements need genuine time intervals

DG's `RealTimeInterval` allows the carrier `{0, 1}` with no regular time (`twoTimes`). On that time
domain the zero function satisfies `IsHeatKernel` and `IsHeatKernelSmooth` for every flow: both
one-sided limit filters are `⊥` and both differential equations hold at isolated points. Its
measure from time `1` to time `0` is the zero measure, and it is not positive. On the flat unit
circle, a closed connected manifold, the stationary flow is a Ricci flow on `twoTimes`
(`isSolutionOn_const_of_ricciTensor_eq_zero`), so without the hypothesis
`RealTimeInterval.IsGenuine` (which `twoTimes` fails) the probability, existence/uniqueness and
positivity statements of `HeatKernel/Defs.lean` would be false.
-/

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.HeatKernelExamples

open _root_.Bundle Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (leviCivitaConnection)
open scoped _root_.Manifold ContDiff _root_.Topology

/-- The time domain with carrier `{0, 1}` and no regular time. -/
def twoTimes : RealTimeInterval where
  carrier := {0, 1}
  regular := ∅
  initial := 0
  initial_mem := by simp
  regular_subset := empty_subset _
  regular_isOpen := isOpen_empty
  regular_mem_nhds := fun h => by simp at h

theorem not_isGenuine_twoTimes : ¬ twoTimes.IsGenuine := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ twoTimes.carrier :=
    h.ordConnected.out (show (0 : ℝ) ∈ twoTimes.carrier by simp [twoTimes])
      (show (1 : ℝ) ∈ twoTimes.carrier by simp [twoTimes]) ⟨by norm_num, by norm_num⟩
  norm_num [twoTimes] at hmem

/-- Every point of `{0, 1}` is isolated in `{0, 1}`. -/
theorem nhdsWithin_diff_twoTimes {t : ℝ} :
    𝓝[twoTimes.carrier \ {t}] t = ⊥ := by
  have hfin : (twoTimes.carrier \ {t}).Finite :=
    Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) sdiff_subset
  rw [← not_neBot, ← mem_closure_iff_nhdsWithin_neBot, hfin.isClosed.closure_eq]
  simp

theorem nhdsWithin_Ioi_twoTimes {s : ℝ} : 𝓝[twoTimes.carrier ∩ Ioi s] s = ⊥ := by
  apply le_bot_iff.mp
  calc 𝓝[twoTimes.carrier ∩ Ioi s] s ≤ 𝓝[twoTimes.carrier \ {s}] s :=
        nhdsWithin_mono s (fun r hr => ⟨hr.1, fun h => by
          rw [mem_singleton_iff] at h; subst h; exact lt_irrefl _ hr.2⟩)
    _ = ⊥ := nhdsWithin_diff_twoTimes

theorem nhdsWithin_Iio_twoTimes {t : ℝ} : 𝓝[twoTimes.carrier ∩ Iio t] t = ⊥ := by
  apply le_bot_iff.mp
  calc 𝓝[twoTimes.carrier ∩ Iio t] t ≤ 𝓝[twoTimes.carrier \ {t}] t :=
        nhdsWithin_mono t (fun r hr => ⟨hr.1, fun h => by
          rw [mem_singleton_iff] at h; subst h; exact lt_irrefl _ hr.2⟩)
    _ = ⊥ := nhdsWithin_diff_twoTimes

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

theorem hasDerivWithinAt_twoTimes (f : ℝ → ℝ) (f' t : ℝ) :
    HasDerivWithinAt f f' twoTimes.carrier t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, nhdsWithin_diff_twoTimes]
  exact tendsto_bot

/-- On `twoTimes`, the zero function is a heat kernel of every flow. -/
theorem isHeatKernel_zero_twoTimes (S : SolutionOn (I := I) (M := M) twoTimes) :
    IsHeatKernel (I := I) S (fun _ _ _ _ => (0 : ℝ)) where
  sliceSmooth_left _ _ _ _ _ _ := contMDiff_const
  sliceSmooth_right _ _ _ _ _ _ := contMDiff_const
  heat_eq _ _ _ t _ _ _ := hasDerivWithinAt_twoTimes _ _ t
  heat_initial _ _ _ _ _ := by rw [nhdsWithin_Ioi_twoTimes]; exact tendsto_bot
  conj_heat_eq _ _ _ s _ _ _ := hasDerivWithinAt_twoTimes _ _ s
  conj_heat_terminal _ _ _ _ _ := by rw [nhdsWithin_Iio_twoTimes]; exact tendsto_bot

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] in
/-- On `twoTimes`, the zero function is a smooth heat kernel: there are no regular times and a
constant is continuous. -/
theorem isHeatKernelSmooth_zero_twoTimes :
    IsHeatKernelSmooth (I := I) (M := M) twoTimes (fun _ _ _ _ => (0 : ℝ)) where
  jointSmooth_left _ _ _ := contMDiffOn_const
  jointCont_left _ _ _ := continuousOn_const
  jointSmooth_right _ _ _ := contMDiffOn_const
  jointCont_right _ _ _ := continuousOn_const
  jointSmooth_all := contMDiffOn_const

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Its measure from time `1` to time `0` is the zero measure, so it is not a probability. -/
theorem conjHeatKernelMeasure_zero_twoTimes (S : SolutionOn (I := I) (M := M) twoTimes) (x : M) :
    conjHeatKernelMeasure (I := I) S (fun _ _ _ _ => (0 : ℝ)) x 1 0 = 0 := by
  rw [conjHeatKernelMeasure_of_lt S _ x (by norm_num : (0 : ℝ) < 1)]
  simp only [ENNReal.ofReal_zero]
  exact withDensity_zero

omit [CompleteSpace E] [IsManifold I 1 M] in
theorem not_isProbabilityMeasure_zero_twoTimes (S : SolutionOn (I := I) (M := M) twoTimes)
    (x : M) :
    ¬ IsProbabilityMeasure
      (conjHeatKernelMeasure (I := I) S (fun _ _ _ _ => (0 : ℝ)) x 1 0) := by
  intro h
  have h1 := h.measure_univ
  rw [conjHeatKernelMeasure_zero_twoTimes S x] at h1
  simp at h1

end General

/-- The zero function is not a positive kernel on `twoTimes` (for nonempty `M`). -/
theorem not_isHeatKernelPositive_zero_twoTimes {M : Type*} [Nonempty M] :
    ¬ IsHeatKernelPositive (M := M) twoTimes (fun _ _ _ _ => (0 : ℝ)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact lt_irrefl _ (h x 1 (by simp [twoTimes]) x 0 (by simp [twoTimes]) (by norm_num))

/-! ### A closed connected example: the flat unit circle -/

/-- `C^1` manifold structure of the unit circle (from its `C^∞` structure), used by the flow API. -/
theorem addCircle_isManifold_one : IsManifold 𝓘(ℝ, ℝ) 1 (AddCircle (1 : ℝ)) :=
  IsManifold.of_le (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)

attribute [local instance] addCircle_isManifold_one

/-- The flat metric of the unit circle is Ricci flat (dimension one). -/
theorem ricciTensor_flatMetric_eq_zero (x : AddCircle (1 : ℝ)) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
    ricciTensor AddCircle.flatMetric x v w = 0 := by
  rw [ricciTensor_apply]
  have hz : ricciEndo AddCircle.flatMetric x v w = 0 := by
    apply LinearMap.ext
    intro z
    have : CovariantDerivative.ContMDiffCovariantDerivative
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓘(ℝ, ℝ))
          AddCircle.flatMetric) ∞ :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
        (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric
    exact riemannOp_eq_zero_of_finrank_le_one (leviCivitaConnection AddCircle.flatMetric)
      (by simp) x z v w
  rw [hz, map_zero]

/-- The stationary flat circle is a Ricci flow on `twoTimes`. -/
theorem isSolutionOn_flatCircle_twoTimes :
    IsSolutionOn (SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric twoTimes) :=
  isSolutionOn_const_of_ricciTensor_eq_zero AddCircle.flatMetric
    ricciTensor_flatMetric_eq_zero twoTimes

/-- The circle is a closed connected manifold. -/
example : CompactSpace (AddCircle (1 : ℝ)) ∧ ConnectedSpace (AddCircle (1 : ℝ)) ∧
    BoundarylessManifold 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The two-time example on the flat circle: a Ricci flow on a closed connected manifold with a
smooth heat kernel (`K ≡ 0`) whose measure is not a probability and which is not positive. This
refutes the forms of the probability, existence/uniqueness and positivity statements without the
hypothesis `RealTimeInterval.IsGenuine`, which `twoTimes` fails. -/
theorem flatCircle_twoTimes_counterexample :
    IsSolutionOn (SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric twoTimes) ∧
      IsHeatKernel (I := 𝓘(ℝ, ℝ))
        (SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric twoTimes)
        (fun _ _ _ _ => (0 : ℝ)) ∧
      IsHeatKernelSmooth (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) twoTimes
        (fun _ _ _ _ => (0 : ℝ)) ∧
      (∀ x : AddCircle (1 : ℝ), ¬ IsProbabilityMeasure
        (conjHeatKernelMeasure (I := 𝓘(ℝ, ℝ))
          (SolutionOn.const (I := 𝓘(ℝ, ℝ)) AddCircle.flatMetric twoTimes)
          (fun _ _ _ _ => (0 : ℝ)) x 1 0)) ∧
      ¬ IsHeatKernelPositive (M := AddCircle (1 : ℝ)) twoTimes (fun _ _ _ _ => (0 : ℝ)) ∧
      ¬ twoTimes.IsGenuine :=
  ⟨isSolutionOn_flatCircle_twoTimes, isHeatKernel_zero_twoTimes _, isHeatKernelSmooth_zero_twoTimes,
    fun x => not_isProbabilityMeasure_zero_twoTimes _ x, not_isHeatKernelPositive_zero_twoTimes,
    not_isGenuine_twoTimes⟩

end DifferentialGeometry.RicciFlow.HeatKernelExamples
