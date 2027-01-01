/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssembly
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of the chart assembly of Lemma 9.23

Examples for `Lemma923ChartAssembly` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23, the paragraph after Claim 9.23.8; Definition 9.11),
on the `0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` and its
limit maps (`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_heatField`, `pointRealization_conjugateField`: **the hypotheses
  `KernelExtension.HeatField` and `KernelExtension.ConjugateField` of the assembly hold** for every
  extension of every limit map of `pointRealization`: heat flows of the one-point flow are
  constant in time and Laplacians on a manifold modelled on `ℝ⁰` vanish; the pull-back of a
  conjugate heat flow is the constant density `1 / vol(M')`, and the limit metric is constant in
  time.
- `pointRealization_toRegularChart`: an extension exists, `φ_∞` is a regular chart of dimension `0`
  over the window `(-1/2, 1/2)` through `x_∞`, `x_∞` is a regular point with a chart of dimension
  `0`, the image of `φ_∞` lies in the regular part and the regular part is a neighbourhood of
  `x_∞`.

In dimension `0` all distances and curvatures vanish, so these examples show that the hypotheses
of the assembly are jointly satisfiable (with `HeatField` and `ConjugateField` discharged, not
assumed); they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- `ℝ⁰`, the model of the `0`-dimensional example. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

section FinZero

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ⁰ N] [IsManifold (𝓡 0) ∞ N]

/-- Every Laplacian on a manifold modelled on `ℝ⁰` vanishes: the tangent spaces are points. -/
theorem laplacianAt_eq_zero_of_fin_zero (G : MetricConnectionFamily (I := 𝓡 0) (M := N) ℝ)
    (t : ℝ) (f : N → ℝ) (y : N) : laplacianAt G t f y = 0 := by
  have : Subsingleton (TangentSpace (𝓡 0) y) :=
    RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero rfl
  simp only [laplacianAt, laplacian, divergence]
  rw [Subsingleton.elim (G.connection t (gradientFun (G.metric t) f) y).toLinearMap 0, map_zero]

/-- On a manifold modelled on `ℝ⁰`, a function constant on `[c, d] × N` solves the heat equation
there. -/
theorem isHeatOn_of_eq_const_of_fin_zero (G : MetricConnectionFamily (I := 𝓡 0) (M := N) ℝ)
    {c d : ℝ} (hcd : c ≤ d) {v : ℝ → N → ℝ} {C : ℝ} (hv : ∀ t ∈ Icc c d, ∀ y, v t y = C) :
    IsHeatOn (RealTimeInterval.closed c d hcd) G v where
  jointSmooth := contMDiffOn_const.congr fun q hq => hv q.1 (Ioo_subset_Icc_self hq.1) q.2
  jointCont := continuousOn_const.congr fun q hq => hv q.1 hq.1 q.2
  sliceSmooth t ht := by
    rw [show v t = fun _ => C from funext (hv t ht)]
    exact contMDiff_const
  equation t ht x := by
    have h : (fun s => v s x) =ᶠ[𝓝 t] fun _ => C :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => hv s hs x
    convert (hasDerivAt_const t C).congr_of_eventuallyEq h using 1
    rw [laplacianAt_eq_zero_of_fin_zero]
    simp

/-- On a manifold modelled on `ℝ⁰`, a constant solves the conjugate heat equation of a metric
constant in time. -/
theorem isConjugateHeatOn_const_of_fin_zero (G : SmoothRiemannianMetric (𝓡 0) N) (C c d : ℝ) :
    IsConjugateHeatOn (fun _ : ℝ => G) c d fun _ _ => C where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    have htrace : traceTimeDerivMetric (𝓡 0) (fun _ : ℝ => G) t x = 0 := by
      rw [traceTimeDerivMetric_eq]
      simp only [deriv_const]
      change ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓡 0) G x x)⁻¹ *
        (0 : Matrix _ _ ℝ)).trace = 0
      simp
    have hlap : sliceLaplacian (fun _ : ℝ => G) t (fun _ => C) x = 0 :=
      laplacianAt_eq_zero_of_fin_zero (leviCivitaFamily fun _ => G) t _ x
    rw [htrace, hlap]
    simpa using hasDerivAt_const t C

end FinZero

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- The (time-independent) chart metric `g'|M'` of `pointRealization`. -/
abbrev pointChartMetric : SmoothRiemannianMetric (𝓡 0) pointRealization.spaceOpens :=
  (pointRealization.limitMetric 0).restrictOpen pointRealization.spaceOpens

/-- `M'` of `pointRealization` is a point (a local instance, R-AIR11 A6). -/
local instance : Subsingleton pointRealization.spaceOpens :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := pointLimit.domain) a.1 b.1)⟩

/-- The volume of `M'` of `pointRealization` is positive and finite. -/
theorem pointRealization_volume_pos :
    0 < ((riemannianVolumeMeasure (𝓡 0) pointRealization.spaceOpens pointChartMetric)
      univ).toReal := by
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 0)
    (M := pointRealization.spaceOpens) pointChartMetric
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0)
    (M := pointRealization.spaceOpens) pointChartMetric
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _
    ⟨⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩, mem_univ _⟩)
    (Set.subsingleton_of_subsingleton.isCompact.measure_lt_top).ne

variable {Φ : LimitMap pointRealization} {Cs : ℝ}

/-- **`HeatField` holds for `pointRealization`** (Definition 9.11(4) for `φ_∞`, discharged):
heat flows of the one-point flow are constant in time (the kernels are point masses), so the
pulled-back function is constant on `[c, d] × M'`, and Laplacians on `M'` (modelled on `ℝ⁰`)
vanish. -/
theorem pointRealization_heatField (X : KernelExtension Φ Cs) : X.HeatField := by
  intro J' _ hJc _ u _ v hv c hc d hd hcd
  refine isHeatOn_of_eq_const_of_fin_zero _ hcd (C := u.value ⟨c, hc⟩ PUnit.unit)
    fun w hw y => ?_
  have hwJ : w ∈ J' := hJc.out hc hd hw
  rw [hv w hwJ y]
  exact (u.reproduction ⟨c, hc⟩ ⟨w, hwJ⟩ hw.1 PUnit.unit).trans (integral_dirac _ _)

/-- **`ConjugateField` holds for `pointRealization`** (Definition 9.11(5) for `φ_∞`, discharged):
the pull-back of every conjugate heat flow is the constant density `1 / vol(M')` (the slices and
`M'` are points, and the only probability measure on a point is the point mass), and a constant
solves the conjugate heat equation of the time-independent metric `g'|M'` of dimension `0`. -/
theorem pointRealization_conjugateField (X : KernelExtension Φ Cs) : X.ConjugateField := by
  intro J' hJ _ _ μ
  set κ := ((riemannianVolumeMeasure (𝓡 0) pointRealization.spaceOpens pointChartMetric)
    univ).toReal with hκ
  have hκ0 : 0 < κ := pointRealization_volume_pos
  refine ⟨fun _ _ => κ⁻¹, fun _ _ _ => (inv_pos.2 hκ0).le, fun w hw => ?_,
    fun c _ d _ _ => isConjugateHeatOn_const_of_fin_zero pointChartMetric _ c d⟩
  have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0)
    (M := pointRealization.spaceOpens) pointChartMetric
  change _ = (riemannianVolumeMeasure (𝓡 0) pointRealization.spaceOpens
    pointChartMetric).withDensity fun _ => ENNReal.ofReal κ⁻¹
  refine Measure.ext fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hsu : s = univ := eq_univ_of_forall fun a => by
    obtain ⟨b, hb⟩ := hs
    rwa [Subsingleton.elim a b]
  have hvol : riemannianVolumeMeasure (𝓡 0) pointRealization.spaceOpens pointChartMetric univ =
      ENNReal.ofReal κ :=
    (ENNReal.ofReal_toReal
      (Set.subsingleton_of_subsingleton.isCompact.measure_lt_top).ne).symm
  rw [hsu, withDensity_apply _ MeasurableSet.univ, setLIntegral_const, hvol,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), inv_mul_cancel₀ hκ0.ne', ENNReal.ofReal_one]
  have hsub : ∀ τ, Subsingleton (pointPair.flow.Slice τ) :=
    fun _ => inferInstanceAs (Subsingleton PUnit.{1})
  refine (Measure.comap_apply _ (Function.injective_of_subsingleton _)
    (fun _ _ => (hsub _).set_cases (p := MeasurableSet) .empty .univ _) _
      MeasurableSet.univ).trans ?_
  have h1 : ((fun y : pointRealization.spaceOpens =>
      X.map w (hJ hw) ⟨y.1, y.2⟩) '' univ) = univ :=
    eq_univ_of_forall fun z =>
      ⟨⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩,
        mem_univ _, Subsingleton.elim (h := hsub _) _ _⟩
  exact (congrArg (fun B => (μ.probability ⟨w, hw⟩).toMeasure B) h1).trans measure_univ

/-- **The chart assembly for `pointRealization`, with every hypothesis discharged**: an extension
`X` of the limit maps exists, and with `HeatField` and `ConjugateField` proved above, `φ_∞` is a
regular chart of dimension `0` over the window `(-1/2, 1/2)` through `x_∞`; `x_∞` is a regular
point with a chart of dimension `0`; the image `U` of `φ_∞` lies in the regular part, which is a
neighbourhood of `x_∞`. -/
theorem pointRealization_toRegularChart :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        (X.toRegularChart hheat hconj).dim = 0 ∧
        (X.toRegularChart hheat hconj).times = Ioo (-1 / 2) (1 / 2) ∧
        (X.toRegularChart hheat hconj).toSpaceTime
            (ULift.up ⟨⟨pointLimit.center, pointLimit.center_mem⟩,
              pointRealization.center_mem_space⟩, ⟨_, pointRealization.time_mem⟩) =
          basePoint ∧
        pointPair.flow.IsRegularPoint basePoint ∧ pointPair.flow.HasLocalDimension basePoint 0 ∧
        range X.toSpaceTime ⊆ pointPair.flow.regularPart ∧
        pointPair.flow.regularPart ∈ 𝓝 basePoint := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat := pointRealization_heatField X
  have hconj := pointRealization_conjugateField X
  exact ⟨Φ, Cs, X, hheat, hconj, X.toRegularChart_dim hheat hconj,
    X.toRegularChart_times hheat hconj, X.toRegularChart_toSpaceTime_center hheat hconj,
    X.isRegularPoint_xInf hheat hconj, X.hasLocalDimension_xInf hheat hconj,
    X.range_toSpaceTime_subset_regularPart hheat hconj, X.regularPart_mem_nhds_xInf hheat hconj⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
