/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingUnconditional

/-!
# Regular charts and measures: non-vacuity

Examples for `RegularChartMeasure` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Lemma 9.19; blueprint bp919, nodes S2, BB1 and Z0).

## The shrinking round sphere

On `sphereFlow` with the identity chart `sphereChart`: the integral transfer (S2) for the
backward kernels of a point, and Chebyshev's inequality at an `H`-center (BB1).

## A `0`-dimensional regular chart over `ℝ` (Z0)

`onePointChart` is a regular chart of dimension `0` over the nondegenerate interval `ℝ`: the
identity chart of the one-point flow `onePoint univ`, with chart manifold `ℝ⁰`, chart interval
`ℝ` and the constant Euclidean metric. Condition (2) holds because parabolic balls of the
one-point flow are time intervals, so its natural topology is that of `ℝ`; (3) because `ℝ⁰` is a
point; (4) because heat flows of the one-point flow are constant in time and Laplacians on `ℝ⁰`
vanish; (5) with the constant density `1 / vol(ℝ⁰)` (the volume is positive and finite), because
the only probability measure on a point is the Dirac mass and `∂_t g = 0`. The one-point flow is
`H`-concentrated for every `H`, so it attains initial data, and
`RegularChart.kernel_eq_dirac_of_dim_eq_zero` applies with every hypothesis discharged. (The
other `0`-dimensional charts of the repository, `isolatedTimeChart` and `singleTimeChart`, live
over a single time, where Z0 is trivial.)
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

attribute [local instance] borelOf

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Non-vacuity of the integral transfer (S2)** on the shrinking round sphere: the backward
kernels `ν_{x;·}` of a point `x ∈ X_T` form a conjugate heat flow over `(-∞, T)`, and the identity
chart carries a density `v` with `ν_{x;t}(φ_t(B)) = ∫_B v_t dg_t` for every `t < T` and every
Borel `B`: Theorem 9.12(d) and `RegularChart.measure_image_slice` apply together. -/
example (T : Iio (0 : ℝ)) (x : sphereFlow.Slice T) :
    ∃ v : ℝ → sphereChart.Carrier → ℝ, ∀ (t : Iio (T : ℝ)) (B : Set sphereChart.Carrier),
      MeasurableSet B →
        ((kernelFlowFrom sphereFlow T x
          (fun _ hs => mem_Iio.2 (lt_trans (mem_Iio.1 hs) (mem_Iio.1 T.2)))
          fun _ hs => le_of_lt hs).probability t).toMeasure
            (sphereChart.slice ⟨t, mem_Iio.2 (lt_trans (mem_Iio.1 t.2) (mem_Iio.1 T.2))⟩ '' B) =
        ∫⁻ a in B, ENNReal.ofReal (v t a)
          ∂riemannianVolumeMeasure (𝓡 sphereChart.dim) sphereChart.Carrier
            (sphereChart.metric t) := by
  have hS : Iio (T : ℝ) ⊆ Iio 0 := fun _ hs => mem_Iio.2 (lt_trans (mem_Iio.1 hs) (mem_Iio.1 T.2))
  obtain ⟨v, -, hvμ, -⟩ := sphereChart.exists_conjugateDensity hS ordConnected_Iio
    (kernelFlowFrom sphereFlow T x hS fun _ hs => le_of_lt hs)
  refine ⟨v, fun t B hB => ?_⟩
  have htT : (t : ℝ) < T := t.2
  have hT0 : (T : ℝ) < 0 := T.2
  have ht0 : (t : ℝ) < 0 := htT.trans hT0
  have hacc : IsLeftAccumulationTime (Iio (0 : ℝ)) t :=
    isLeftAccumulationTime_of_ordConnected ordConnected_Iio ⟨t, ht0⟩
      ⟨⟨(t : ℝ) - 1, show (t : ℝ) - 1 < 0 by linarith⟩, show (t : ℝ) - 1 < t by linarith⟩
  exact RegularChart.measure_image_slice ht0 hacc
    (hvμ t htT ht0 ⟨((t : ℝ) + T) / 2, show ((t : ℝ) + T) / 2 < T by linarith,
      show ((t : ℝ) + T) / 2 < 0 by linarith, by linarith⟩) hB

/-- **Non-vacuity of Chebyshev's inequality at an `H`-center (BB1)** on the shrinking round
sphere, which is `H₂`-concentrated: every point has `H`-centers, and the bound applies. -/
example (s t : Iio (0 : ℝ)) (hst : s ≤ t) (x : sphereFlow.Slice t) {r : ℝ} (hr : 0 < r) :
    ∃ z : sphereFlow.Slice s, sphereFlow.kernel s t hst x (Metric.ball z r)ᶜ ≤
      ENNReal.ofReal ((bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) *
        ((t : ℝ) - s)) / ENNReal.ofReal r ^ 2 := by
  obtain ⟨z, hz⟩ := sphereFlow.exists_isHCenter isHConcentrated_sphereFlow s t hst x
  exact ⟨z, sphereFlow.kernel_compl_ball_le_of_isHCenter s t hst hz hr⟩

end Sphere

section OnePointChart

/-- `ℝ⁰`, the model of a `0`-dimensional chart. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-- `ℝ⁰` is a point. -/
private theorem subsingleton_euclideanSpace_fin_zero : Subsingleton ℝ⁰ :=
  RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero rfl

attribute [local instance] subsingleton_euclideanSpace_fin_zero

/-- Every Laplacian on `ℝ⁰` vanishes: the tangent spaces are zero. -/
private theorem laplacianAt_euclideanSpace_zero
    (G : MetricConnectionFamily (I := 𝓡 0) (M := ℝ⁰) ℝ) (t : ℝ) (f : ℝ⁰ → ℝ) (y : ℝ⁰) :
    laplacianAt G t f y = 0 := by
  have : Subsingleton (TangentSpace (𝓡 0) y) := inferInstanceAs (Subsingleton ℝ⁰)
  simp only [laplacianAt, laplacian, divergence]
  rw [Subsingleton.elim (G.connection t (gradientFun (G.metric t) f) y).toLinearMap 0, map_zero]

/-- A function constant on `[c, d] × ℝ⁰` solves the heat equation there. -/
private theorem isHeatOn_of_eq_const (G : MetricConnectionFamily (I := 𝓡 0) (M := ℝ⁰) ℝ)
    {c d : ℝ} (hcd : c ≤ d) {v : ℝ → ℝ⁰ → ℝ} {C : ℝ} (hv : ∀ t ∈ Icc c d, ∀ y, v t y = C) :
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
    rw [laplacianAt_euclideanSpace_zero]
    simp

/-- A constant solves the conjugate heat equation of the constant Euclidean metric of `ℝ⁰`. -/
private theorem isConjugateHeatOn_const (C c d : ℝ) :
    IsConjugateHeatOn (fun _ : ℝ => (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰)) c d
      fun _ _ => C where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    have htrace : traceTimeDerivMetric (𝓡 0)
        (fun _ : ℝ => (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰)) t x = 0 := by
      rw [traceTimeDerivMetric_eq]
      simp only [deriv_const]
      change ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓡 0)
        (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰) x x)⁻¹ *
          (0 : Matrix _ _ ℝ)).trace = 0
      simp
    have hlap : sliceLaplacian (fun _ : ℝ => (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰))
        t (fun _ => C) x = 0 :=
      laplacianAt_euclideanSpace_zero (leviCivitaFamily fun _ => euclideanMetric) t _ x
    rw [htrace, hlap]
    simpa using hasDerivAt_const t C

/-- Condition (2) for the one-point flow over `ℝ`: `(y, t) ↦ (t, ⋆)` is a homeomorphism from
`ℝ⁰ × ℝ` onto space-time with its natural topology. -/
private theorem isOpenEmbedding_onePoint :
    IsOpenEmbedding fun p : ℝ⁰ × (univ : Set ℝ) =>
      (⟨⟨p.2, p.2.2⟩, PUnit.unit⟩ : (onePoint (univ : Set ℝ)).SpaceTime) := by
  let e : ℝ⁰ × (univ : Set ℝ) ≃ₜ (onePoint (univ : Set ℝ)).SpaceTime :=
    { toFun := fun p => ⟨⟨p.2, p.2.2⟩, PUnit.unit⟩
      invFun := fun x => (0, x.time)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        rw [isOpen_iff_mem_nhds]
        intro p hp
        obtain ⟨r, hr, hUr⟩ := (isOpen_natural_iff _ U).1 hU _ hp
        have hr2 : (0 : ℝ) < ((r ^ 2 : ℝ≥0) : ℝ) := by
          have : (0 : ℝ) < r := hr
          simp only [NNReal.coe_pow]
          positivity
        filter_upwards [((continuous_subtype_val.comp continuous_snd).tendsto p).eventually
          (Metric.ball_mem_nhds _ hr2)] with q hq
        simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hq
        refine hUr r hr le_rfl (mem_univ _) ⟨?_, ?_, ?_⟩
        · change (p.2 : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ q.2
          linarith [hq.1]
        · change (q.2 : ℝ) ≤ p.2 + ((r ^ 2 : ℝ≥0) : ℝ)
          linarith [hq.2]
        · change ProbabilityMeasure.wassersteinOnePrimal
            (Measure.dirac PUnit.unit).toProbabilityMeasure
            (Measure.dirac PUnit.unit).toProbabilityMeasure < (r : ℝ≥0∞)
          rw [ProbabilityMeasure.wassersteinOnePrimal_self]
          exact_mod_cast hr
      continuous_invFun := continuous_const.prodMk
        (Continuous.subtype_mk (continuous_time (onePoint (univ : Set ℝ))) fun x => x.time.2) }
  exact e.isOpenEmbedding

/-- The Riemannian volume of the point `ℝ⁰`. -/
private theorem volume_euclideanSpace_zero :
    0 < ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal := by
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 0) (M := ℝ⁰) euclideanMetric
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0) (M := ℝ⁰) euclideanMetric
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty)
    isCompact_univ.measure_lt_top.ne

/-- **A `0`-dimensional regular chart over a nondegenerate interval**: the identity chart of the
one-point flow over `ℝ`, with chart manifold `ℝ⁰`, chart interval `ℝ` and the constant Euclidean
metric. -/
def onePointChart : (onePoint (univ : Set ℝ)).RegularChart where
  dim := 0
  Carrier := ℝ⁰
  times := univ
  ordConnected_times := ordConnected_univ
  times_subset := subset_rfl
  metric _ := euclideanMetric
  isRicciFlowOn :=
    { locallySmooth := fun c _ d _ _ => metricFamilyLocallySmoothOn_const _ c d
      equation := fun t _ x v w => by
        have : Subsingleton (TangentSpace (𝓡 0) x) := inferInstanceAs (Subsingleton ℝ⁰)
        have h0 : ricciTensor (I := 𝓡 0) (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰) x v w
            = 0 := by
          rw [Subsingleton.elim v 0, map_zero]
          rfl
        rw [h0, mul_zero]
        exact hasDerivWithinAt_const _ _ _ }
  slice _ _ := PUnit.unit
  isOpenEmbedding := isOpenEmbedding_onePoint
  localIsometry _ p := ⟨univ, univ_mem, fun a _ b _ => by
    rw [Subsingleton.elim a p, Subsingleton.elim b p, riemannianEDistOf_self]
    exact edist_self (α := PUnit.{1}) PUnit.unit⟩
  heat J _ hJc _ u _ v hv c hc d hd hcd := by
    refine isHeatOn_of_eq_const _ hcd (C := u.value ⟨c, hc⟩ PUnit.unit) fun t ht y => ?_
    have htJ : t ∈ J := hJc.out hc hd ht
    rw [hv t htJ y]
    exact (u.reproduction ⟨c, hc⟩ ⟨t, htJ⟩ ht.1 PUnit.unit).trans (integral_dirac _ _)
  conjugate J _ _ _ μ := by
    set κ := ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal with hκ
    have hκ0 : 0 < κ := volume_euclideanSpace_zero
    refine ⟨fun _ _ => κ⁻¹, fun _ _ _ => (inv_pos.2 hκ0).le, fun t ht => ?_,
      fun c _ d _ _ => isConjugateHeatOn_const _ c d⟩
    have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0) (M := ℝ⁰)
      euclideanMetric
    let : MeasurableSpace ℝ⁰ := borelOf ℝ⁰
    refine Measure.ext fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hsu : s = univ := eq_univ_of_forall fun a => by
      obtain ⟨b, hb⟩ := hs
      rwa [Subsingleton.elim a b]
    have hvol : riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric univ = ENNReal.ofReal κ :=
      (ENNReal.ofReal_toReal isCompact_univ.measure_lt_top.ne).symm
    rw [hsu, withDensity_apply _ MeasurableSet.univ, setLIntegral_const, hvol,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), inv_mul_cancel₀ hκ0.ne', ENNReal.ofReal_one]
    have hsub : ∀ τ, Subsingleton ((onePoint (univ : Set ℝ)).Slice τ) :=
      fun _ => inferInstanceAs (Subsingleton PUnit.{1})
    refine (Measure.comap_apply _ (Function.injective_of_subsingleton _)
      (fun _ _ => (hsub _).set_cases (p := MeasurableSet) .empty .univ _) _
        MeasurableSet.univ).trans ?_
    have h1 : ((fun _ : ℝ⁰ => (PUnit.unit : PUnit.{1})) '' univ) = univ :=
      image_univ_of_surjective fun _ => ⟨0, rfl⟩
    exact (congrArg (fun A => (μ.probability ⟨t, ht⟩).toMeasure A) h1).trans measure_univ


/-- Every real time is a left-accumulation time of `ℝ`. -/
private theorem isLeftAccumulationTime_univ (t : ℝ) : IsLeftAccumulationTime (univ : Set ℝ) t :=
  fun ε hε => ⟨t - ε / 2, mem_univ _, by linarith, by linarith⟩

/-- `onePointChart` has dimension `0`, and its interval is the nondegenerate interval `ℝ`. -/
example : onePointChart.dim = 0 ∧ onePointChart.times = univ :=
  ⟨rfl, rfl⟩

/-- **Non-vacuity of Z0** (`RegularChart.kernel_eq_dirac_of_dim_eq_zero`): along the
`0`-dimensional regular chart `onePointChart` over `ℝ`, the one-point flow attains initial data
(it is `H`-concentrated, `initialDataAttainment_of_isHConcentrated`), and the backward kernel of
`φ_{t₂}(p)` at time `t₁ ≤ t₂` is the Dirac mass at `φ_{t₁}(p)`. -/
example (t₁ t₂ : (univ : Set ℝ)) (h₁₂ : t₁ ≤ t₂) (p : onePointChart.Carrier) :
    (onePoint (univ : Set ℝ)).kernel t₁ t₂ h₁₂ (onePointChart.slice ⟨t₂, trivial⟩ p) =
      Measure.dirac (onePointChart.slice ⟨t₁, trivial⟩ p) :=
  onePointChart.kernel_eq_dirac_of_dim_eq_zero
    (initialDataAttainment_of_isHConcentrated (onePoint_isHConcentrated _ 0)) rfl trivial trivial
    (isLeftAccumulationTime_univ t₁) h₁₂ p

/-- **Non-vacuity of Z0 for `H`-concentrated flows**
(`RegularChart.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated`) on `onePointChart`. -/
example (H : ℝ≥0) (t₁ t₂ : (univ : Set ℝ)) (h₁₂ : t₁ ≤ t₂) (p : onePointChart.Carrier) :
    (onePoint (univ : Set ℝ)).kernel t₁ t₂ h₁₂ (onePointChart.slice ⟨t₂, trivial⟩ p) =
      Measure.dirac (onePointChart.slice ⟨t₁, trivial⟩ p) :=
  onePointChart.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated (onePoint_isHConcentrated _ H)
    rfl trivial trivial (isLeftAccumulationTime_univ t₁) h₁₂ p

end OnePointChart

end Bamler.MetricFlow

end
