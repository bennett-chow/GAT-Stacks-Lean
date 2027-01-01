/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSolitonKernelNativeValues
import RicciFlow.VolumeDichotomy.ClosedPrescribedKernelEquationsInUnitMetric

/-! # Both rates for the actual soliton-coordinate kernel tests -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On a whole moving metric overlap the actual forward transition, with its
prescribed original datum, has the fixed-metric drift Laplacian rate. -/
theorem actual_soliton_forward_rate_on_metric_overlap
    (full : Q.times = Iic 0) (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) (W : ℝ) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ (s : ↥(Q.times ∩ Iio (0 : ℝ))) (data : (tangentNegativeFlow Q).Slice s → ℝ)
      (_ : Continuous data) (B : ℝ) (_ : ∀ y, |data y| ≤ B)
      (t : ℝ) (neg : t < 0) (_ : (s : ℝ) < t)
      (U : TopologicalSpace.Opens M.M) (x : U) (z : ℝ → S.flow.SpaceTime)
      (_ : ∀ r : ↥(Q.times ∩ Iio (0 : ℝ)),
        z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x.val)⟩)
      (_ : HasOriginalNativeCharacteristicAt S ord 4 W z t)
      (φ : S.flow.RegularChart) (_ : φ.dim = 4) (ht : t ∈ interior φ.times)
      (k : U → φ.Carrier) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k)
      (_ : localPullMetric (φ.metric t) k hk =
        scaleMetric (-t) (neg_pos.mpr neg) (M.metric.restrictOpen U))
      (_ : ∀ y : U, φ.toSpaceTime (k y,⟨t,interior_subset ht⟩) =
        ⟨⟨t,neg,full.ge neg.le⟩,A.phiInv ⟨t,full.ge neg.le,neg⟩ (j y.val)⟩)
      (_ : (fun y : U => -Real.log
        (pullFun φ id (nonterminalDensity ord S.conjugate) (t,k y)) -
        (4 : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W) = fun y => f y.val - W),
      let u := solitonForwardTransition A j s data
      HasDerivAt (fun r => u r x.val) ((-t)⁻¹ *
        (laplacian (LeviCivita M.metric) M.metric (u t) x.val -
          M.metric.inner x.val (gradientFun M.metric (u t) x.val)
            (gradientFun M.metric f x.val))) t := by
  intro S ord s data cont B bound t neg prior U x z orbit native φ dim ht k hk pull
    chart potential u
  let obs := P.originalNativeForwardObservable s data
  have actual (p : S.flow.SpaceTime) (h : (⟨s,s.2.2,s.2.1⟩ : S.times) < p.time) :
      obs p = ∫ y, data y ∂S.flow.kernel ⟨s,s.2.2,s.2.1⟩ p.time h.le p.point := by
    have before : (s : ℝ) < (p.time : ℝ) := h
    simp only [obs,originalNativeForwardObservable,dite_eq_left before]
    rfl
  have values : (fun y : φ.Carrier => pullFun φ id obs (t,y)) ∘ k =
      fun y : U => u t y.val := by
    funext y
    change pullFun φ id obs (t,k y) = u t y.val
    simp only [SmoothConvergence.pullFun,dite_eq_left (interior_subset ht),id_eq]
    rw [chart y]
    exact (P.actual_soliton_forward_native_value A j s data
      ⟨t,full.ge neg.le,neg⟩ prior y.val).symm
  have hit : z t = φ.toSpaceTime (k x,⟨t,interior_subset ht⟩) :=
    (orbit ⟨t,full.ge neg.le,neg⟩).trans (chart x).symm
  exact original_forward_kernel_rate_in_unit_metric native
    (IsHConcentrated.restrict Q.flow conc inter_subset_right) inter_subset_left φ dim ht
    ⟨s,s.2.2,s.2.1⟩ prior data cont.measurable B
    (fun y => by simpa only [Real.norm_eq_abs] using bound y)
    obs actual M.metric f U k hk neg pull u x hit values potential
    (P.actual_soliton_forward_native_germ full A j s data x.val z orbit neg prior)

/-- The arbitrary terminal probability is retained, and reversing physical time
produces the positive drift and negative scalar-curvature terms in age. -/
theorem actual_soliton_terminal_rate_on_metric_overlap
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) (W : ℝ) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ (b : ↥(Q.times ∩ Iio (0 : ℝ))) (law : ProbabilityMeasure ((tangentNegativeFlow Q).Slice b))
      (a : ℝ) (age : 0 < a) (_ : -a < b)
      (U : TopologicalSpace.Opens M.M) (x : U) (z : ℝ → S.flow.SpaceTime)
      (_ : ∀ r : ↥(Q.times ∩ Iio (0 : ℝ)),
        z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x.val)⟩)
      (_ : HasOriginalNativeCharacteristicAt S ord 4 W z (-a))
      (φ : S.flow.RegularChart) (_ : φ.dim = 4) (ht : -a ∈ interior φ.times)
      (k : U → φ.Carrier) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k)
      (_ : localPullMetric (φ.metric (-a)) k hk = scaleMetric a age (M.metric.restrictOpen U))
      (_ : ∀ y : U, φ.toSpaceTime (k y,⟨-a,interior_subset ht⟩) =
        ⟨⟨-a,neg_neg_of_pos age,full.ge (neg_nonpos.mpr age.le)⟩,
          A.phiInv ⟨-a,full.ge (neg_nonpos.mpr age.le),neg_neg_of_pos age⟩ (j y.val)⟩)
      (_ : (fun y : U => -Real.log
        (pullFun φ id (nonterminalDensity ord S.conjugate) (-a,k y)) -
        (4 : ℝ)/2 * Real.log (4*Real.pi*(0-(-a))) - W) = fun y => f y.val - W),
      let u := solitonTerminalAverage A j b law
      HasDerivAt (fun r => u r x.val) (a⁻¹ *
        (laplacian (LeviCivita M.metric) M.metric (u a) x.val +
          M.metric.inner x.val (gradientFun M.metric (u a) x.val)
            (gradientFun M.metric f x.val) - metricScalarAt M.metric x.val * u a x.val)) a := by
  intro S ord b law a age prior U x z orbit native φ hd ht k hk pull chart potential u
  let avg (p : S.flow.SpaceTime) :=
    ∫ y, S.flow.regularPartHeatKernel ⟨⟨b,b.2.2,b.2.1⟩,y⟩ p ∂law.toMeasure
  have values : (fun y : φ.Carrier => pullFun φ id avg (-a,y)) ∘ k =
      fun y : U => u a y.val := by
    funext y
    change pullFun φ id avg (-a,k y) = u a y.val
    simp only [SmoothConvergence.pullFun,dite_eq_left (interior_subset ht),id_eq]
    rw [chart y]
    simpa only [neg_neg] using (P.actual_soliton_terminal_native_value full A j b
      ⟨-a,full.ge (neg_nonpos.mpr age.le),neg_neg_of_pos age⟩ law y.val).symm
  have hit : z (-a) = φ.toSpaceTime (k x,⟨-a,interior_subset ht⟩) :=
    (orbit ⟨-a,full.ge (neg_nonpos.mpr age.le),neg_neg_of_pos age⟩).trans (chart x).symm
  exact P.original_terminal_kernel_rate_in_unit_metric dim full terminal conc reg vanish good
    M.metric f W ⟨b,b.2.2,b.2.1⟩ law z a age prior native φ hd ht U k hk pull
    u x hit values potential
    (P.actual_soliton_terminal_native_germ full A j b law x.val z orbit age)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
