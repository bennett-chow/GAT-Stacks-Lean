/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelDerivativesOnPrescribedTrajectories
import RicciFlow.VolumeDichotomy.ClosedPhysicalHeatTermsAtOneModelPoint
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Differentiability
import RicciFlow.VolumeDichotomy.ClosedActualForwardKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedActualConjugateKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedHeatAlongPhysicalSolitonTrajectories

/-! # The two original transition equations in the unit metric at a regular model point -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology NNReal
universe u
open DifferentialGeometry.Geometry.Connection TopologicalSpace
namespace RicciFlow.VolumeDichotomy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem spatial_terms_on_native_model_chart {I : Set ℝ} {S : MetricFlowPair.{u} I}
    (φ : S.flow.RegularChart) (dim : φ.dim = 4) (t : ℝ)
    (g : SmoothRiemannianMetric (𝓡 4) M) (U : Opens M) (k : U → φ.Carrier)
    (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k) (a : ℝ) (ha : 0 < a)
    (pull : localPullMetric (φ.metric t) k hk = scaleMetric a ha (g.restrictOpen U))
    (v d : φ.Carrier → ℝ) (u f : M → ℝ) (W : ℝ) (sm : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v)
    (values : v ∘ k = fun y : U => u y.val)
    (potential : d ∘ k = fun y : U => f y.val - W) (x : U)
    (df : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f x.val) :
    sliceLaplacian φ.metric t v (k x) = a⁻¹ * laplacian (LeviCivita g) g u x.val ∧
      (φ.metric t).inner (k x) (gradientFun (φ.metric t) v (k x))
          (gradientFun (φ.metric t) d (k x)) =
        a⁻¹ * g.inner x.val (gradientFun g u x.val) (gradientFun g f x.val) ∧
      metricScalarAt (φ.metric t) (k x) = a⁻¹ * metricScalarAt g x.val := by
  have dd : MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ) d (k x) := by
    apply (hk x).mdifferentiableAt_of_comp (by simp)
    rw [potential]
    exact (df.comp x (hasMFDerivAt_subtype_val U x).mdifferentiableAt).sub mdifferentiableAt_const
  have within : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ u U := by
    have slice := sm.comp hk.contMDiff
    rw [values] at slice
    intro y hy
    exact (contMDiffAt_subtype_iff.mp (slice.contMDiffAt (x := (⟨y,hy⟩ : U)))).contMDiffWithinAt
  exact native_heat_terms_at_metric_model_point dim g (φ.metric t) U k hk a ha pull u f
    v d W values potential x isOpen_univ (mem_univ _) sm.contMDiffOn dd within df

/-- The actual forward transition integral along the prescribed native trajectory
has the fixed-metric weighted Laplacian at its regular model point. -/
theorem original_forward_kernel_rate_in_unit_metric {I : Set ℝ}
    {S : MetricFlowPair.{u} I} {ord : S.times.OrdConnected} {W t : ℝ} {z : ℝ → S.flow.SpaceTime}
    (native : HasOriginalNativeCharacteristicAt S ord 4 W z t) {H : ℝ≥0}
    (conc : S.flow.IsHConcentrated H) (past : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (dim : φ.dim = 4) (ht : t ∈ interior φ.times)
    (s : S.times) (prior : (s : ℝ) < t) (data : S.flow.Slice s → ℝ) (meas : Measurable data)
    (B : ℝ) (bound : ∀ y, ‖data y‖ ≤ B) (obs : S.flow.SpaceTime → ℝ)
    (actual : ∀ (p : S.flow.SpaceTime) (h : s < p.time), obs p = ∫ y, data y ∂S.flow.kernel
      s p.time h.le p.point)
    (g : SmoothRiemannianMetric (𝓡 4) M) (f : C^∞⟮𝓡 4, M; ℝ⟯) (U : Opens M) (k : U → φ.Carrier)
    (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k) (neg : t < 0)
    (pull : localPullMetric (φ.metric t) k hk =
      scaleMetric (-t) (neg_pos.mpr neg) (g.restrictOpen U))
    (u : ℝ → M → ℝ) (x : U) (hit : z t = φ.toSpaceTime (k x, ⟨t, interior_subset ht⟩)) :
    let v (y : φ.Carrier) := pullFun φ id obs (t,y)
    let d (y : φ.Carrier) := -Real.log (pullFun φ id (nonterminalDensity ord S.conjugate) (t,y)) -
      (4 : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W
    v ∘ k = (fun y : U => u t y.val) → d ∘ k = (fun y : U => f y.val - W) →
    (fun r => u r x.val) =ᶠ[𝓝 t] (fun r => obs (z r)) →
    HasDerivAt (fun r => u r x.val) ((-t)⁻¹ * (laplacian (LeviCivita g) g (u t) x.val -
      g.inner x.val (gradientFun g (u t) x.val) (gradientFun g f x.val))) t := by
  intro v d values potential trajectory
  obtain ⟨c,e,_,mid,pde,_⟩ := original_bounded_kernel_germ_on_prescribed_native_chart S.flow φ
    s data meas B bound obs actual ht prior
  have sm : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v := pde.sliceSmooth t (Ioo_subset_Icc_self mid)
  obtain ⟨lap,drift,_⟩ := spatial_terms_on_native_model_chart φ dim t g U k hk (-t)
    (neg_pos.mpr neg) pull v d (u t) f W sm values potential x
    (f.contMDiff.mdifferentiableAt (by simp))
  have rate := forward_kernel_derivative_on_prescribed_trajectory native conc past φ ht (k x)
    hit s prior data meas B bound obs actual
  apply (rate.congr_of_eventuallyEq trajectory).congr_deriv
  exact (congrArg₂ (· - ·) lap drift).trans (mul_sub _ _ _).symm

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The averaged ordinary kernel of the specified terminal probability has the
conjugate weighted heat derivative at the same model point in backward age. -/
theorem original_terminal_kernel_rate_in_unit_metric (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (g : SmoothRiemannianMetric (𝓡 4) M) (f : C^∞⟮𝓡 4, M; ℝ⟯) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ (W : ℝ) (b : S.times) (m : ProbabilityMeasure (S.flow.Slice b)) (z : ℝ → S.flow.SpaceTime)
      (a : ℝ) (ha : 0 < a) (_ : -a < b) (_ : HasOriginalNativeCharacteristicAt S ord 4 W z (-a))
      (φ : S.flow.RegularChart) (_ : φ.dim = 4) (ht : -a ∈ interior φ.times)
      (U : Opens M) (k : U → φ.Carrier) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k)
      (_ : localPullMetric (φ.metric (-a)) k hk = scaleMetric a ha (g.restrictOpen U))
      (u : ℝ → M → ℝ) (x : U) (_ : z (-a) = φ.toSpaceTime (k x,⟨-a,interior_subset ht⟩)),
      let avg (p : S.flow.SpaceTime) := ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ p ∂m.toMeasure
      let v (y : φ.Carrier) := pullFun φ id avg (-a,y)
      let d (y : φ.Carrier) :=
        -Real.log (pullFun φ id (nonterminalDensity ord S.conjugate) (-a,y)) -
        (4 : ℝ)/2 * Real.log (4*Real.pi*(0-(-a))) - W
      v ∘ k = (fun y : U => u a y.val) → d ∘ k = (fun y : U => f y.val - W) →
      (fun r => u r x.val) =ᶠ[𝓝 a] (fun r => avg (z (-r))) →
      HasDerivAt (fun r => u r x.val) (a⁻¹ * (laplacian (LeviCivita g) g (u a) x.val +
        g.inner x.val (gradientFun g (u a) x.val) (gradientFun g f x.val) -
        metricScalarAt g x.val * u a x.val)) a := by
  intro S ord W b m z a ha prior native φ hn ht U k hk pull u x hit avg v d values potential
    trajectory
  obtain ⟨c,e,mid,pde,_⟩ := P.original_later_probability_germ_on_prescribed_native_chart
    dim full terminal conc reg vanish good b m φ (-a) ht prior
  have sm : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v := pde.sliceSmooth (-a) (Ioo_subset_Icc_self mid)
  obtain ⟨lap,drift,scalar⟩ := spatial_terms_on_native_model_chart φ hn (-a) g U k hk a ha pull
    v d (u a) f W sm values potential x (f.contMDiff.mdifferentiableAt (by simp))
  have rate := P.original_terminal_kernel_age_derivative_on_prescribed_trajectory dim full terminal
    conc reg vanish good W b m z a prior native φ ht (k x) hit
  apply (rate.congr_of_eventuallyEq trajectory).congr_deriv
  change sliceLaplacian φ.metric (-a) v (k x) - metricScalarAt (φ.metric (-a)) (k x) * v (k x) +
    (φ.metric (-a)).inner (k x) (gradientFun (φ.metric (-a)) v (k x))
      (gradientFun (φ.metric (-a)) d (k x)) = _
  have val : v (k x) = u a x.val := congrFun values x
  rw [lap,drift,scalar,val]
  ring

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
