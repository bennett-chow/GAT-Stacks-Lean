/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWeightedHeatAcrossMetricModelDefect
import RicciFlow.VolumeDichotomy.ClosedRegularDensityLimitsOnMetricModels
import Mathlib.Topology.ExtendFrom

/-! # Canonical slice densities on the whole four-dimensional metric model -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- A bounded classical heat density off the cubic defect has a canonical smooth
representative. Its weighted Riemannian measure agrees with the original density
on every physical slice, including exceptional times. -/
theorem metric_model_smooth_representative_of_bounded_heat
    {X : Type*} [MetricSpace X] (o : X) (bad : Set X) (closed : IsClosed bad)
    (tubes : HasCubicCoordinateTubeBound o bad) (M : PointedRiemannianManifold (𝓡 4))
    (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    {J : Set ℝ} (openJ : IsOpen J) (w : ℝ → ℝ) (weight : ContDiffOn ℝ ∞ w J)
    (positive : ∀ t ∈ J, 0 < w t) (f c : C^∞⟮𝓡 4, M.M; ℝ⟯) (sign : ℝ) (u : ℝ → M.M → ℝ)
    (B : ℝ) (bound : ∀ t ∈ J, ∀ x, |u t x| ≤ B) :
    let g := M.metric
    let rhs (v : ℝ → M.M → ℝ) t x := w t * (laplacian (LeviCivita g) g (v t) x -
      sign * g.inner x (gradientFun g (v t) x) (gradientFun g f x) - c x * v t x)
    (∀ t ∈ J, ∀ x, j x ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
        HasDerivAt (fun s => u s x) (rhs u t x) t) →
    let G := (j ⁻¹' bad)ᶜ
    let v (s : ℝ) := extendFrom G (u s)
    let μ := riemannianVolumeMeasure (𝓡 4) M.M g
    ∀ t ∈ J, EqOn (v t) (u t) G ∧
      (∀ ν : Measure M.M, ν ≪ μ →
        ν.withDensity (fun x => ENNReal.ofReal (v t x)) =
          ν.withDensity (fun x => ENNReal.ofReal (u t x))) ∧
      ((∀ x ∈ G, 0 ≤ u t x) → ∀ x, 0 ≤ v t x) ∧
      ∀ x, |v t x| ≤ B ∧ ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry v) (t,x) ∧
        HasDerivAt (fun s => v s x) (rhs v t x) t := by
  intro g rhs regular G v μ
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have good : ∀ᵐ x ∂μ, x ∈ G := by
    rw [ae_iff]
    change μ (j ⁻¹' bad)ᶜᶜ = 0
    rw [compl_compl]
    exact metric_model_volume_zero_of_cubic_spatial_deletion o bad closed tubes M j hj distances
  have dense : Dense G := μ.dense_of_ae good
  have openG : IsOpen G := (closed.preimage hj.continuous).isOpen_compl
  have limits := metric_model_bounded_heat_has_regular_slice_limits o bad closed tubes M j hj
    distances openJ w weight positive f c sign u ⟨B,bound⟩ regular
  have cont (t : ℝ) (ht : t ∈ J) : Continuous (v t) := continuous_extendFrom dense (limits t ht)
  have agree (t : ℝ) (ht : t ∈ J) : EqOn (v t) (u t) G := by
    apply extendFrom_extends
    intro x hx
    exact (((regular t ht x hx).1.comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt).continuousWithinAt
  have cap (t : ℝ) (ht : t ∈ J) (x : M.M) : |v t x| ≤ B := by
    have : NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense x)
    exact le_of_tendsto (tendsto_extendFrom (limits t ht x)).abs (.of_forall (bound t ht))
  have all := metric_model_weighted_heat_across_cubic_defect o bad closed tubes M j hj distances
    openJ w weight positive f c sign v ⟨B,cap⟩ cont (by
      intro t ht x hx
      have joint : uncurry v =ᶠ[𝓝 (t,x)] uncurry u := by
        filter_upwards [(openJ.prod openG).mem_nhds (show (t,x) ∈ J ×ˢ G from ⟨ht,hx⟩)]
          with z hz
        exact agree z.1 hz.1 hz.2
      have spatial : v t =ᶠ[𝓝 x] u t := by
        filter_upwards [openG.mem_nhds hx] with y hy
        exact agree t ht hy
      have smoothU := (regular t ht x hx).1
      have smoothV := smoothU.congr_of_eventuallyEq joint
      have lap : laplacian (LeviCivita g) g (v t) x = laplacian (LeviCivita g) g (u t) x :=
        laplacian_congr_of_eventuallyEq (LeviCivita g) g
        (smoothV.comp x (contMDiffAt_const.prodMk contMDiffAt_id))
        (smoothU.comp x (contMDiffAt_const.prodMk contMDiffAt_id)) spatial
      have grad : gradientFun g (v t) x = gradientFun g (u t) x := by
        have der := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ)) spatial
        unfold gradientFun metricSharp mvfderiv
        rw [der,spatial.eq_of_nhds]
        rfl
      refine ⟨smoothV,?_⟩
      change HasDerivAt (fun s => v s x) (w t * (laplacian (LeviCivita g) g (v t) x -
        sign * g.inner x (gradientFun g (v t) x) (gradientFun g f x) - c x * v t x)) t
      rw [lap,grad,spatial.eq_of_nhds]
      apply (regular t ht x hx).2.congr_of_eventuallyEq
      filter_upwards [openJ.mem_nhds ht] with s hs
      exact agree s hs hx)
  intro t ht
  refine ⟨agree t ht,?_,?_,fun x => ⟨cap t ht x,all t ht x⟩⟩
  · intro ν ac
    exact withDensity_congr_ae (ac.ae_le (good.mono fun x hx =>
      congrArg ENNReal.ofReal (agree t ht hx)))
  · intro nonneg x
    have : NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense x)
    apply ge_of_tendsto (tendsto_extendFrom (limits t ht x))
    filter_upwards [self_mem_nhdsWithin (s := G) (a := x)] with y hy
    exact nonneg y hy

end RicciFlow.VolumeDichotomy
