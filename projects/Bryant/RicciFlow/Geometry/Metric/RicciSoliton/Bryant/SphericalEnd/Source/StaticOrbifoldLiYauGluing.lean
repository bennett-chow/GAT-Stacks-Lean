/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLiYauWeight
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLaplacian

/-! # Descent and local formulas for the heat-weighted Li--Yau quantity -/
open Set Filter Manifold Real
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Connection BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- Equality of the Li--Yau quantity on an arbitrary uniformizer with its centered value.
The spatial term uses only the test at the current time. The temporal derivative
uses the same physical point at every time. -/
theorem liYauQuantity_project (u : ℝ → X → ℝ) (t : ℝ) (hu : SmoothOnLifts A (u t))
    (hp : ∀ x, 0 < u t x) (p : X) (z : (A.chart p).Domain) :
    let q := (A.chart p).project z
    liYauQuantity (g.lift q) (fun s y => log (u s ((A.chart q).project y))) t (A.chart q).origin =
    liYauQuantity (g.lift p) (fun s y => log (u s ((A.chart p).project y))) t z := by
  let q := (A.chart p).project z
  let F : SmoothFunction A := ⟨fun x => log (u t x),
    fun x => Moser.contMDiff_log_of_pos_slice (hu x) (fun y => hp _)⟩
  have hE := g.energy_project F p z
  dsimp only [liYauQuantity]
  simp only [A.center]
  apply congrArg (· - deriv (fun s => log (u s q)) t)
  simp only [gradient_eq_gradFun]
  exact hE

/-- A jointly continuous lifted scalar descends through the spacetime product
with each open quotient projection. Only a neighborhood of the tested time is needed. -/
theorem Atlas.continuousAt_time_space_of_chart (A : Atlas X) (w : ℝ → X → ℝ) (t : ℝ) (p : X)
    (h : ContinuousAt (fun z : ℝ × (A.chart p).Domain => w z.1 ((A.chart p).project z.2))
      (t,(A.chart p).origin)) : ContinuousAt (fun z : ℝ × X => w z.1 z.2) (t,p) := by
  let F := Prod.map (@id ℝ) (A.chart p).project
  have hopen : IsOpenMap F := IsOpenMap.id.prodMap (A.chart p).open_project
  have hc : Continuous F := continuous_id.prodMap (A.chart p).continuous_project
  let y := (t,(A.chart p).origin)
  have he : F y = (t,p) := Prod.ext rfl (A.center p)
  change Tendsto _ (𝓝 (t,p)) _
  rw [← he,← hopen.map_nhds_eq hc.continuousAt,tendsto_map'_iff]
  change Tendsto (fun z : ℝ × (A.chart p).Domain => w z.1 ((A.chart p).project z.2)) (𝓝 y)
    (𝓝 (w t ((A.chart p).project (A.chart p).origin)))
  simpa only [A.center] using h.tendsto

/-- The nondrifted form of the weight gives a uniform estimate using only the first
spatial and temporal derivatives of the original positive test evolution. -/
theorem mul_liYauQuantity_log_eq {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold model ∞ M] (G : SmoothRiemannianMetric model M) {u : ℝ → M → ℝ}
    (t : ℝ) (x : M) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (u t))
    (ht : DifferentiableAt ℝ (fun s => u s x) t) (hp : 0 < u t x) :
    u t x * liYauQuantity G (fun s y => log (u s y)) t x =
      normGradSqFun G (u t) x / u t x - deriv (fun s => u s x) t := by
  unfold liYauQuantity
  rw [Moser.inner_gradientFun_log_self G (hu.mdifferentiableAt (by simp)) hp,
    (ht.hasDerivAt.log hp.ne').deriv,gradient_eq_gradFun]
  dsimp only [normGradSqFun]
  field_simp

end BryantOrbifold
