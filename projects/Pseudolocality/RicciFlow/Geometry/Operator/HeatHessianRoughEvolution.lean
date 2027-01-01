/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatHessianEvolution
import RicciFlow.Geometry.Operator.HessianRoughLaplacian
import RicciFlow.Geometry.Operator.RicciFlowConnectionVariation

/-! # Actual Hessian heat equation with Ricci derivative cancellation -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The actual Hessian heat equation under Ricci flow. All covariant
Ricci-derivative terms cancel; only curvature times Hessian and the two Ricci
slot actions remain. -/
theorem heat_hessian_rough_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (i j : Fin n) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let H := fun k l => hessFun (g t) (u t) x (basis k) (basis l)
    let R := fun k l m n => metricRm04 (g t) x
      (vec4 (basis k) (basis l) (basis m) (basis n))
    let Ric := fun k l => metricRicci (g t) x (vec2 (basis k) (basis l))
    HasDerivAt (fun r => hessFun (g r) (u r) x (basis i) (basis j))
      (roughLap0SField (g t) (metricNabla0S (g t) (duSec (u t) hs)) x
        (vec2 (basis i) (basis j)) -
        2 * (∑ e : Fin n, ∑ d : Fin n, R e i d j * H e d) -
        (∑ d : Fin n, Ric j d * H i d) - (∑ d : Fin n, Ric i d * H d j)) t := by
  classical
  let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  change HasDerivAt (fun r => hessFun (g r) (u r) x (basis i) (basis j))
    (roughLap0SField (g t) (metricNabla0S (g t) (duSec (u t) hs)) x
      (vec2 (basis i) (basis j)) -
      2 * (∑ e : Fin n, ∑ d : Fin n,
        metricRm04 (g t) x (vec4 (basis e) (basis i) (basis d) (basis j)) *
          hessFun (g t) (u t) x (basis e) (basis d)) -
      (∑ d : Fin n, metricRicci (g t) x (vec2 (basis j) (basis d)) *
        hessFun (g t) (u t) x (basis i) (basis d)) -
      (∑ d : Fin n, metricRicci (g t) x (vec2 (basis i) (basis d)) *
        hessFun (g t) (u t) x (basis d) (basis j))) t
  have hab : a < b := ht.1.trans ht.2
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  let tr : (RealTimeInterval.closed a b hab.le).RegularTime := ⟨t, ht⟩
  have hR := hessian_rough_laplacian_components S tr x basis horth (u t) hs i j
  dsimp only [S, tr, SolutionFamily.rm04] at hR
  have hV := ricci_flow_connection_variation_inner g hflow ht x
    (basis i) (basis j) (gradientFun (g t) (u t) x)
  have hdu : mvfderiv (I := I) (u t) x
      (leviCivitaVariation g t x (basis j) (basis i)) =
      -metricNablaRic (g t) x (vec3 (basis i) (basis j) (gradientFun (g t) (u t) x)) -
      metricNablaRic (g t) x (vec3 (basis j) (basis i) (gradientFun (g t) (u t) x)) +
      metricNablaRic (g t) x (vec3 (gradientFun (g t) (u t) x) (basis i) (basis j)) := by
    rw [← inner_gradientFun (g t) (u t) x,
      (g t).symm x (gradientFun (g t) (u t) x)]
    exact hV
  have hd := heat_hessian_hasDerivAt g hflow u hu heq ht x (basis i) (basis j)
  convert hd using 1
  rw [hdu]
  change roughLap0SField (g t) (metricNabla0S (g t) (duSec (u t) hs)) x
    (vec2 (basis i) (basis j)) = _ at hR
  change roughLap0SField (g t) (metricNabla0S (g t) (duSec (u t) hs)) x
    (vec2 (basis i) (basis j)) =
    hessFun (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x (basis i) (basis j) +
    metricNablaRic (g t) x (vec3 (basis i) (basis j) (gradientFun (g t) (u t) x)) +
    metricNablaRic (g t) x (vec3 (basis j) (basis i) (gradientFun (g t) (u t) x)) -
    metricNablaRic (g t) x (vec3 (gradientFun (g t) (u t) x) (basis i) (basis j)) +
    (∑ d : Fin n, metricRicci (g t) x (vec2 (basis j) (basis d)) *
      hessFun (g t) (u t) x (basis i) (basis d)) +
    (∑ d : Fin n, metricRicci (g t) x (vec2 (basis i) (basis d)) *
      hessFun (g t) (u t) x (basis d) (basis j)) +
    2 * (∑ e : Fin n, ∑ d : Fin n,
      metricRm04 (g t) x (vec4 (basis e) (basis i) (basis d) (basis j)) *
        hessFun (g t) (u t) x (basis e) (basis d)) at hR
  linarith [hR]

end RicciFlow.Geometry.Operator
