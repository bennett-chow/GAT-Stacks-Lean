/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CanonicalTensorNormEvolution
import RicciFlow.Geometry.Operator.HeatHessianTensorDerivative
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm

/-! # Actual heat Hessian norm evolution with canonical derivatives -/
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

/-- Exact scalar evolution of the actual Hessian square. The tensor time
and spatial derivatives are supplied by the original scalar heat solution. -/
theorem heat_hessian_norm_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let H := metricNabla0S (g t) (duSec (u t) hs)
    let Adot := hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
      bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x)
    let L := (ricciEndAt (g t) (metricRicciAt (g t) x)).toContinuousLinearMap
    let P := Adot - roughLap0SField (g t) H x + covariantEndomorphismAction0S (H x) L
    ∃ d : ℝ,
      HasDerivAt (fun r => chartHessFrobeniusSq (g r) (u r) x) d t ∧
      d - laplacian (metricCov (g t)) (g t) (chartHessFrobeniusSq (g t) (u t)) x =
        2 * inner0S (g t) x 2 P (H x) -
        2 * ∑ e : Fin n, normSq0S (g t) x 2
          (tensor0SCurry 2 x (metricNabla0S (g t) H x) (basis e)) := by
  classical
  have hs (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hr, mem_univ y⟩)
  let A : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2 :=
    fun r => if hr : r ∈ Ioo a b then metricNabla0S (g r) (duSec (u r) (hs r hr)) else 0
  have hA (r : ℝ) (hr : r ∈ Ioo a b) :
      A r = metricNabla0S (g r) (duSec (u r) (hs r hr)) := dite_eq_left hr
  have hAx (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      A r y = hessTensorAt (g r) (u r) y := by
    rw [hA r hr]
    exact metricNabla_differential_eq_hessTensorAt (g r) (u r) (hs r hr) y
  let Adot := hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
    bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x)
  have hAt (slots : Fin 2 → TangentSpace I x) :
      HasDerivAt (fun r => A r x slots) (Adot slots) t := by
    apply (heat_hessian_tensor_hasDerivAt g hflow u hu heq ht x slots).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [hAx r hr x]
  have hnorm (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      normSq0S (g r) y 2 (A r y) = chartHessFrobeniusSq (g r) (u r) y := by
    rw [hA r hr]
    exact hessSec_normSq (g r) (hs r hr) y
  obtain ⟨d, hd, he⟩ := canonical_tensor_norm_ricci_flow_evolution
    g hflow ht A x Adot hAt basis horth
  refine ⟨d, ?_, ?_⟩
  · apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (hnorm r hr x).symm
  · have hfun : (fun y => normSq0S (g t) y 2 (A t y)) =
        chartHessFrobeniusSq (g t) (u t) := funext fun y => hnorm t ht y
    rw [hfun, hA t ht] at he
    exact he

end RicciFlow.Geometry.Operator
