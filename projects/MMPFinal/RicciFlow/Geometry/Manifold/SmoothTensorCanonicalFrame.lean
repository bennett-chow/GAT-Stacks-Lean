/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorTopology
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantDerivatives
import DifferentialGeometry.Tensor.RSTensor.Coordinates.BundleBasis
/-!
# Canonical coordinate frames for smooth covariant two-tensors

The frame is the actual coordinate multilinear basis transported through the
existing tensor trivialization. Its coefficients are evaluations in the tangent
coordinate frame, with an explicit finite reindexing for the `ChartFrame` API.
-/

open Bundle Set ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

noncomputable section
namespace SmoothTensorTopology
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
/-- Reindex the two tangent-coordinate slots by the tensor model dimension. -/
def coordinateIndexEquiv : (Fin 2 → CoordinateIdx (𝕜 := ℝ) E) ≃
    Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)) :=
  (continuousMultilinearMapBasis (chartModelBasis E) 2).indexEquiv
    (Module.finBasis ℝ (Tensor0SModel 2 ℝ E))
private def coordinateModelBasis : Module.Basis
    (Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) ℝ (Tensor0SModel 2 ℝ E) :=
  (continuousMultilinearMapBasis (chartModelBasis E) 2).reindex coordinateIndexEquiv
/-- The coordinate tensor basis as an actual smooth chart/frame pair. -/
def canonicalChartFrame (p : M) : ChartFrame E M :=
  let e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) p
  ⟨⟨chartAt E p, chart_mem_maximalAtlas p⟩, e.localFrame coordinateModelBasis,
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E) ∞ coordinateModelBasis⟩
/-- Canonical tensor coefficients are the actual coordinate evaluations. -/
theorem component_canonicalChartFrame (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E) :
    component (canonicalChartFrame p) (coordinateIndexEquiv a) A x =
      A x (fun j => chartBasisVecFiber (I := 𝓘(ℝ, E)) p (a j) x) := by
  let e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) p
  have hx' : x ∈ e.baseSet := hx
  have hb : (canonicalChartFrame p).isFrame.toBasisAt hx = e.basisAt coordinateModelBasis hx' := by
    ext i : 1
    exact ((canonicalChartFrame p).isFrame.toBasisAt_coe hx i).trans
      (e.localFrame_apply_of_mem_baseSet coordinateModelBasis hx')
  change ((canonicalChartFrame p).isFrame.coeff _ x) (A x) = _
  rw [(canonicalChartFrame p).isFrame.coeff_apply_of_mem hx]
  rw [hb]
  simp only [Trivialization.basisAt, Module.Basis.map_repr,
    LinearEquiv.trans_apply, coordinateModelBasis, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply,
    LinearEquiv.symm_symm]
  rw [continuousMultilinearMapBasis_repr]
  exact Tensor0SSpace.trivializationAt_apply 2 (A x) (fun j => chartModelBasis E (a j))
/-- Every point belongs to its canonical chart/frame domain. -/
theorem mem_canonicalChartFrame_source (p : M) :
    p ∈ (canonicalChartFrame (E := E) p).chart.val.source :=
  mem_chart_source E p

/-- Every canonical component jet is the genuine derivative of the coordinate evaluation. -/
theorem componentJet_canonicalChartFrame [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E) (j : ℕ)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (y : (chartAt E p).target) :
    componentJet (canonicalChartFrame p) (coordinateIndexEquiv a) j A y =
      iteratedFDerivWithin ℝ j
        (fun z => SmoothTensorCovariantDerivatives.chartComponent g p 0 A z a)
        (extChartAt 𝓘(ℝ, E) p).target y := by
  change iteratedFDerivWithin ℝ j
    (component (canonicalChartFrame p) (coordinateIndexEquiv a) A ∘ (chartAt E p).symm)
    (chartAt E p).target y = _
  have htarget : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by simp
  rw [htarget]
  apply iteratedFDerivWithin_congr _ y.prop j
  intro z hz
  exact component_canonicalChartFrame p ((chartAt E p).map_target hz) A a

end SmoothTensorTopology
