/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSmoothRow
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Row

/-! The unique smooth row represents the previously constructed L² row
of the same actual Hodge propagator. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unique smooth covector row of the actual Hodge propagator,
with the unweighted initial Riemannian-volume normalization. -/
def oneFormHeatSmoothRow (x : M) (v : TangentSpace I x) :
    Tensor0SField (I := I) (M := M) ∞ 1 :=
  (exists_unique_smooth_oneFormHeatRow g hst hg hflow x v).choose

/-- The smooth row represents the actual propagator on every smooth datum. -/
theorem oneFormHeatSmoothRow_pairing (x : M) (v : TangentSpace I x)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, inner0S (g s) y 1 (oneFormHeatSmoothRow g hst hg hflow x v y) (η y)
      ∂riemannianVolumeMeasure I M (g s)) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) :=
  (exists_unique_smooth_oneFormHeatRow g hst hg hflow x v).choose_spec.1 η

/-- The integral representation uniquely identifies the smooth row as a
pointwise covector field. -/
theorem oneFormHeatSmoothRow_unique (x : M) (v : TangentSpace I x)
    (θ : Tensor0SField (I := I) (M := M) ∞ 1)
    (hθ : ∀ η : Tensor0SField (I := I) (M := M) ∞ 1,
      (∫ y, inner0S (g s) y 1 (θ y) (η y) ∂riemannianVolumeMeasure I M (g s)) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v)) :
    θ = oneFormHeatSmoothRow g hst hg hflow x v :=
  (exists_unique_smooth_oneFormHeatRow g hst hg hflow x v).choose_spec.2 θ hθ

/-- The smooth geometric row has exactly the earlier Riesz representative
in the actual L² completion; it does not define a different propagator. -/
theorem oneFormHeatSmoothRow_toL2 (x : M) (v : TangentSpace I x) :
    SmoothCcTensor.toL2 (compactCovariantTensor (g s)
      (oneFormHeatSmoothRow g hst hg hflow x v)) =
        oneFormHeatL2Row g hst hg hflow x v := by
  apply oneFormHeatL2Row_unique
  intro S
  rw [inner_toL2_eq_integral_inner0S, compactTensorToCovariant_compactCovariantTensor,
    oneFormHeatSmoothRow_pairing]

end RicciFlow.Analysis.Heat.Evolving
