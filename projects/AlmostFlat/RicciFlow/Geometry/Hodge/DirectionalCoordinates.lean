/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
import RicciFlow.Geometry.Hodge.FrameDerivative
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization

/-!
# Actual directional derivatives in Euclidean chart coordinates

The tangent field is expressed using the actual tangent-bundle trivialization
and the pinned model-to-Euclidean linear equivalence. Its coefficient function
is smooth on the chart target, and scalar differentiation is the finite sum of
these coefficients times the actual Euclidean partials. No compatibility of the
model norm with a Riemannian metric is assumed.

The final identity differentiates the actual finite partition of unity. This
permits first-order Sobolev localization without dividing by a cutoff.
-/
noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Hodge
open Tensor.Coordinates Geometry.Connection Integral.Measure Analysis.Sobolev.Chart
open _root_.DifferentialGeometry.Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual Euclidean coordinates of a tangent field in a fixed chart. -/
def vectorFieldInChart (a : M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : EuclN) : EuclN :=
  toEuclidean (chartESectionRepr a Y ((extChartAt I a).symm (toEuclidean.symm y)))

/-- Smooth tangent fields have smooth coordinate coefficients on the chart target. -/
theorem vectorFieldInChart_contDiffOn (a : M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContDiffOn ℝ ∞ (vectorFieldInChart a Y) (chartTargetEuclid (I := I) a) := by
  have hY : ContMDiffOn I 𝓘(ℝ, E) ∞ (chartESectionRepr a Y)
      (trivializationAt E (TangentSpace I) a).baseSet := by
    intro x hx
    exact ((contMDiffAt_section_iff_chartE I a Y hx).mp Y.contMDiff.contMDiffAt).contMDiffWithinAt
  have hcomp := hY.comp (contMDiffOn_extChartAt_symm (I := I) a)
    (fun _ hy => extChartAt_symm_mem_trivializationAt_baseSet a hy)
  have hpre : ContDiffOn ℝ ∞
      ((chartESectionRepr a Y ∘ (extChartAt I a).symm) ∘ (toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) a) :=
    hcomp.contDiffOn.comp (toEuclidean (E := E)).symm.contDiff.contDiffOn
    (fun y hy => by
      rcases hy with ⟨z, hz, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz)
  exact (toEuclidean (E := E)).contDiff.comp_contDiffOn hpre

/-- The actual scalar directional derivative is the coordinate first-order expression. -/
theorem directionalDerivative_eq_chart_sum [I.Boundaryless] (a : M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) a) :
    directionalDerivative Y f ((extChartAt I a).symm (toEuclidean.symm y)) =
      ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j *
        fderiv ℝ (fun z => f ((extChartAt I a).symm (toEuclidean.symm z))) y
          (EuclideanSpace.single j 1) := by
  classical
  let x := (extChartAt I a).symm (toEuclidean.symm y)
  have ht : (toEuclidean (E := E)).symm y ∈ (extChartAt I a).target := by
    rcases hy with ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hx : x ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target ht
  have hi : extChartAt I a x ∈ interior ((extChartAt I a).target) := by
    rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
    exact (extChartAt I a).map_source (by simpa only [extChartAt_source] using hx)
  have h := mfderiv_scalar_eq_chart_fderiv I a f hx hi
    (f.contMDiff.mdifferentiable (by simp) x) (Y x)
  have hfd : DifferentiableAt ℝ (f ∘ (extChartAt I a).symm) (toEuclidean.symm y) := by
    apply (((show ContMDiffOn I 𝓘(ℝ) ∞ f Set.univ from f.contMDiff.contMDiffOn).comp
      (contMDiffOn_extChartAt_symm (I := I) a)
      (fun _ _ => Set.mem_univ _)).contDiffOn.differentiableOn (by simp)).differentiableAt
    exact (isOpen_extChartAt_target (I := I) a).mem_nhds ht
  have hc := fderiv_comp y hfd (toEuclidean (E := E)).symm.differentiableAt
  have hv : vectorFieldInChart a Y y =
      ∑ j : Fin (Module.finrank ℝ E), vectorFieldInChart a Y y j •
        EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  change mvfderiv I f x (Y x) = _
  rw [h]
  rw [(extChartAt I a).right_inv ht]
  have he : fderiv ℝ (fun z => f ((extChartAt I a).symm (toEuclidean.symm z))) y
      (vectorFieldInChart a Y y) =
      fderiv ℝ (f ∘ (extChartAt I a).symm) (toEuclidean.symm y)
        (trivToE I a x (Y x)) := by
    rw [show (fun z => f ((extChartAt I a).symm (toEuclidean.symm z))) =
      (f ∘ (extChartAt I a).symm) ∘ (toEuclidean (E := E)).symm from rfl, hc]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
    change (fderiv ℝ (f ∘ (extChartAt I a).symm) (toEuclidean.symm y))
      ((toEuclidean (E := E)).symm (toEuclidean (chartESectionRepr a Y x))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, chartE_section_repr_eq_trivToE]
  rw [← he]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Differentiation commutes with the actual finite partition-of-unity decomposition. -/
theorem directionalDerivative_eq_sum_pou [T2Space M] [CompactSpace M]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    directionalDerivative Y f x =
      ∑ a ∈ chartAtlasPOUFinset (I := I) (M := M),
        directionalDerivative Y ((chartAtlasPOU I M a : C^∞⟮I, M; ℝ⟯) * f) x := by
  classical
  let S := chartAtlasPOUFinset (I := I) (M := M)
  have he : (f : M → ℝ) =
      fun y => ∑ a ∈ S, (chartAtlasPOU I M a : C^∞⟮I, M; ℝ⟯) y * f y := by
    funext y
    rw [← Finset.sum_mul, chartAtlasPOU_finset_sum_eq_one, one_mul]
  change mvfderiv I f x (Y x) = _
  conv_lhs => rw [he]
  exact mvfderiv_finset_sum_apply_at S _ (Y x)
    (fun a _ => (chartAtlasPOU I M a : C^∞⟮I, M; ℝ⟯).mdifferentiableAt.mul
      f.mdifferentiableAt)
end DifferentialGeometry.Geometry.Hodge

