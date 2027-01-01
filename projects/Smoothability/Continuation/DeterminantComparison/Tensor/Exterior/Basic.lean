/-
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
Coauthors: Jack McCarthy
-/
import Continuation.DeterminantCurvature.Tensor.Exterior.ExteriorDerivative
import Continuation.DeterminantComparison.Tensor.Exterior.SectionValues

/-! # Linearity and square-zero for the original exterior derivative

Selected from the fixed differential-geometry donor. The operator and section carrier are
the existing preserved definitions from `DeterminantCurvature`. No wedge or Leibniz closure
is imported. This staging file has not been compiled.
-/

noncomputable section


open Bundle Set ContinuousAlternatingMap Function Filter
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {k : ℕ}

/-- Evaluation of the already preserved exterior derivative in its defining chart.
This merely exposes the original private raw definition across the selected module boundary. -/
private theorem exteriorDerivativeAt_chartFormula [BoundarylessManifold IM M]
    (α : DifferentialForm IM M k) (x : M) :
    exteriorDerivativeAt α x =
      (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x).symmL ℝ x
        (extDeriv (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x
            ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2)
          ((extChartAt IM x) x)) := rfl

theorem exteriorDerivative_add [BoundarylessManifold IM M] (α β : DifferentialForm IM M k) :
    exteriorDerivative (α + β) = exteriorDerivative α + exteriorDerivative β := by
  apply ContMDiffSection.ext
  intro x
  have hα : DifferentiableAt ℝ (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2)
      ((extChartAt IM x) x) := by
    have hmem : (extChartAt IM x) x ∈ interior ((extChartAt IM x).target) :=
      (ModelWithCorners.isInteriorPoint_iff (I := IM)).1
        (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
    exact ((localRep_contDiffOn α x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hmem)).differentiableAt (by norm_num)
  have hβ : DifferentiableAt ℝ (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, β ((extChartAt IM x).symm y)⟩).2)
      ((extChartAt IM x) x) := by
    have hmem : (extChartAt IM x) x ∈ interior ((extChartAt IM x).target) :=
      (ModelWithCorners.isInteriorPoint_iff (I := IM)).1
        (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
    exact ((localRep_contDiffOn β x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hmem)).differentiableAt (by norm_num)
  change exteriorDerivativeAt (α + β) x = exteriorDerivativeAt α x + exteriorDerivativeAt β x
  rw [exteriorDerivativeAt_chartFormula, exteriorDerivativeAt_chartFormula,
    exteriorDerivativeAt_chartFormula]
  have hsum : (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
            (α + β) ((extChartAt IM x).symm y)⟩).2) =
      (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) +
        (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
              β ((extChartAt IM x).symm y)⟩).2) := by
    funext y
    let z : M := (extChartAt IM x).symm y
    rw [add_apply]
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨z, α z + β z⟩).2 =
      (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨z, α z⟩).2 +
        (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨z, β z⟩).2
    rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x)
      (x := z)
      (L := α z + β z),
      continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x)
        (x := z)
      (L := α z),
      continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x)
        (x := z)
      (L := β z)]
    rfl
  rw [hsum, extDeriv_add hα hβ]
  rw [map_add]

theorem exteriorDerivative_smul [BoundarylessManifold IM M] (c : ℝ) (α : DifferentialForm IM M k) :
    exteriorDerivative (c • α) = c • exteriorDerivative α := by
  apply ContMDiffSection.ext
  intro x
  change exteriorDerivativeAt (c • α) x = c • exteriorDerivativeAt α x
  rw [exteriorDerivativeAt_chartFormula, exteriorDerivativeAt_chartFormula]
  have hsmul : (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
            (c • α) ((extChartAt IM x).symm y)⟩).2) =
      c • (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) := by
    funext y
    let z : M := (extChartAt IM x).symm y
    rw [smul_apply]
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨z, c • α z⟩).2 =
      c • (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨z, α z⟩).2
    rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x)
      (x := z)
      (L := c • α z),
      continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x)
        (x := z)
      (L := α z)]
    rfl
  rw [hsmul, extDeriv_smul, map_smul]

noncomputable def exteriorDerivativeLinearMap [BoundarylessManifold IM M] (k : ℕ) :
    DifferentialForm IM M k →ₗ[ℝ] DifferentialForm IM M (k + 1) :=
  { toFun := exteriorDerivative
    map_add' := exteriorDerivative_add
    map_smul' := exteriorDerivative_smul }

theorem exteriorDerivative_sq [BoundarylessManifold IM M] (α : DifferentialForm IM M k) :
    exteriorDerivative (exteriorDerivative α) = 0 := by
  apply ContMDiffSection.ext
  intro x
  let e := trivializationAt (EM [⋀^Fin (k + 2)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 2)) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ)) x
  have hmem : (extChartAt IM x) x ∈ interior ((extChartAt IM x).target) :=
    (ModelWithCorners.isInteriorPoint_iff (I := IM)).1
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
  have hrep : ContDiffAt ℝ ∞ (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2)
      ((extChartAt IM x) x) :=
    (localRep_contDiffOn α x).contDiffAt (mem_interior_iff_mem_nhds.mp hmem)
  have hdrep : ContDiffAt ℝ ∞ (fun y : EM => extDeriv (fun y : EM =>
      (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) y)
      ((extChartAt IM x) x) := by
    have hdOn : ContDiffOn ℝ ∞ (fun y : EM => extDeriv (fun y : EM =>
        (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2) y)
        (interior ((extChartAt IM x).target)) := by
      exact contDiffOn_extDeriv_infty (fun y : EM => (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y, α ((extChartAt IM x).symm y)⟩).2)
        ((localRep_contDiffOn α x).mono (by intro y hy; exact interior_subset hy)) isOpen_interior
    exact hdOn.contDiffAt (mem_interior_iff_mem_nhds.mp
      (mem_interior.mpr ⟨interior ((extChartAt IM x).target),
        subset_rfl, isOpen_interior, hmem⟩))
  have hdd : extDeriv (fun y : EM => (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
            exteriorDerivativeAt α ((extChartAt IM x).symm y)⟩).2)
      ((extChartAt IM x) x) = 0 := by
    have hloc := exteriorDerivative_localRepresentation (IM := IM) (M := M) (α := α)
      (x₀ := x) (x := x) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
    have hrepEq : (fun y : EM => (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
              exteriorDerivativeAt α ((extChartAt IM x).symm y)⟩).2) =ᶠ[𝓝 ((extChartAt IM x) x)]
        (fun y : EM => extDeriv (fun y : EM =>
          (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
              (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
                α ((extChartAt IM x).symm y)⟩).2) y) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp
        (mem_interior.mpr ⟨interior ((extChartAt IM x).target),
          subset_rfl, isOpen_interior, hmem⟩)] with y hy
      have hyint : ModelWithCorners.IsInteriorPoint IM ((extChartAt IM x).symm y) := by
        have hxsource :
            (extChartAt IM x).symm y ∈ (chartAt HM x).source := by
          simpa [extChartAt_source] using
            (extChartAt IM x).map_target (interior_subset hy)
        exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
          (e := (chartAt HM x)) (hn := by norm_num)
          (he := chart_mem_atlas (H := HM) x)
          (hx := hxsource)).2
          (by
            have hy' : (extChartAt IM x) ((extChartAt IM x).symm y) ∈ interior
              ((extChartAt IM x).target) := by
              rwa [(extChartAt IM x).right_inv (interior_subset hy)]
            exact hy')
      have hlocal := exteriorDerivative_localRepresentation (IM := IM) (M := M) (α := α)
        (x₀ := x) (x := (extChartAt IM x).symm y)
        (by simpa [extChartAt_source] using (extChartAt IM x).map_target (interior_subset hy))
        hyint
      rwa [(extChartAt IM x).right_inv (interior_subset hy)] at hlocal
    rw [Filter.EventuallyEq.extDeriv_eq hrepEq]
    exact extDeriv_extDeriv_apply hrep (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  change exteriorDerivativeAt (exteriorDerivative α) x = 0
  have hz : exteriorDerivativeAt (exteriorDerivative α) x = 0 := by
    change (trivializationAt (EM [⋀^Fin ((k + 1) + 1)]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin ((k + 1) + 1)) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x).symmL ℝ x
        (extDeriv (fun y : EM => (trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
            (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
              exteriorDerivativeAt α ((extChartAt IM x).symm y)⟩).2)
          ((extChartAt IM x) x)) = 0
    rw [hdd]
    exact ContinuousLinearMap.map_zero _
  exact hz

end DifferentialForm
end DifferentialGeometry

end
