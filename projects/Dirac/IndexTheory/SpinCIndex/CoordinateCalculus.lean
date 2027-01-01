import IndexTheory.SpinCIndex.CoordinateVectorField
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiation along actual coordinate fields

The same chart and its inverse identify the manifold directional derivative
with the ordinary derivative of the actual pullback. Local C2 regularity gives
C1 regularity of that directional derivative. No smooth outside-chart extension
or independently specified coordinate expression is used.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

variable {E H M D F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I ∞ M] in
/-- The actual coordinate field differentiates the same chart pullback. -/
theorem mvfderiv_coordinateVectorField
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) {u : D} (hu : u ∈ Φ.source)
    {W : M → F} (hW : MDifferentiableAt I 𝓘(ℝ, F) W (Φ u)) (v : D) :
    mvfderiv I W (Φ u) (coordinateVectorField Φ v (Φ u)) =
      fderiv ℝ (fun z => W (Φ z)) u v := by
  have h := mvfderiv_comp_apply u hW (Φ.mdifferentiableAt (by simp) hu)
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) u).symm v)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply,
    ← coordinateVectorField_apply Φ v hu] at h
  exact h.symm

/-- A C2 original function has a C1 derivative along the actual coordinate
field, locally inside the genuine chart target. -/
theorem contMDiffAt_mvfderiv_coordinateVectorField
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) {u : D} (hu : u ∈ Φ.source)
    {W : M → F} (hW : ContMDiffAt I 𝓘(ℝ, F) 2 W (Φ u)) (v : D) :
    ContMDiffAt I 𝓘(ℝ, F) 1
      (fun y => mvfderiv I W y (coordinateVectorField Φ v y)) (Φ u) := by
  have hΦ : ContMDiffAt 𝓘(ℝ, D) I 2 Φ u :=
    ((Φ.contMDiffOn u hu).contMDiffAt (Φ.open_source.mem_nhds hu)).of_le (by norm_num)
  have hcomp : ContDiffAt ℝ 2 (fun z => W (Φ z)) u := (hW.comp u hΦ).contDiffAt
  have hD : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, F) 1
      (fun z => fderiv ℝ (fun w => W (Φ w)) z v) u :=
    ((hcomp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).contMDiffAt
  have hD' : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, F) 1
      (fun z => fderiv ℝ (fun w => W (Φ w)) z v) (Φ.symm (Φ u)) := by
    have hleft : Φ.symm (Φ u) = u := Φ.left_inv hu
    rw [hleft]
    exact hD
  have hInv : ContMDiffAt I 𝓘(ℝ, D) 1 Φ.symm (Φ u) :=
    ((Φ.symm.contMDiffOn _ (Φ.map_source hu)).contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source hu))).of_le (by simp)
  have hnear : ∀ᶠ y in 𝓝 (Φ u), MDifferentiableAt I 𝓘(ℝ, F) W y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hW.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  apply (hD'.comp (Φ u) hInv).congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hu), hnear] with y hy hWy
  have hright : Φ (Φ.symm y) = y := Φ.right_inv hy
  have hWy' : MDifferentiableAt I 𝓘(ℝ, F) W (Φ (Φ.symm y)) := by
    rw [hright]
    exact hWy
  have h := mvfderiv_coordinateVectorField Φ (Φ.map_target hy) hWy' v
  change mvfderiv I W (Φ (Φ.symm y)) (coordinateVectorField Φ v (Φ (Φ.symm y))) =
    fderiv ℝ (fun z => W (Φ z)) (Φ.symm y) v at h
  rw [hright] at h
  exact h

end IndexTheory.SpinCIndex
