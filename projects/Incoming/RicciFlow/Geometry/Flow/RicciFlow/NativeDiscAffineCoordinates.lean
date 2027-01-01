/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientMargin

/-! # Deleting the constant projective coordinate -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Express the affine potential on the normalized vector by
deleting its constant coordinate. Its strict Levi inequality
is preserved on the corresponding tangent hyperplane. -/
def nativeDiscAffineCoordinatesContract : Prop :=
  ∀ {β : Type*} [Fintype β] [DecidableEq β] (k : β)
    (P : ({j : β // j ≠ k} → ℂ) → ℝ) (x : β → ℂ),
    let D := fun y : β → ℂ => fun j : {j : β // j ≠ k} => y j
    ContDiffAt ℝ 2 P (D x) → ContDiffAt ℝ 2 (P ∘ D) x ∧
      ((∀ v, v ≠ 0 → 0 < nativeDiscLevi P (D x) v) →
        ∀ w, w k = 0 → w ≠ 0 → 0 < nativeDiscLevi (P ∘ D) x w)

/-- The projection to the ordinary affine coordinates is
injective on the tangent space where coordinate k is zero. -/
theorem native_disc_affine_coordinates : nativeDiscAffineCoordinatesContract := by
  intro β _ _ k P x D h
  let L : (β → ℂ) →L[ℂ] ({j : β // j ≠ k} → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val
  have hd : ContDiffAt ℂ 2 D x := L.contDiff.contDiffAt
  obtain ⟨hp, he⟩ := native_disc_pullback D P x hd h
  refine ⟨hp, ?_⟩
  intro hv w hk hw
  rw [he, show fderiv ℂ D x = L from L.fderiv]
  apply hv
  intro h₀
  apply hw
  funext i
  by_cases hi : i = k
  · subst i
    exact hk
  exact congrFun h₀ ⟨i, hi⟩

end DifferentialGeometry.PDE.RicciFlow
end
