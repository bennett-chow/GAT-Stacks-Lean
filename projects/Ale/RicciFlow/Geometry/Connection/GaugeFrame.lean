/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetric
import DifferentialGeometry.Bundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # Actual parallel orthonormal frames after a smooth gauge change

For the connection φ⁻¹Dφ and metric h(φ·,φ·), the new frame is exactly
φ⁻¹ applied to the old frame. Smoothness of the inverse field is derived
from the smooth forward field and its actual pointwise inverse.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [DecidableEq ι]

/-- A smooth gauge constructs the actual parallel orthonormal frame for its
transported connection and transported metric. Neither flatness nor a bound
on the gauge is needed for this exact frame identity. -/
theorem exists_parallel_orthonormalFrame_gaugeMetric
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    ∃ Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ i x, Y i x = (φ x).symm (X i x)) ∧
      IsLocalFrameOn I E ∞ (fun i x => Y i x) univ ∧
      (∀ x i j, (g.gaugeMetric φ hφ).inner x (Y i x) (Y j x) =
        if i = j then 1 else 0) ∧
      ∀ i x, (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D) (Y i) x = 0 := by
  have hinv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).symm.toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hφ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  let Y (i : ι) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (φ x).symm (X i x), hinv.clm_bundle_apply (X i).contMDiff⟩
  have hb (x : M) : ∃ b : Module.Basis ι ℝ (TangentSpace I x), ∀ i, b i = Y i x := by
    let b := (hframe.toBasisAt (mem_univ x)).map (φ x).symm.toLinearEquiv
    refine ⟨b, fun i => ?_⟩
    simp only [b, Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  refine ⟨Y, fun _ _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, fun i => (Y i).contMDiff.contMDiffOn⟩
    · intro x _
      obtain ⟨b, hb⟩ := hb x
      rw [← funext hb]
      exact b.linearIndependent
    · intro x _
      obtain ⟨b, hb⟩ := hb x
      rw [← funext hb]
      exact b.span_eq.ge
  · intro x i j
    change g.inner x (φ x ((φ x).symm (X i x))) (φ x ((φ x).symm (X j x))) = _
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using horth x i j
  · intro i x
    ext v
    change (φ x).symm (D (fun y => φ y ((φ y).symm (X i y))) x v) = 0
    simp only [ContinuousLinearEquiv.apply_symm_apply, hD, zero_apply, map_zero]

end DifferentialGeometry
