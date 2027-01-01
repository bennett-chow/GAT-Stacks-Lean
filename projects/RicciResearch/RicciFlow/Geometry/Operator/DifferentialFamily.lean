/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Joint regularity of spatial differentials -/

noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff Topology Bundle

namespace RicciFlow.Geometry.Operator

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial differentiation preserves joint smoothness on an arbitrary parameter
set. No openness of the parameter set is required. -/
theorem differential_family_contMDiffOn {J : Set F} (u : F → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, F).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, F).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : F × M => (⟨p.2, differential1FormFun (u p.1) p.2⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) (J ×ˢ univ) := by
  intro p hp
  have harg : ContMDiff ((𝓘(ℝ, F).prod I).prod I) (𝓘(ℝ, F).prod I) ∞
      (fun q : (F × M) × M => (q.1.1, q.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hmaps : MapsTo (fun q : (F × M) × M => (q.1.1, q.2))
      ((J ×ˢ univ) ×ˢ univ) (J ×ˢ (univ : Set M)) :=
    fun _ hq => ⟨hq.1.1, hq.2⟩
  have hh : ContMDiffWithinAt ((𝓘(ℝ, F).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : (F × M) × M => u q.1.1 q.2) ((J ×ˢ univ) ×ˢ univ) (p, p.2) :=
    (hu (p.1, p.2) hp).comp (p, p.2)
      (harg (p, p.2)).contMDiffWithinAt
      hmaps
  have hd := hh.mfderivWithin (I := I) (I' := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, F).prod I) (n := ∞) (f := fun q : F × M => u q.1) (g := Prod.snd) (m := ∞)
    contMDiffWithinAt_snd hp (mapsTo_univ _ _)
    (by simp) uniqueMDiffOn_univ
  simp only [mfderivWithin_univ] at hd
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  have hc := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.contDiff.contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt p hd
  apply hc.congr_of_eventuallyEq
  · filter_upwards with q
    apply ContinuousMultilinearMap.ext
    intro v
    change (tensor0SSpaceFiberContinuousLinearEquiv 1 q.2
      (differential1FormFun (u q.1) q.2)).compContinuousLinearMap
        (fun _ : Fin 1 => (trivializationAt E (TangentSpace I) p.2).symmL ℝ q.2) v = _
    simp [differential1FormFun, mvfderiv, inTangentCoordinates,
      ContinuousLinearMap.inCoordinates, NormedSpace.fromTangentSpace]
    rfl
  · apply ContinuousMultilinearMap.ext
    intro v
    change (tensor0SSpaceFiberContinuousLinearEquiv 1 p.2
      (differential1FormFun (u p.1) p.2)).compContinuousLinearMap
        (fun _ : Fin 1 => (trivializationAt E (TangentSpace I) p.2).symmL ℝ p.2) v = _
    simp [differential1FormFun, mvfderiv, inTangentCoordinates,
      ContinuousLinearMap.inCoordinates, NormedSpace.fromTangentSpace]
    rfl

end RicciFlow.Geometry.Operator
