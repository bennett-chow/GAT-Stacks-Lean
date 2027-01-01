/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalFrames
import RicciFlow.Geometry.Kahler.LeviCivitaComplexForm
import DifferentialGeometry.Bundle.PartialMfderiv.Composition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Matrix coordinates of the actual Levi–Civita frame transition -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal

/-- Matrix entries of a real-linear map in a complex basis. This map is defined
for every real-linear map; its use below is on complex-linear chart transitions. -/
def realComplexMatrix (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    (E →L[ℝ] E) →L[ℝ] (Fin (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ((b.coord i).toContinuousLinearMap.restrictScalars ℝ).comp
      (ContinuousLinearMap.apply ℝ E (b j))

@[simp] theorem realComplexMatrix_apply
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (T : E →L[ℝ] E) (i j) :
    realComplexMatrix b T i j = b.repr (T (b j)) i := rfl

/-- Matrix of the actual complex tangent transition. -/
def tangentTransitionMatrix (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (q p x : M) : Fin (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ :=
  LinearMap.toMatrix b b (complexTangentTransition (E := E) q p x).toLinearEquiv.toLinearMap

/-- The complex transition matrix is the matrix of the underlying real transition
on the overlap; no connection transformation is assumed here. -/
theorem tangentTransitionMatrix_eq_real
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    tangentTransitionMatrix b q p x = realComplexMatrix b
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).coordChangeL ℝ
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p) x) := by
  ext i j
  simp only [tangentTransitionMatrix, LinearMap.toMatrix_apply, realComplexMatrix_apply]
  exact congrArg (fun v => b.repr v i)
    (tangentTransition_real_eq_complex p q hp hq (b j)).symm

/-- The actual transition matrix is differentiable over the real base. -/
theorem mdifferentiableAt_tangentTransitionMatrix
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    MDifferentiableAt 𝓘(ℝ, E)
      𝓘(ℝ, Fin (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ)
      (tangentTransitionMatrix b q p) x := by
  let eqv := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  let ep := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hq' : x ∈ eqv.baseSet := by simpa [eqv] using hq
  have hp' : x ∈ ep.baseSet := by simpa [ep] using hp
  have hR := (contMDiffAt_coordChangeL (IB := 𝓘(ℝ, E))
    (n := ∞) hq' hp').mdifferentiableAt (by simp)
  have hC : MDifferentiableAt 𝓘(ℝ, E →L[ℝ] E)
      𝓘(ℝ, Fin (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ)
      (realComplexMatrix b) (eqv.coordChangeL ℝ ep x : E →L[ℝ] E) :=
    (realComplexMatrix b).differentiableAt.mdifferentiableAt
  have hm := hC.comp x hR
  apply hm.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hp,
    (chartAt E q).open_source.mem_nhds hq] with y hyp hyq
  exact tangentTransitionMatrix_eq_real b p q hyp hyq

/-- Differentiate the genuine transition through the underlying real frame. -/
theorem mvfderiv_tangentTransitionMatrix
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (X : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (tangentTransitionMatrix b q p) x X =
      realComplexMatrix b (mvfderiv 𝓘(ℝ, E)
        (fun y => ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).coordChangeL ℝ
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p) y : E →L[ℝ] E)) x X) := by
  let eqv := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  let ep := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let R := fun y => (eqv.coordChangeL ℝ ep y : E →L[ℝ] E)
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) R x :=
    (contMDiffAt_coordChangeL (IB := 𝓘(ℝ, E)) (n := ∞)
      (show x ∈ eqv.baseSet by simpa [eqv] using hq)
      (show x ∈ ep.baseSet by simpa [ep] using hp)).mdifferentiableAt (by simp)
  have he : tangentTransitionMatrix b q p =ᶠ[𝓝 x] fun y => realComplexMatrix b (R y) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hp,
      (chartAt E q).open_source.mem_nhds hq] with y hyp hyq
    exact tangentTransitionMatrix_eq_real b p q hyp hyq
  have hd : mvfderiv 𝓘(ℝ, E) (tangentTransitionMatrix b q p) x =
      mvfderiv 𝓘(ℝ, E) (fun y => realComplexMatrix b (R y)) x := by
    simp only [mvfderiv, he.mfderiv_eq]
    rfl
  rw [hd]
  have h := (mdifferentiableAt_const (c := realComplexMatrix b)).mvfderiv_clm_apply hR
  simpa only [mvfderiv_const, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    add_zero, add_apply, ContinuousLinearMap.apply_apply] using congrArg (fun L => L X) h

/-- The derivative of the actual tangent transition is the difference of the two
Levi–Civita connection matrices. -/
theorem mvfderiv_tangentTransitionMatrix_gauge
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hJ : IsComplexParallel g)
    (p q : M) {x : M} (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) (X : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (tangentTransitionMatrix b q p) x X =
      LinearMap.toMatrix b b
        (complexTangentTransition (E := E) q p x).toLinearEquiv.toLinearMap *
        LinearMap.toMatrix b b (leviCivitaComplexForm hJ q hq X) -
      LinearMap.toMatrix b b (leviCivitaComplexForm hJ p hp X) *
        LinearMap.toMatrix b b
          (complexTangentTransition (E := E) q p x).toLinearEquiv.toLinearMap := by
  let eqv := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  let ep := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let R := fun y => (eqv.coordChangeL ℝ ep y : E →L[ℝ] E)
  have hq' : x ∈ eqv.baseSet := by simpa [eqv] using hq
  have hp' : x ∈ ep.baseSet := by simpa [ep] using hp
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) R x :=
    (contMDiffAt_coordChangeL (IB := 𝓘(ℝ, E)) (n := ∞) hq' hp').mdifferentiableAt (by simp)
  have hRp (v : E) : R x v = complexTangentTransition (E := E) q p x v :=
    tangentTransition_real_eq_complex p q hp hq v
  rw [mvfderiv_tangentTransitionMatrix b p q hp hq X,
    ← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b]
  ext i j
  simp only [realComplexMatrix_apply, Matrix.sub_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply]
  have hd : mvfderiv 𝓘(ℝ, E) (fun y => R y (b j)) x X =
      mvfderiv 𝓘(ℝ, E) R x X (b j) := by
    have h := hR.mvfderiv_clm_apply (mdifferentiableAt_const (c := b j))
    simpa only [mvfderiv_const, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      zero_add, add_apply, ContinuousLinearMap.apply_apply] using congrArg (fun L => L X) h
  have hv := (LeviCivita g).connectionForm_coordChange ep eqv hp' hq' X (b j)
  change R x (leviCivitaComplexForm hJ q hq X (b j)) =
    mvfderiv 𝓘(ℝ, E) (fun y => R y (b j)) x X +
      leviCivitaComplexForm hJ p hp X (R x (b j)) at hv
  rw [hd, hRp, hRp] at hv
  have hh := congrArg (fun v => b.repr v i) hv
  rw [map_add] at hh
  exact (eq_sub_iff_add_eq.mpr hh.symm)

end RicciFlow.Geometry.Kahler
