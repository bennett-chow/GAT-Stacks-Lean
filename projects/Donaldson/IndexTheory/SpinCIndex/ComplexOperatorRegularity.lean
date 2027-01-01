import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Real smoothness of complex-linear operator fields

A field of complex-linear maps from a finite-dimensional complex source is
smooth on a real manifold when all its column evaluations are smooth over
`ℝ`. The SAME map and original operator norm are retained. No holomorphic
base structure, globally chosen bundle frame, or complex differentiability
is required. These lemmas concern a fixed operator model; geometric bundle
coordinate identifications remain the caller's responsibility.
-/

noncomputable section
open Function
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex
variable {E H M F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
  [IsScalarTower ℝ ℂ G]
  {n : WithTop ℕ∞}

/-- Finite complex columns determine real smoothness within a set, including
its boundary. The target may be infinite dimensional. -/
theorem contMDiffWithinAt_complex_clm_of_pointwise
    {A : M → (F →L[ℂ] G)} {s : Set M} {x : M}
    (h : ∀ v, ContMDiffWithinAt I 𝓘(ℝ, G) n (fun y => A y v) s x) :
    ContMDiffWithinAt I 𝓘(ℝ, F →L[ℂ] G) n A s x := by
  let d := Module.finrank ℂ F
  have hd : d = Module.finrank ℂ (Fin d → ℂ) := (Module.finrank_fin_fun ℂ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℂ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  let e : (F →L[ℂ] G) ≃L[ℝ] (Fin d → G) :=
    { toLinearEquiv := e₂.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := e₂.continuous
      continuous_invFun := e₂.symm.continuous }
  rw [← id_comp A, ← e.symm_comp_self]
  exact e.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
    (contMDiffWithinAt_pi_space.mpr fun _ => h _)

/-- Real smoothness of every column gives real smoothness of the SAME
complex-linear operator field at a point. -/
theorem contMDiffAt_complex_clm_of_pointwise
    {A : M → (F →L[ℂ] G)} {x : M}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, G) n (fun y => A y v) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℂ] G) n A x :=
  contMDiffWithinAt_complex_clm_of_pointwise h

/-- Pointwise column regularity packages a smooth complex operator field on
the exact supplied set, without extending the field off that set. -/
theorem contMDiffOn_complex_clm_of_pointwise
    {A : M → (F →L[ℂ] G)} {s : Set M}
    (h : ∀ v, ContMDiffOn I 𝓘(ℝ, G) n (fun y => A y v) s) :
    ContMDiffOn I 𝓘(ℝ, F →L[ℂ] G) n A s := by
  intro x hx
  exact contMDiffWithinAt_complex_clm_of_pointwise (fun v => h v x hx)

end IndexTheory.SpinCIndex
