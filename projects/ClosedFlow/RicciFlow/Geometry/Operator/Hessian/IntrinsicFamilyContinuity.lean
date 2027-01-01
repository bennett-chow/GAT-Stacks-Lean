/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.FamilyContinuity
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-!
# Intrinsic Hessian continuity for functions smooth on a time domain

The scalar function is unbundled and need only be smooth on the prescribed
time domain. No smoothness or PDE extension outside that domain is assumed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The canonical unbundled spatial Hessian is a continuous tensor family
on every unique-differentiability time domain where the metric and scalar
function are jointly smooth. -/
theorem hessTensorAt_family_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ univ)) :
    tensor0SFamilyContinuousOnSet 2 J (fun t x ↦ hessTensorAt (g t) (f t) x) := by
  classical
  have hslice (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (f t) := by
    apply contMDiffOn_univ.mp
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ ↦ ⟨ht, mem_univ _⟩)
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ if ht : t ∈ J then ⟨f t, hslice t ht⟩ else 0
  have he (t : ℝ) (ht : t ∈ J) : (F t : M → ℝ) = f t := by
    have hh : F t = ⟨f t, hslice t ht⟩ := dite_eq_left ht
    exact congrArg (fun z : C^∞⟮I, M; ℝ⟯ ↦ (z : M → ℝ)) hh
  have hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ F p.1 p.2) (J ×ˢ univ) := by
    apply hf.congr
    intro p hp
    exact congrFun (he p.1 hp.1) p.2
  apply (hessianSec_family_continuousOn g hJ hg F hF).congr
  intro t ht x
  rw [hessianSec_eq_hessTensorAt, he t ht]

end DifferentialGeometry.Geometry.Operator
