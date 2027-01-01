/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.Tensor0S

/-! # Actual Riemann tensor evaluated on constant Euclidean tangent vectors -/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem contDiff_metricRm04StandardAt_euclidean
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u v w z : E) :
    ContDiff ℝ ∞ (fun x : E => metricRm04StandardAt g x u v w z) := by
  let slots : Fin 4 → E := vec4 (I := 𝓘(ℝ, E)) (x := (0 : E)) u v w z
  let V : Fin 4 → ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    fun i => ⟨fun _ => slots i, by
      apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr
      exact contDiff_const⟩
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x : E => metricRm04 g x (fun i => V i x)) :=
    fun x => tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g) V x
  have hs (x : E) : (fun i => V i x) = vec4 (I := 𝓘(ℝ, E)) (x := x) u v w z := rfl
  simp only [hs, metricRm04_apply] at hd
  exact hd.contDiff

end DifferentialGeometry.Geometry.Curvature
