/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity

/-! # Smooth scalar pairing of actual gradients -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual scalar inner product of two smooth gradients is smooth. -/
theorem contMDiff_gradient_pairing (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) := by
  have hp := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓘(ℝ, ℝ))
    (f := fun _ : ℝ => f) (h := fun _ : ℝ => h) g (D := univ) isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn (hh.comp contMDiff_snd).contMDiffOn
  exact hp.comp_contMDiff (f := fun x : M => ((0 : ℝ), x))
    (contMDiff_const.prodMk contMDiff_id) (fun _ => mem_univ _)

end RicciFlow.Geometry.Operator
