/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
/-! # Mixed gradient continuity on physical time sets

Polarization gives joint continuity of the actual mixed gradient pairing
from the two diagonal energies, including closed time endpoints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
/-- The actual mixed gradient pairing is jointly continuous within an arbitrary
physical time set. This includes either endpoint without an off-set extension. -/
theorem gradient_inner_continuousOn_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f h : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (gradientFun (g p.1) (f p.1) p.2) (gradientFun (g p.1) (h p.1) p.2))
      (J ×ˢ univ) := by
  have hs (u : ℝ → M → ℝ)
      (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
      (r : ℝ) (hr : r ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (u r) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hsum := gradient_norm_sq_continuousOn_family g hg (fun r x => f r x + h r x)
    (hf.add hh)
  have hc := ((hsum.sub (gradient_norm_sq_continuousOn_family g hg f hf)).sub
    (gradient_norm_sq_continuousOn_family g hg h hh)).div_const 2
  apply hc.congr
  intro p hp
  dsimp only [Pi.sub_apply]
  rw [gradientFun_add (g p.1) ((hs f hf p.1 hp.1).mdifferentiable (by simp) p.2)
    ((hs h hh p.1 hp.1).mdifferentiable (by simp) p.2)]
  simp only [map_add, add_apply]
  rw [(g p.1).symm p.2 (gradientFun (g p.1) (h p.1) p.2)
    (gradientFun (g p.1) (f p.1) p.2)]
  ring
end DifferentialGeometry.Geometry.Operator
