/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Continuity of mixed gradient pairings on an evolving metric -/

noncomputable section

open Set Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Polarization of the actual gradient energy gives continuity of the mixed
gradient pairing, including the endpoints of any parameter set. -/
theorem gradient_pairing_continuousOn_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M ↦ (g p.1).inner p.2
      (gradientFun (g p.1) (u p.1) p.2) (gradientFun (g p.1) (v p.1) p.2))
      (J ×ˢ univ) := by
  have huq := gradient_norm_sq_continuousOn_family g hg u hu
  have hvq := gradient_norm_sq_continuousOn_family g hg v hv
  have hsum := gradient_norm_sq_continuousOn_family g hg (fun t x ↦ u t x + v t x) (hu.add hv)
  apply (((hsum.sub huq).sub hvq).div_const 2).congr
  intro p hp
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ ↦ ⟨hp.1, mem_univ _⟩))
  have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v p.1) :=
    contMDiffOn_univ.mp (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ ↦ ⟨hp.1, mem_univ _⟩))
  dsimp
  rw [gradientFun_add (g p.1) (hus.mdifferentiableAt (by simp))
    (hvs.mdifferentiableAt (by simp))]
  simp only [map_add, add_apply]
  rw [(g p.1).symm p.2 (gradientFun (g p.1) (v p.1) p.2)
    (gradientFun (g p.1) (u p.1) p.2)]
  ring

end DifferentialGeometry.Geometry.Operator
