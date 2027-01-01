/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Actual within-time derivatives with manifold parameters -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis
variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- The actual time derivative within a set with unique derivatives is jointly smooth. -/
theorem contMDiffOn_derivWithin_time {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {F : ℝ × M → V}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ F (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun p => derivWithin (fun r => F (r,p.2)) J p.1) (J ×ˢ univ) := by
  intro p hp
  have harg : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod 𝓘(ℝ))
      (𝓘(ℝ).prod I) ∞ (fun q : (ℝ × M) × ℝ => (q.2,q.1.2))
      ((J ×ˢ univ) ×ˢ J) (p,p.1) :=
    contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst.snd
  have hm : MapsTo (fun q : (ℝ × M) × ℝ => (q.2,q.1.2))
      ((J ×ˢ univ) ×ˢ J) (J ×ˢ univ) := fun q hq => ⟨hq.2,mem_univ _⟩
  have hh := (hF p hp).comp (p,p.1) harg hm
  have hd := ContMDiffWithinAt.mfderivWithin_apply
    (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, V))
    (f := fun (q : ℝ × M) r => F (r,q.2))
    (g := Prod.fst) (g₁ := id) (g₂ := fun _ : ℝ × M => (1 : ℝ))
    (t := J ×ˢ univ) (u := J) (v := J ×ˢ univ)
    (x₀ := p) (n := ∞) (m := ∞)
    hh contMDiffWithinAt_fst contMDiffWithinAt_id contMDiffWithinAt_const
    (by simp) (mapsTo_id _) hp (fun q hq => hq.1) hJ.uniqueMDiffOn
  convert hd using 1
  funext q
  simp only [inTangentCoordinates, mfderivWithin_eq_fderivWithin]
  dsimp only [ContinuousLinearMap.inCoordinates]
  simp only [TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change derivWithin (fun r => F (r,q.2)) J q.1 =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (q.1,q.2)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (q.1,q.2))).symm
        (fderivWithin ℝ (fun r => F (r,q.2)) J q.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1).symm 1))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end RicciFlow.Analysis
