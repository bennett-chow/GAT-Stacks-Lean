/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
/-! # Relative joint regularity of spatial derivative evaluation

The time set is arbitrary. Spatial openness supplies the uniqueness needed by
`ContMDiffWithinAt.mfderivWithin` and identifies the spatial within derivative
with the ordinary derivative. No derivative in the time direction is taken.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Evaluating the spatial derivative on a smooth field is jointly smooth on the same time set. -/
theorem contMDiffOn_partial_mvfderiv_apply
    {J : Set ℝ} {U : Set M} (hU : IsOpen U)
    {f : ℝ → M → ℝ} {X : (x : M) → TangentSpace I x}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry f) (J ×ˢ U))
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) U) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => mvfderiv I (f p.1) p.2 (X p.2)) (J ×ˢ U) := by
  intro p hp
  have harg : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod I)
      (𝓘(ℝ).prod I) ∞ (fun q : (ℝ × M) × M => (q.1.1, q.2))
      ((J ×ˢ U) ×ˢ U) (p, p.2) :=
    (contMDiffAt_fst.fst.prodMk contMDiffAt_snd).contMDiffWithinAt
  have hf' : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => f q.1.1 q.2) ((J ×ˢ U) ×ˢ U) (p, p.2) :=
    (hf (p.1, p.2) hp).comp (p, p.2) harg (show MapsTo (fun q : (ℝ × M) × M => (q.1.1, q.2))
      ((J ×ˢ U) ×ˢ U) (J ×ˢ U) from fun _ hq => ⟨hq.1.1, hq.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin
    (I := I) (I' := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I)
    (f := fun (q : ℝ × M) (z : M) => f q.1 z) (g := Prod.snd)
    (m := ∞) (n := ∞) hf' contMDiffWithinAt_snd hp
    (fun q hq => hq.2) (by simp) hU.uniqueMDiffOn
  have hx : ContMDiffWithinAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (⟨q.2, X q.2⟩ : TangentBundle I M)) (J ×ˢ U) p :=
    (hX p.2 hp.2).comp p contMDiffWithinAt_snd
      (show MapsTo (Prod.snd : ℝ × M → M) (J ×ˢ U) U from fun _ hq => hq.2)
  have he := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (F₁ := E) (E₁ := TangentSpace I (M := M))
    (F₂ := ℝ) (E₂ := TangentSpace 𝓘(ℝ) (M := ℝ))
    (b₁ := fun q : ℝ × M => q.2) (b₂ := fun q : ℝ × M => f q.1 q.2)
    (ϕ := fun q : ℝ × M => mfderivWithin I 𝓘(ℝ) (f q.1) U q.2)
    (v := fun q : ℝ × M => X q.2) hd hx (hf p hp)
  rw [Bundle.contMDiffWithinAt_totalSpace] at he
  simp only [trivializationAt_model_space_apply] at he
  apply he.2.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hq.2)]
  rfl

end DifferentialGeometry.Geometry.Operator
end
