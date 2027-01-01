/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Actual time differentiation commutes with the spatial differential -/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
namespace RicciFlow.Geometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Joint smoothness and the actual time derivative determine the time
variation of the actual spatial differential, without a derivative-swap premise. -/
theorem hasDerivAt_spatial_differential {J : Set ℝ} (hJ : IsOpen J)
    {u : ℝ → M → ℝ} {ut : M → ℝ} {t : ℝ} (ht : t ∈ J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (htime : ∀ x, HasDerivAt (fun s => u s x) (ut x) t)
    (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun s => mvfderiv I (u s) x v) (mvfderiv I ut x v) t := by
  have hslice (s : ℝ) (hs : s ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hs, mem_univ y⟩)
  have hswap := fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (timeSet := J) (regularSet := {t}) (u := (univ : Set M))
    (F := u) (Ft := fun _ => ut)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact ht)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact hJ.mem_nhds ht)
    (by
      intro s hs y _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs y _ => (hslice s hs).mdifferentiable (by simp) y)
    (fun _ _ y _ => hut.mdifferentiable (by simp) y)
    (by intro s hs y; rcases mem_singleton_iff.mp hs with rfl
        exact (htime y).hasDerivWithinAt)
  exact (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt (hJ.mem_nhds ht)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The actual time derivative of a jointly smooth scalar family is jointly
smooth on its open time domain. -/
theorem contMDiffOn_time_deriv {J : Set ℝ} (hJ : IsOpen J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => u s p.2) p.1) (J ×ˢ univ) := by
  intro p hp
  exact (((hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))).contMDiffWithinAt

end RicciFlow.Geometry.Manifold
