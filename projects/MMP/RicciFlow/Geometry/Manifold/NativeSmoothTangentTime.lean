/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Smooth time curves in the original tangent fiber and smooth spatial slices -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Native smooth time curves and bundled slices, with zero extension only outside the time set. -/
def nativeSmoothTangentTimeContract (J : Set ℝ)
    (Y : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  ∃ Ys : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    (∀ r ∈ J, ∀ x, Ys r x = Y r x) ∧
    (∀ r ∉ J, Ys r = 0) ∧
    (∀ x, ContDiffOn ℝ ∞ (fun r => Y r x) J) ∧
    (∀ x, ContDiffOn ℝ ∞ (fun r => Ys r x) J) ∧
    ∀ r ∈ J, ∀ x, deriv (fun s => Ys s x) r = deriv (fun s => Y s x) r

/-- Joint tangent-bundle smoothness gives native time smoothness and actual bundled slices. -/
theorem smooth_tangent_time_sections (J : Set ℝ) (hJ : IsOpen J)
    (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ)) :
    nativeSmoothTangentTimeContract J Y := by
  classical
  have hspace (r : ℝ) (hr : r ∈ J) :
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => (⟨x, Y r x⟩ : TangentBundle I M)) := by
    apply contMDiffOn_univ.mp
    exact hY.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hr, mem_univ _⟩)
  have htime (x : M) : ContDiffOn ℝ ∞ (fun r => Y r x) J := by
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun r => (⟨x, Y r x⟩ : TangentBundle I M)) J :=
      hY.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hr => ⟨hr, mem_univ x⟩)
    have he : ContDiffOn ℝ ∞
        (fun r => (e (⟨x, Y r x⟩ : TangentBundle I M)).2) J :=
      ((e.contMDiffOn_iff (fun _ _ => e.mem_source.mpr hx)).mp hcurve).2.contDiffOn
    let L : E →L[ℝ] E := e.symmL ℝ x
    have hh := L.contDiff.comp_contDiffOn he
    apply hh.congr
    intro r _
    change Y r x = e.symmL ℝ x (e (⟨x, Y r x⟩ : TangentBundle I M)).2
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  let Ys : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun r => if hr : r ∈ J then ⟨Y r, hspace r hr⟩ else 0
  have heq (r : ℝ) (hr : r ∈ J) (x : M) : Ys r x = Y r x := by
    simp only [Ys, dite_eq_left hr, ContMDiffSection.coeFn_mk]
  refine ⟨Ys, heq, ?_, htime, ?_, ?_⟩
  · intro r hr
    simp only [Ys, dite_eq_right hr]
  · intro x
    exact (htime x).congr (fun r hr => heq r hr x)
  · intro r hr x
    have he : (fun s => Ys s x) =ᶠ[𝓝 r] fun s => Y s x :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds hr) (fun s hs => heq s hs x)
    exact he.deriv_eq

end DifferentialGeometry.Geometry
end
