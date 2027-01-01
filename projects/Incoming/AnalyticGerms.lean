/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the analytic structure on the regular locus.
-/
import AmbientAtlasGerms
import ClassWeight

/-! # The analytic structure of the given manifold

Use the usual restriction of scalar holomorphic germs from the
ambient projective space. The label map need not be an embedding
in the hypotheses of the comparison.
-/

noncomputable section
open Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {Y Z F : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Z]
    {β : Type*} [Fintype β] [DecidableEq β]

local notation "IC" => 𝓘(ℂ, F)

/-- Scalar holomorphic germs for the given atlas are exactly restrictions
of ambient holomorphic germs at the labelled point. -/
def AnalyticGerms (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F Z] (w : Y → β → ℂ) (p : Z → Y) : Prop :=
  ∀ (z : Z) (f : Z → ℂ), ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f z ↔
    ∃ g : Y → ℂ, ProjectiveGerm w (p z) g ∧ f =ᶠ[𝓝 z] g ∘ p

/-- A differentiable parametrization has injective derivative if each
complex linear coordinate factors through it as a differentiable germ. -/
theorem rank_of_linear_germs {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {R : F → G} {x : F} (hr : DifferentiableAt ℂ R x)
    (hl : ∀ L : F →L[ℂ] ℂ, ∃ H : G → ℂ, DifferentiableAt ℂ H (R x) ∧
      H ∘ R =ᶠ[𝓝 x] L) : Function.Injective (fderiv ℂ R x) := by
  intro u v he
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L => ?_
  obtain ⟨H, hH, hg⟩ := hl L
  have hh := (hH.hasFDerivAt.comp x hr.hasFDerivAt).congr_of_eventuallyEq hg.symm
  have h := hh.unique L.hasFDerivAt
  exact (congrArg (fun f : F →L[ℂ] ℂ => f u) h).symm.trans
    ((congrArg (fderiv ℂ H (R x)) he).trans (congrArg (fun f : F →L[ℂ] ℂ => f v) h))

/-- Continuity is forced by restriction of the zero germ. A representative
may be changed away from a neighborhood of its center. -/
theorem analytic_label_continuous {w : Y → β → ℂ} {p : Z → Y}
    (hw : ∀ y, w y ≠ 0) (hg : AnalyticGerms F w p) : Continuous p := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_def.mpr
  intro A hA
  let g : Y → ℂ := fun y => if y ∈ A then 0 else 1
  obtain ⟨b, hb⟩ := Function.ne_iff.mp (hw (p z))
  have h : ProjectiveGerm w (p z) g := by
    refine ⟨b, hb, fun _ => 0, contDiffAt_const, ?_⟩
    filter_upwards [hA] with y hy
    exact ite_eq_left hy
  have hc := ((hg z (g ∘ p)).mpr ⟨g, h, EventuallyEq.rfl⟩).continuousAt
  have hn : (g ∘ p) z ≠ 1 := by
    rw [Function.comp_apply, show g (p z) = 0 from ite_eq_left (mem_of_mem_nhds hA)]
    exact zero_ne_one
  filter_upwards [hc.eventually_ne hn] with x hx
  by_contra h'
  exact hx (ite_eq_right (show p x ∉ A from h'))

variable [IsManifold 𝓘(ℂ, F) ∞ Z]

/-- In preferred coordinates every linear functional on the chart has a
representative in the projective structure sheaf. -/
theorem linear_chart_germ {w : Y → β → ℂ} {p : Z → Y} (hg : AnalyticGerms F w p)
    (z : Z) (L : F →L[ℂ] ℂ) :
    let c := chartAt F z
    ∃ g : Y → ℂ, ProjectiveGerm w (p z) g ∧
      (g ∘ p) ∘ c.symm =ᶠ[𝓝 (c z)] L := by
  intro c
  have h := mem_chart_source F z
  have hc : ContMDiffAt IC IC ∞ c z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) h
  obtain ⟨g, h₁, h₂⟩ := (hg z (L ∘ c)).mp (L.contDiff.contDiffAt.contMDiffAt.comp z hc)
  have ht := c.map_source h
  refine ⟨g, h₁, ?_⟩
  filter_upwards [c.open_target.eventually_mem ht, (c.symm.continuousAt ht).eventually
    (show L ∘ c =ᶠ[𝓝 (c.symm (c z))] g ∘ p by rw [c.left_inv h]; exact h₂)] with x hx he
  exact he.symm.trans (congrArg L (c.right_inv hx))

end MMPCheck.Projective
end
