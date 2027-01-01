/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Bundle.Hom

/-!
# Local smooth coefficient extensions at time endpoints

This is the usual local extension meaning of a smooth metric family on a closed
slab. Neighborhoods depend on the spacetime point; no common time collar is
required. No differential equation is imposed on the extensions.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local actual bilinear coefficient extensions, agreeing on the whole slab
intersection. Symmetrization and positivity can subsequently be obtained locally. -/
def LocallySmoothOn (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∀ p ∈ J ×ˢ (univ : Set M), ∃ U ∈ 𝓝 p,
    ∃ l : (z : ℝ × M) → TangentSpace I z.2 →L[ℝ] TangentSpace I z.2 →L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun z => (⟨z.2, l z⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) U ∧
      ∀ z ∈ U, z ∈ J ×ˢ (univ : Set M) → l z = (g z.1).inner z.2

/-- The local extension witnesses imply joint one-sided smoothness of the actual
metric coefficients. -/
theorem LocallySmoothOn.contMDiffOn {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) := by
  intro p hp
  obtain ⟨U, hU, l, hl, heq⟩ := hg p hp
  apply (hl.contMDiffAt hU).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, eventually_mem_nhdsWithin] with z hz hzs
  rw [heq z hz hzs]

/-- Time restriction preserves the same local coefficient extensions. -/
theorem LocallySmoothOn.mono {g : ℝ → SmoothRiemannianMetric I M} {J K : Set ℝ}
    (hg : LocallySmoothOn g J) (hKJ : K ⊆ J) : LocallySmoothOn g K := by
  intro p hp
  obtain ⟨U, hU, l, hl, heq⟩ := hg p ⟨hKJ hp.1, hp.2⟩
  exact ⟨U, hU, l, hl, fun z hz hzs => heq z hz ⟨hKJ hzs.1, hzs.2⟩⟩

end RicciFlow.Geometry.Metric.Family
