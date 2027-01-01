/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.OnePointComparison

/-!
# Jointly regular heat barriers on a closed time slab

A barrier has a genuine open spacetime neighborhood on which it is jointly C2.
Its lower-support inequality is relative to the original closed time slab, and
its heat inequality uses ordinary derivatives of that same barrier. The initial
face retains this directly constructed barrier; the viscosity consequence is on
the usual past-tested interval excluding the initial face.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A closed-slab heat subsolution in the lower-barrier sense. The actual lower
barrier is jointly C2 on an open spacetime neighborhood, which in particular
supplies C1 time and C2 spatial regularity. Continuity of `u` is separate. -/
def IsBarrierHeatSubsolutionOn (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x, ∃ v : ℝ → M → ℝ, ∃ V : Set (ℝ × M),
    IsOpen V ∧ (t, x) ∈ V ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (fun p => v p.1 p.2) V ∧
    v t x = u t x ∧
    (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a b}] (t, x),
      v p.1 p.2 ≤ u p.1 p.2) ∧
    heatOperator g v t x ≤ 0

/-- Finite-order joint smoothness at contact produces an actual open C2
neighborhood. No neighborhood of infinite-order smoothness is inferred. -/
theorem isBarrierHeatSubsolutionOn_of_joint_lower_supports
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {a b : ℝ}
    (hsupport : ∀ t ∈ Icc a b, ∀ x, ∃ v : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (fun p => v p.1 p.2) (t, x) ∧
      v t x = u t x ∧
      (∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a b}] (t, x),
        v p.1 p.2 ≤ u p.1 p.2) ∧
      heatOperator g v t x ≤ 0) :
    IsBarrierHeatSubsolutionOn g u a b := by
  intro t ht x
  obtain ⟨v, hv, hcontact, hlower, hheat⟩ := hsupport t ht x
  obtain ⟨U, hU, hreg⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 2) (by decide)).mp hv
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  exact ⟨v, V, hV, hxV, hreg.mono hVU, hcontact, hlower, hheat⟩

/-- The SAME joint lower barriers control all existing past upper tests,
including at the terminal face. There is no initial-face viscosity assertion. -/
theorem IsBarrierHeatSubsolutionOn.isViscosityHeatSubsolutionOn [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {u : ℝ → M → ℝ} {a b : ℝ}
    (h : IsBarrierHeatSubsolutionOn g u a b) : IsViscosityHeatSubsolutionOn g u a b := by
  apply isViscosityHeatSubsolutionOn_of_lower_supports g u
  intro t ht x
  obtain ⟨v, V, hV, hxV, hreg, hcontact, hlower, hheat⟩ := h t ⟨ht.1.le, ht.2⟩ x
  have hv := hreg.contMDiffAt (hV.mem_nhds hxV)
  have htime : DifferentiableAt ℝ (fun s => v s x) t :=
    (hv.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by norm_num)
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (v t) x :=
    hv.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨v, hcontact, htime, hspace, ?_, hheat⟩
  exact hlower.filter_mono (nhdsWithin_mono (t, x)
    (show {p : ℝ × M | p.1 ∈ Icc a t} ⊆ {p : ℝ × M | p.1 ∈ Icc a b} from
      fun p hp => ⟨hp.1, hp.2.trans ht.2⟩))

end DifferentialGeometry.Analysis.Parabolic
