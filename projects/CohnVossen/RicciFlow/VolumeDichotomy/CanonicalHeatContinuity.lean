/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarRegularity

/-! # Joint continuity of the canonical heat expression

The pinned soliton flow is jointly smooth before extinction. Composing its
joint map with the shrinker potential proves the spacetime continuity needed
by positive heat-kernel comparison. No separate spacetime smoothness premise
or scalar-curvature assumption is required.
-/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The scaled selfsimilar potential is jointly continuous before extinction. -/
theorem scalarCanonicalPotential_joint_continuousAt
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t < 1) (x : M) :
    ContinuousAt (Function.uncurry (scalarCanonicalPotential hn)) (t, x) := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]
    linarith
  have hflow := (canonicalFlowMap_contMDiffAt g f 1 hn.1 hn.2.1 htd x).continuousAt
  have hpot : ContinuousAt
      (fun p : ℝ × M => canonicalPotential g f 1 hn.1 hn.2.1 p.1 p.2) (t, x) := by
    change ContinuousAt (fun p : ℝ × M =>
      f (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
        (canonicalFlowParameter 1 p.1) p.2)) (t, x)
    simp only [canonicalFlowDiffeomorph_apply]
    exact f.contMDiff.continuous.continuousAt.comp hflow
  change ContinuousAt (fun p : ℝ × M =>
    (1 - p.1) * canonicalPotential g f 1 hn.1 hn.2.1 p.1 p.2) (t, x)
  exact (continuousAt_const.sub continuous_fst.continuousAt).mul hpot

/-- The explicit expression `F(t,x) + 2t` is jointly continuous before
extinction, independently of a choice of heat-coordinate definitions. -/
theorem scalarCanonicalPotential_add_time_joint_continuousAt
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t < 1) (x : M) :
    ContinuousAt (Function.uncurry (fun t x => scalarCanonicalPotential hn t x + 2 * t))
      (t, x) := by
  exact (scalarCanonicalPotential_joint_continuousAt hn ht x).add
    (continuousAt_const.mul continuous_fst.continuousAt)

/-- Joint continuity on each closed negative-time slab, including its endpoints.
The spatial factor is unrestricted, so restriction to any compact comparison
domain follows without additional geometric hypotheses. -/
theorem scalarCanonicalPotential_add_time_joint_continuousOn
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (s : ℝ) :
    ContinuousOn (Function.uncurry (fun t x => scalarCanonicalPotential hn t x + 2 * t))
      (Icc s 0 ×ˢ (univ : Set M)) := by
  intro p hp
  exact (scalarCanonicalPotential_add_time_joint_continuousAt hn
    (show p.1 < 1 by have := hp.1.2; linarith) p.2).continuousWithinAt

end RicciFlow.VolumeDichotomy
