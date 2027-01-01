/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Compactness.Pointed.LocalMetricCompactCapture
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Compact capture inside the original basepoint component

A captured preconnected target set has its actual inverse in the basepoint
component of the outer convergence domain. Intersecting the fixed inner
compact core with this closed component preserves compactness. The core
depends only on the nested domains and basepoint, not on the target map.

For Riemannian balls, connectedness is used only for the larger OPEN ball.
The smaller closed ball may have radius zero and need not be connected.
No completeness of the domain or of a limit metric is required.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PartialDiffeomorph

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The fixed inner compact core in the outer basepoint component contains
all literal inverse points of a preconnected captured set. The point q
witnesses nonemptiness. Neither the component nor its compact core depends
on Phi or on the target set, so the same core works for a family of maps. -/
theorem compact_core_in_component_of_preconnected_capture
    (Phi : PartialDiffeomorph I J M N ∞)
    (V U : TopologicalSpace.Opens M) (q : M) (hq : q ∈ V)
    (hV : IsCompact (closure (V : Set M)))
    (hVU : closure (V : Set M) ⊆ U)
    (hsource : (U : Set M) ⊆ Phi.source)
    {A : Set N} (hA : IsPreconnected A) (hpoint : Phi q ∈ A)
    (hcapture : A ⊆ Phi '' (V : Set M)) :
    let qU : U := ⟨q, hVU (subset_closure hq)⟩
    let C := connectedComponent qU
    let K : Set C := (fun z : C => z.val.val) ⁻¹' closure (V : Set M)
    IsCompact K ∧ K.Nonempty ∧
      ∀ y ∈ A, y ∈ Phi.target ∧
        ∃ z ∈ K, z.val.val = Phi.symm y ∧ Phi z.val.val = y := by
  let qU : U := ⟨q, hVU (subset_closure hq)⟩
  let C := connectedComponent qU
  let K : Set C := (fun z : C => z.val.val) ⁻¹' closure (V : Set M)
  have hcore := compact_core_of_nested_image_capture Phi V U hV hVU hsource hcapture
  have hK : IsCompact K :=
    (isClosed_connectedComponent (x := qU)).isClosedEmbedding_subtypeVal.isCompact_preimage
      hcore.1
  have hKne : K.Nonempty :=
    ⟨⟨qU, mem_connectedComponent⟩, subset_closure hq⟩
  have htarget : A ⊆ Phi.target := fun y hy => (hcore.2 y hy).1
  have hpre : IsPreconnected (Phi.symm '' A) :=
    hA.image Phi.symm (Phi.contMDiffOn_invFun.continuousOn.mono htarget)
  have hqsource : q ∈ Phi.source := hsource qU.property
  have hqinverse : Phi.symm (Phi q) = q := Phi.left_inv hqsource
  have hqimage : q ∈ Phi.symm '' A := ⟨Phi q, hpoint, hqinverse⟩
  have hsubset : Phi.symm '' A ⊆ (U : Set M) := by
    rintro z ⟨y, hy, rfl⟩
    exact hVU (hcore.2 y hy).2.1
  have hcomponent := hpre.subset_connectedComponentIn hqimage hsubset
  refine ⟨hK, hKne, ?_⟩
  intro y hy
  have hm := hcomponent (show Phi.symm y ∈ Phi.symm '' A from ⟨y, hy, rfl⟩)
  rw [connectedComponentIn_eq_image qU.property] at hm
  obtain ⟨z, hz, hzy⟩ := hm
  refine ⟨htarget hy, ⟨⟨z, hz⟩, ?_, hzy, ?_⟩⟩
  · change z.val ∈ closure (V : Set M)
    rw [hzy]
    exact (hcore.2 y hy).2.1
  · change Phi z.val = y
    rw [hzy]
    exact (hcore.2 y hy).2.2

/-- A genuinely connected captured open Riemannian ball puts every point
of a smaller closed ball into one fixed compact basepoint-component core.
The component is taken in the original OUTER domain U. -/
theorem compact_core_in_component_of_ball_capture [IsManifold J ∞ N]
    (Phi : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric J N)
    (V U : TopologicalSpace.Opens M) (q : M) (hq : q ∈ V)
    (hV : IsCompact (closure (V : Set M)))
    (hVU : closure (V : Set M) ⊆ U)
    (hsource : (U : Set M) ⊆ Phi.source)
    {r_goal r_cap : ℝ} (hr : 0 ≤ r_goal) (hrcap : r_goal < r_cap)
    (hcapture : riemannianBallOf g (Phi q) r_cap ⊆ Phi '' (V : Set M)) :
    let qU : U := ⟨q, hVU (subset_closure hq)⟩
    let C := connectedComponent qU
    let K : Set C := (fun z : C => z.val.val) ⁻¹' closure (V : Set M)
    IsCompact K ∧ K.Nonempty ∧
      ∀ y ∈ riemannianClosedBallOf g (Phi q) r_goal, y ∈ Phi.target ∧
        ∃ z ∈ K, z.val.val = Phi.symm y ∧ Phi z.val.val = y := by
  have hcap : 0 < r_cap := hr.trans_lt hrcap
  have hpoint : Phi q ∈ riemannianBallOf g (Phi q) r_cap := by
    change riemannianEDistOf g (Phi q) (Phi q) < ENNReal.ofReal r_cap
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hcap
  have hpre := (isPathConnected_riemannianBallOf g (Phi q) hcap).isConnected.2
  obtain ⟨hK, hKne, hinverse⟩ :=
    compact_core_in_component_of_preconnected_capture Phi V U q hq hV hVU hsource
      hpre hpoint hcapture
  refine ⟨hK, hKne, ?_⟩
  intro y hy
  apply hinverse y
  exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hcap).2 hrcap)

end DifferentialGeometry.PartialDiffeomorph
