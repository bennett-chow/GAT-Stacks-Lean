/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcommonlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointenlarge

/-! # Proper gaps determine the terminal markings

Replacing the metric outside (0,T) can change the completed heat gaps there.
The markings, the joint distortion and the ordered supremum use only (0,T).
-/

noncomputable section

open Set Filter CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {N : Type*} {T : ℝ} {G G' : ℝ → N → N → ℝ}

/-- Keep the full set of values used in the supremum, including early times. -/
theorem prescribed_gap_ordered {D : N → N → ℝ} (he : EqOn G G' (Ioo 0 T))
    (ho : nativeDiscPointOrdered T G D) : nativeDiscPointOrdered T G' D := by
  intro y z
  have h : EqOn (fun s => G s y z) (fun s => G' s y z) (Ioo 0 T) :=
    fun _ hs => congrFun (congrFun (he hs) y) z
  refine ⟨(ho y z).1.congr h, ?_, ?_⟩
  · rw [← h.image_eq]
    exact (ho y z).2.1
  intro s hs
  rw [← he hs]
  exact (ho y z).2.2 s hs

private theorem proper_gap_limit (hT : 0 < T) (he : EqOn G G' (Ioo 0 T)) :
    (fun y z => limUnder (𝓝[<] T) (fun s => G s y z)) =
      (fun y z => limUnder (𝓝[<] T) (fun s => G' s y z)) := by
  funext y z
  unfold Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  exact congrFun (congrFun (he hs) y) z

variable [TopologicalSpace N]

/-- The same terminal homeomorphism witnesses both marked limits. -/
theorem prescribed_gap_marked {W Z : Type*} [PseudoMetricSpace Z]
    {j : W → Z} {q : W → N}
    (hT : 0 < T) (he : EqOn G G' (Ioo 0 T)) (hm : nativeDiscMarkedLimit j q T G) :
    nativeDiscMarkedLimit j q T G' := by
  obtain ⟨e, hej, hu, hlim, hd, huniq⟩ := hm
  refine ⟨e, hej, hu, ?_, hd.trans (proper_gap_limit hT he), ?_⟩
  · refine (tendstoUniformly_congr ?_).mp hlim
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact funext fun p => congrFun (congrFun (he hs) p.1) p.2
  intro Δ hΔ
  apply huniq
  intro y z
  apply (hΔ y z).congr'
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  exact congrFun (congrFun (he hs).symm y) z

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)

/-- Keep the proper completions, their maps and their distortion bounds fixed. -/
theorem prescribed_gap_joint [ConnectedSpace V]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {g : ℝ → SmoothRiemannianMetric II V} {p : V → N} {e : X ≃ₜ N}
    (hT : 0 < T) (he : EqOn G G' (Ioo 0 T)) (hj : nativeDiscPointJoint g T p e G) :
    nativeDiscPointJoint g T p e G' := by
  refine ⟨hj.1.trans (proper_gap_limit hT he), ?_⟩
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hT, hj.2 ε hε] with t ht hslice
  rw [← he ht]
  exact hslice

/-- Apply the comparison on the full isomorphism open. -/
theorem prescribed_gap_enlarge {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {k : SmoothRiemannianMetric II O} {q : O → N}
    (hT : 0 < T) (he : EqOn G G' (Ioo 0 T))
    (hl : nativeDiscPointEnlarge O k q T G) : nativeDiscPointEnlarge O k q T G' :=
  ⟨prescribed_gap_marked hT he hl.1, fun e hj => prescribed_gap_ordered he (hl.2 e hj)⟩

/-- The same comparison works on each retained connected Zariski open. -/
theorem prescribed_gap_full [SigmaCompactSpace V]
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {k : SmoothRiemannianMetric II O} {q : O → N}
    {X X' : Scheme.{0}} {π : X ⟶ X'}
    {r : V → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hT : 0 < T) (he : EqOn G G' (Ioo 0 T))
    (hf : nativeDiscPointFull π r O q k T G) : nativeDiscPointFull π r O q k T G' := by
  refine ⟨prescribed_gap_marked hT he hf.1, ?_⟩
  intro U
  obtain ⟨D, hD, hret⟩ := hf.2 U
  refine ⟨D, hD, ?_⟩
  intro hn hp
  obtain ⟨hd, hmetric, hmark⟩ := @hret hn hp
  exact ⟨hd, hmetric, prescribed_gap_marked hT he hmark⟩

end MMPCheck

end
