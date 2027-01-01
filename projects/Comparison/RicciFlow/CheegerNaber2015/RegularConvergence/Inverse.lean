/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Capture

/-! A single genuine embedded neighborhood of the original compact regular set. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} [Finite J] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

theorem RegularChartFamily.IsLocalComparison.eventually_inverse_on_window
    {C : RegularChartFamily J N M g} {P : ∀ i, M i → N} {O L S : Set N}
    (hP : C.IsLocalComparison P O) (ho : IsOpen O) (hL : IsCompact L) (hSL : S ⊆ interior L)
    (hLO : L ⊆ O) (hS : IsCompact S) (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∃ e : OpenPartialHomeomorph N (M i),
      e.target = C.sourceWindow L i ∧ (e.symm : M i → N) = P i ∧ S ⊆ e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧ ∀ y ∈ S,
      ∃ j z, z ∈ closedBall 0 (C.inner j) ∧ e y = C.chart j i z ∧ dist (C.model j z) y < ε := by
  filter_upwards [hP.eventually_injOn_sourceWindow ho hL hLO,
    hP.eventually_covers_compact ho hS hSL hLO hcov,
    hP.eventually_controls_windows hL hLO hε] with i hi hcover htrack
  let V := C.sourceWindow L i
  have hV := C.isOpen_sourceWindow L i
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (P i) V := by
    intro x hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact (htrack j z hz).1.contMDiffWithinAt
  let a := hi.toPartialEquiv (P i) V
  have hop : IsOpenMap (V.domRestrict (P i)) := by
    intro W hW
    have he : V.domRestrict (P i) '' W = P i '' (Subtype.val '' W) := by rw [image_image]; rfl
    rw [he]
    have hs : Subtype.val '' W ⊆ V := by rintro x ⟨a, _, rfl⟩; exact a.property
    exact DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn («E» := E)
      (hV.isOpenMap_subtype_val W hW) (hsm.continuousOn.mono hs) (hi.mono hs)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict a hsm.continuousOn hop hV
  refine ⟨e.symm, rfl, rfl, hcover, hsm, fun y hy => ?_⟩
  have hev := e.map_target (hcover hy)
  obtain ⟨j, z, hz, hzy⟩ := mem_iUnion.mp hev
  have heq : P i (e.symm y) = y := e.right_inv (hcover hy)
  exact ⟨j, z, ball_subset_closedBall hz.1, hzy.symm, by rw [← heq, ← hzy]; exact (htrack j z hz).2⟩

variable [NeZero (Module.finrank ℝ (Coordinates n))] [IsManifold (𝓡 n) ∞ N] [SigmaCompactSpace N]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]

/-- Every sufficiently late original manifold contains an embedded open neighborhood of K.
Its inverse is smooth and every embedded point tracks an actual bounded harmonic parameter. -/
theorem RegularChartFamily.exists_eventually_aligned_inverse (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) {S : Set N} (hS : IsCompact S) (hne : S.Nonempty)
    (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ e : OpenPartialHomeomorph N (M i), S ⊆ e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧ ∀ y ∈ S,
      ∃ j z, z ∈ closedBall 0 (C.inner j) ∧ e y = C.chart j i z ∧ dist (C.model j z) y < ε := by
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  obtain ⟨O, P, ho, hSO, hP⟩ := C.exists_localComparison hg hS hne hcov
  obtain ⟨L, hL, hSL, hLO⟩ := exists_compact_between hS ho hSO
  filter_upwards [hP.eventually_inverse_on_window ho hL hSL hLO hS hcov hε] with i hi
  obtain ⟨e, _, _, hsrc, hsm, htrack⟩ := hi
  exact ⟨e, hsrc, hsm, htrack⟩

end DifferentialGeometry.HarmonicRadius
