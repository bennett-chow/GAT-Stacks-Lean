/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-! # Selecting one closed connected source component

The manuscript does not explicitly require the closed source to be connected.
A compact manifold has finitely many open-and-closed connected components, so
one component contains a subsequence of the blow-up poles. The source Ricci
flow restricts to this actual compact connected open submanifold.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- One actual closed connected source component carries a subsequence of all
chosen blow-up poles, and the original source flow restricts to it. No
connectedness assumption is added to the closed blow-up source. -/
theorem exists_connected_closed_source_component
    (B : ClosedBlowupSource (E := E) (N := N)) :
    ∃ (U : TopologicalSpace.Opens N) (φ : ℕ → ℕ) (hcompact : IsCompact (univ : Set U)),
      IsClopen (U : Set N) ∧ ConnectedSpace U ∧
      StrictMono φ ∧ (∀ i, B.point (φ i) ∈ U) ∧
      (let : CompactSpace U := ⟨hcompact⟩
       IsSolutionOn (solutionOnRestrictOpen B.flow U)) := by
  classical
  let : CompactSpace N := ⟨B.closed⟩
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E N
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber
    (fun i => (B.point i : ConnectedComponents N))
  let P : ℕ → Prop := fun i => (B.point i : ConnectedComponents N) = c
  have hP : (Set.ofPred P).Infinite := Set.infinite_coe_iff.mp hc
  let φ := Nat.nth P
  have hφ : StrictMono φ := Nat.nth_strictMono hP
  have hm (i : ℕ) : (B.point (φ i) : ConnectedComponents N) = c :=
    Nat.nth_mem_of_infinite hP i
  let q := B.point (φ 0)
  let U : TopologicalSpace.Opens N := ⟨connectedComponent q, isOpen_connectedComponent⟩
  have hmem (i : ℕ) : B.point (φ i) ∈ U :=
    ConnectedComponents.coe_eq_coe'.mp ((hm i).trans (hm 0).symm)
  have hclopen : IsClopen (U : Set N) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hcompact : IsCompact (univ : Set U) :=
    isCompact_iff_isCompact_univ.mp hclopen.isClosed.isCompact
  have hconnected : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let : CompactSpace U := ⟨hcompact⟩
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact ⟨U, φ, hcompact, hclopen, hconnected, hφ, hmem,
    isSolutionOn_restrictOpen B.flow B.isSolution U⟩

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Restriction to an open component preserves the actual full curvature norm,
so the original pole curvature blow-up survives unchanged. -/
theorem sourceRmNormSq_restrictOpen {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (U : TopologicalSpace.Opens N)
    [SigmaCompactSpace U] (t : ℝ) (x : U) :
    sourceRmNormSq (solutionOnRestrictOpen S U) t x = sourceRmNormSq S t (x : N) := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  simp only [sourceRmNormSq, SolutionOn.family, solutionOnRestrictOpen, SolutionFamily.rm04]
  change Tensor0SBundle.normSq0S ((S.family.metric t).restrictOpen U) x 4
    (metricRm04 ((S.family.metric t).restrictOpen U) x) =
      Tensor0SBundle.normSq0S (S.family.metric t) (x : N) 4 (metricRm04 (S.family.metric t) _)
  rw [Tensor0SBundle.normSq0S_restrictOpen_apply]
  apply congrArg (fun A : Tensor0SBundle.Tensor0SSpace 4 𝓘(ℝ, E) (x : N) =>
    Tensor0SBundle.normSq0S (S.family.metric t) (x : N) 4 A)
  apply Tensor0SBundle.tensor0SSpace_ext (I := 𝓘(ℝ, E)) 4 (x : N)
  intro v
  have he := metricRm04StandardAt_restrictOpen (S.family.metric t) U x
    (v 0) (v 1) (v 2) (v 3)
  simp only [mfderiv_subtype_val_apply] at he
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    funext i
    fin_cases i <;> rfl
  change metricRm04 ((S.family.metric t).restrictOpen U) x
      (vec4 (v 0) (v 1) (v 2) (v 3)) =
    metricRm04 (S.family.metric t) (x : N) (vec4 (v 0) (v 1) (v 2) (v 3)) at he
  have hvU : (vec4 (v 0) (v 1) (v 2) (v 3) :
      Fin 4 → TangentSpace 𝓘(ℝ, E) x) = v := by
    funext i
    fin_cases i <;> rfl
  simp only [hv, hvU] at he
  convert he using 1
  rfl

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- A connected-source replacement retains the single original Ricci flow,
source times, scales, poles and curvature divergence after subsequence selection.
The inclusion of its carrier is the actual open-submanifold inclusion. -/
theorem exists_connected_closedBlowupSource
    (B : ClosedBlowupSource (E := E) (N := N)) :
    ∃ (U : TopologicalSpace.Opens N) (φ : ℕ → ℕ) (hc : IsCompact (univ : Set U)),
      let : CompactSpace U := ⟨hc⟩
      ∃ B' : ClosedBlowupSource (E := E) (N := U),
        ConnectedSpace U ∧ StrictMono φ ∧
        HEq B'.flow (solutionOnRestrictOpen B.flow U) ∧ B'.T = B.T ∧
        (∀ i, B'.time i = B.time (φ i)) ∧ (∀ i, B'.scale i = B.scale (φ i)) ∧
        ∀ i, (B'.point i : N) = B.point (φ i) := by
  obtain ⟨U, φ, hc, _, hconnected, hφ, hp, hflow⟩ :=
    exists_connected_closed_source_component B
  let : CompactSpace U := ⟨hc⟩
  let B' : ClosedBlowupSource (E := E) (N := U) := {
    dimension := B.dimension
    closed := hc
    T := B.T
    T_pos := B.T_pos
    flow := solutionOnRestrictOpen B.flow U
    isSolution := hflow
    time := fun i => B.time (φ i)
    time_mem := fun i => B.time_mem (φ i)
    time_mono := B.time_mono.comp hφ.monotone
    time_limit := B.time_limit.comp hφ.tendsto_atTop
    scale := fun i => B.scale (φ i)
    scale_pos := fun i => B.scale_pos (φ i)
    scale_limit := B.scale_limit.comp hφ.tendsto_atTop
    point := fun i => ⟨B.point (φ i), hp i⟩
    curvature_blowup := by
      simpa only [sourceRmNormSq_restrictOpen, Function.comp_def] using
        B.curvature_blowup.comp hφ.tendsto_atTop }
  exact ⟨U, φ, hc, B', hconnected, hφ, HEq.rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

end RicciFlow.VolumeDichotomy
