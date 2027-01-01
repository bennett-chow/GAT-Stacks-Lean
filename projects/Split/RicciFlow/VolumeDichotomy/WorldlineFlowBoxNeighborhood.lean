/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineCompactNeighborhood
import RicciFlow.VolumeDichotomy.WorldlineLocalDistance
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric

/-! # Actual open flow boxes around compact parts of a regular slice -/
noncomputable section
open Bundle Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- A compact part of a regular slice sits in one open carrier for an actual
fixed-carrier Ricci flow on a common two-sided time window. -/
theorem worldline_exists_open_flowBox_of_compact_slice_set {t : ℝ} (ht : t ∈ interior I)
    {n : ℕ} {K : Set (SliceManifold F t n)} (hK : IsCompact K) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ∃ ε > 0, ∃ U : Opens (SliceManifold F t n), K ⊆ U ∧
      Icc (t-ε) (t+ε) ⊆ I ∧
      (∀ y ∈ U, Icc (t-ε) (t+ε) ⊆ S.survivalTimes (y : F.regularPart)) ∧
      IsRicciFlowOn (SliceManifold.flowBoxMetric hI hIn hcompat U) (Icc (t-ε) (t+ε)) := by
  intro S
  let j := SliceManifold.toSpacetimeSlice (F := F) (t := t) (n := n) hI hIn hcompat
  have hj := SliceManifold.continuous_toSpacetimeSlice (F := F) (t := t) (n := n)
    hI hIn hcompat
  obtain ⟨ε,hε,V,hV,hKV,hwin,hsurv⟩ := worldline_exists_open_uniform_neighborhood S ht
    (hK.image hj)
  let U : Opens (SliceManifold F t n) := ⟨j ⁻¹' V,hV.preimage hj⟩
  have hU : ∀ y ∈ U, Icc (t-ε) (t+ε) ⊆ S.survivalTimes (y : F.regularPart) :=
    fun y hy => hsurv (j y) hy
  exact ⟨ε,hε,U,fun y hy => hKV (mem_image_of_mem j hy),hwin,hU,
    SliceManifold.isRicciFlowOn_flowBoxMetric hI hIn hcompat U hU⟩

/-- The actual flow-box metric, actual Ricci naturality and actual slice map
realize the compact-path distance estimate on the regular metric-flow spacetime. -/
theorem worldline_flowBox_distance_le_initial {t r : ℝ} {n : ℕ}
    (U : Opens (SliceManifold F t n)) {T : Set ℝ} (hT : Convex ℝ T)
    (ht : t ∈ T) (hr : r ∈ T) (htr : t ≤ r)
    (hsurv : ∀ y ∈ U, T ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart))
    (hRic : ∀ s ∈ T, ∀ y : SliceManifold F s n, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y v v)
    (p : SliceManifold F t n) (c : ℝ≥0)
    (hball : {q | riemannianEDistOf (SliceManifold.metric F t n) p q < c} ⊆ U)
    (x y : U)
    (hx : riemannianEDistOf (SliceManifold.metric F t n) p x < (c/3 : ℝ≥0))
    (hy : riemannianEDistOf (SliceManifold.metric F t n) p y < (c/3 : ℝ≥0)) :
    let hru := fun y hy => hsurv y hy hr
    let φ := SliceManifold.flowBoxMap hI hIn hcompat U r hru
    riemannianEDistOf (SliceManifold.metric F r n) (φ x) (φ y) ≤
      riemannianEDistOf (SliceManifold.metric F t n) x y := by
  intro hru φ
  apply worldline_distance_le_initial_of_local_flow (SliceManifold.metric F t n) U
    (SliceManifold.isRicciFlowOn_flowBoxMetric hI hIn hcompat U hsurv) hT
    (fun s hs z v => by
      rw [SliceManifold.ricciTensor_flowBoxMetric hI hIn hcompat U s
        (fun y hy => hsurv y hy hs)]
      exact hRic s hs _ _) ht hr htr
    (SliceManifold.flowBoxMetric_self hI hIn hcompat U) (SliceManifold.metric F r n) φ
    (SliceManifold.isLocalDiffeomorph_flowBoxMap hI hIn hcompat U r hru)
    (SliceManifold.flowBoxMetric_eq hI hIn hcompat U r hru).symm p c hball x y hx hy

end RicciFlow.VolumeDichotomy
