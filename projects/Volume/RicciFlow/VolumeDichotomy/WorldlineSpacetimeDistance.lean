/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineFlowBoxNeighborhood
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # Distance comparison for the actual spacetime survival maps -/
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

/-- The actual spacetime distance decreases between transported points once a
sufficiently large initial slice ball lies in a common open survival carrier.
The carrier and its actual Ricci flow are produced from compactness by
`worldline_exists_open_flowBox_of_compact_slice_set`. -/
theorem worldline_sliceEDist_le_initial {t r : ℝ} {n : ℕ}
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
    let S := F.regularPartSpacetime hI hIn hcompat
    S.sliceEDist r (S.survivalPoint ((x : SliceManifold F t n) : F.regularPart) r)
      (S.survivalPoint ((y : SliceManifold F t n) : F.regularPart) r) ≤
      S.sliceEDist t ((x : SliceManifold F t n) : F.regularPart)
        ((y : SliceManifold F t n) : F.regularPart) := by
  intro S
  let hru := fun y hy => hsurv y hy hr
  let φ := SliceManifold.flowBoxMap hI hIn hcompat U r hru
  calc
    S.sliceEDist r (S.survivalPoint ((x : SliceManifold F t n) : F.regularPart) r)
      (S.survivalPoint ((y : SliceManifold F t n) : F.regularPart) r) =
      riemannianEDistOf (SliceManifold.metric F r n) (φ x) (φ y) :=
        SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat (φ x) (φ y)
    _ ≤ riemannianEDistOf (SliceManifold.metric F t n) x y :=
      worldline_flowBox_distance_le_initial F hI hIn hcompat U hT ht hr htr hsurv hRic
        p c hball x y hx hy
    _ = S.sliceEDist t ((x : SliceManifold F t n) : F.regularPart)
        ((y : SliceManifold F t n) : F.regularPart) :=
      (SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat
        (x : SliceManifold F t n) (y : SliceManifold F t n)).symm

end RicciFlow.VolumeDichotomy
