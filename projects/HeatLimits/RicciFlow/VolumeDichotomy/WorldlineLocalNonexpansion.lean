/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineSpacetimeDistance

/-! # Actual short-time nonexpansion from a compact initial slice ball -/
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

/-- A compact metric ball in the initial slice produces a real survival window
and actual spacetime distance nonexpansion for points in its inner third.
Completeness can supply compactness of arbitrarily large initial balls. -/
theorem worldline_exists_local_nonexpansion {t : ℝ} (ht : t ∈ interior I) (n : ℕ)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y v v)
    (p : SliceManifold F t n) (c : ℝ≥0) (hc : 0 < c)
    (hK : IsCompact (riemannianClosedBallOf (SliceManifold.metric F t n) p c))
    (x y : SliceManifold F t n)
    (hx : riemannianEDistOf (SliceManifold.metric F t n) p x < (c/3 : ℝ≥0))
    (hy : riemannianEDistOf (SliceManifold.metric F t n) p y < (c/3 : ℝ≥0)) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ∃ ε > 0, ∀ r ∈ Icc t (t+ε),
      r ∈ S.survivalTimes (x : F.regularPart) ∧
      r ∈ S.survivalTimes (y : F.regularPart) ∧
      S.sliceEDist r (S.survivalPoint (x : F.regularPart) r)
        (S.survivalPoint (y : F.regularPart) r) ≤
          S.sliceEDist t (x : F.regularPart) (y : F.regularPart) := by
  intro S
  obtain ⟨ε,hε,U,hKU,hwindow,hsurv,_⟩ :=
    worldline_exists_open_flowBox_of_compact_slice_set F hI hIn hcompat ht hK
  have hball : {q | riemannianEDistOf (SliceManifold.metric F t n) p q < c} ⊆ U := by
    intro q hq
    apply hKU
    change riemannianEDistOf (SliceManifold.metric F t n) p q ≤ ENNReal.ofReal (c : ℝ)
    simpa only [ENNReal.ofReal_coe_nnreal] using hq.le
  have hthird : (c/3 : ℝ≥0) ≤ c := div_le_self (by positivity) (by norm_num)
  have hxU : x ∈ U := hball (hx.trans_le (by exact_mod_cast hthird))
  have hyU : y ∈ U := hball (hy.trans_le (by exact_mod_cast hthird))
  refine ⟨ε,hε, ?_⟩
  intro r hr
  have htW : t ∈ Icc (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
  have hrW : r ∈ Icc (t-ε) (t+ε) := ⟨by linarith [hr.1],hr.2⟩
  refine ⟨hsurv x hxU hrW,hsurv y hyU hrW, ?_⟩
  exact worldline_sliceEDist_le_initial F hI hIn hcompat U (convex_Icc _ _) htW hrW hr.1
    hsurv (fun s hs => hRic s (hwindow hs)) p c hball ⟨x,hxU⟩ ⟨y,hyU⟩ hx hy

end RicciFlow.VolumeDichotomy
