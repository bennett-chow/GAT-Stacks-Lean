/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean WidthBeforeSurgery.lean
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildLengthComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Comparison

open Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width
open scoped Topology NNReal ENNReal

namespace RicciFlow.Book.DiskWidth

universe u

-- BEGIN READER uniform_width_before_cut
/-- One incoming time neighborhood works for every retained child and every class.
The comparison maps do not vary with the incoming time. -/
theorem uniform_width_before_cut {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (supports : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (H.time i.succ), ∀ (c : ConnectedComponents (H.stage i.succ).Carrier)
      (ξ : FreeContractibleSphereClass (G.Parent c).Carrier),
      let f := (supports c).canonicalWholeParentMap
      classWidth ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (FreeHomotopyClass.map (contractibleLoopPostcompose f) ξ) ≤
        (1 + ε) ^ 2 * classWidth ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) ξ := by
  obtain ⟨maps, hmaps, s₀, hs₀, ell, _, hlim, hdist⟩ := G.child_comparison_metric supports
  have hnear : ∀ᶠ s in 𝓝[<] (H.time i.succ), ell s ≤ 1 + ε :=
    hlim.eventually_le_const (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hs₀.2, hnear] with s hs hell
  intro c ξ
  let : ConnectedSpace (G.Parent c).Carrier :=
    (H.stage i.castSucc).component_connected (G.transition.childParent c)
  let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
  let L : ℝ≥0 := ⟨1 + ε, by positivity⟩
  apply rfs_width_lipschitz _ _ (supports c).canonicalWholeParentMap L _ ξ
  intro x y
  have hxy := hdist c s hs x y
  rw [hmaps c] at hxy
  apply hxy.trans
  apply mul_le_mul_left
  change ENNReal.ofReal (ell s) ≤ ↑L
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hell

-- END READER uniform_width_before_cut

end RicciFlow.Book.DiskWidth
