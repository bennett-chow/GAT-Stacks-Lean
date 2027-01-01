/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedPiCoordinateCompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateLipschitz
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinatePostcompose
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! One sharp Euclidean coordinate limit from the original finite family. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Metric

/-- Original centered Euclidean maps with near-unit Lipschitz bounds on every
fixed ball construct a joint sharp Euclidean limit on the prescribed proper
pointed space. One subsequence and one family of metric maps serve all entries. -/
theorem TendstoPointedGromovHausdorff.exists_euclidean_coordinate_subseq
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (hlim : TendstoPointedGromovHausdorff X o p)
    {ι : Type*} [Fintype ι] (u : ∀ i, X i → EuclideanSpace ℝ ι)
    (hu0 : ∀ i, u i (o i) = 0)
    (hLip : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (ball (o i) R)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → EuclideanSpace ℝ ι,
      LipschitzWith 1 v ∧ v p = 0 ∧
      TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
        (fun i => o (φ i)) p (fun i => u (φ i)) v := by
  have hπ : LipschitzWith 1 (@WithLp.ofLp 2 (ι → ℝ)) :=
    PiLp.lipschitzWith_ofLp 2 (fun _ : ι => ℝ)
  have hsup : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (fun x => (u i x).ofLp) (ball (o i) R) := by
    intro R hR K hK
    filter_upwards [hLip R hR K hK] with i hi
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh : dist (u i x).ofLp (u i y).ofLp ≤ dist (u i x) (u i y) := by
      simpa only [NNReal.coe_one, one_mul] using hπ.dist_le_mul (u i x) (u i y)
    exact hh.trans (hi.dist_le_mul x hx y hy)
  obtain ⟨φ, hφ, w, hw, hw0, hc⟩  := TendstoPointedGromovHausdorff.exists_pi_coordinate_subseq
    X o p hlim (fun i x => (u i x).ofLp) (fun i => by rw [hu0]; rfl) hsup
  let v : Z → EuclideanSpace ℝ ι := fun z => WithLp.toLp 2 (w z)
  have hvc : Continuous v := (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp hw.continuous
  have hcoord : TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
      (fun i => o (φ i)) p (fun i => u (φ i)) v := by
    exact hc.postcomp (WithLp.toLp 2) (PiLp.lipschitzWith_toLp 2 (fun _ : ι => ℝ))
  refine ⟨φ, hφ, v, hcoord.lipschitzWith_one hvc ?_, ?_, hcoord⟩
  · intro R hR K hK
    exact hφ.tendsto_atTop.eventually (hLip R hR K hK)
  · change WithLp.toLp 2 (w p) = 0
    rw [hw0]
    rfl
end Metric
