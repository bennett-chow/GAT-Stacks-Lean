/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CoordinateClosedBallReverse
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedClosedBallReverse
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.RealProductLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Global Euclidean splitting with a specified coordinate from actual finite-ball product maps. -/
noncomputable section
universe uA
open Set Filter Metric WithLp
open scoped Topology
namespace Metric

/-- If every fixed ball eventually admits arbitrarily accurate based maps to
actual compact-factor products, its proper pointed limit is globally a product.
The same maps retain the specified original scalar functions, whose limit
is the first coordinate of the resulting global product isometry. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_real_product_of_eventual_ball_maps
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] {p : Z}
    (u : ∀ i, X i → ℝ) (v : Z → ℝ) (hv : LipschitzWith 1 v)
    (hlim : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (happ : ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, ∃ (A : Type uA) (dA : MetricSpace A),
        letI := dA
        ∃ (cA : CompactSpace A) (a : A),
          letI := cA
          let q : WithLp 2 (ℝ × A) := toLp 2 ((0 : ℝ), a)
          ∃ F : closedBall (o i) R → closedBall q R,
            F ⟨o i, mem_closedBall_self hR.le⟩ = ⟨q, mem_closedBall_self hR.le⟩ ∧
            (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε * R) ∧
            (∀ y, ∃ x, dist (F x) y ≤ ε * R) ∧
            ∀ x : closedBall (o i) R, dist (u i x) (F x : WithLp 2 (ℝ × A)).fst ≤ ε * R) :
    ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y) (F : Z ≃ᵢ WithLp 2 (ℝ × Y)),
        F p = toLp 2 ((0 : ℝ), b) ∧ ∀ z, (F z).fst = v z := by
  classical
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n
      dsimp only [R]
      linarith
    · exact tendsto_natCast_atTop_atTop
  have hεδ (n : ℕ) : ε n * R n = δ n := by
    dsimp only [ε, R, δ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  obtain ⟨φ, hφ, hφapp⟩ := extraction_forall_of_eventually
    (fun n => happ (R n) (hR n) (ε n) (hε n))
  choose A dA hA using hφapp
  let : ∀ i, MetricSpace (A i) := dA
  choose cA a F hF0 hFd hFden hFc using hA
  let : ∀ i, CompactSpace (A i) := cA
  have hprod : TendstoPointedGromovHausdorffWithCoordinates (fun i => WithLp 2 (ℝ × A i))
      (fun i => toLp 2 ((0 : ℝ), a i)) p (fun _ y => y.fst) v := by
    apply tendstoPointedGromovHausdorffWithCoordinates_of_closedBall_approximations_reverse
      (fun i => X (φ i)) (fun i => WithLp 2 (ℝ × A i))
      (fun i => o (φ i)) (fun i => toLp 2 ((0 : ℝ), a i)) p
      (fun i => u (φ i)) (fun _ y => y.fst) v 1
      (fun _ => LipschitzWith.mk_one WithLp.dist_fst_le)
      (hlim.comp hφ.tendsto_atTop) R δ δ (fun i => (hR i).le) hRtop
      tendsto_one_div_add_atTop_nhds_zero_nat tendsto_one_div_add_atTop_nhds_zero_nat F hF0
    · intro i x y
      simpa only [hεδ] using hFd i x y
    · intro i y
      simpa only [hεδ] using hFden i y
    · intro i x
      simpa only [hεδ] using hFc i x
  exact TendstoPointedGromovHausdorffWithCoordinates.exists_real_product_isometryEquiv
    A a v hv hprod
end Metric
