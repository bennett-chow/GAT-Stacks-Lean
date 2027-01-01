/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProperInductiveLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedHausdorffApproximation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-! Assembly of an actual proper pointed limit from compact ball realizations. -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology
namespace Metric
universe uZ

/-- Compatible compact stages capturing their inner balls produce an actual
proper pointed limit of the original source spaces. -/
theorem exists_pointed_limit_of_compact_ball_realizations
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (o : ∀ i, X i) (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m)
    (hmono : Monotone R) (hRtop : Tendsto R atTop atTop)
    (Z : ℕ → Type uZ) [∀ m, MetricSpace (Z m)]
    (e : ∀ m i, closedBall (o i) (R m) → Z m) (he : ∀ m i, Isometry (e m i))
    (L : ∀ m, NonemptyCompacts (Z m))
    (hL : ∀ m, Tendsto (fun i => hausdorffDist (range (e m i)) (L m : Set (Z m)))
      atTop (𝓝 0))
    (j : ∀ m, L m → L (m + 1)) (hj : ∀ m, Isometry (j m))
    (p : ∀ m, L m) (hp : ∀ m, j m (p m) = p (m + 1))
    (hpoint : ∀ m, Tendsto (fun i => e m i ⟨o i, mem_closedBall_self (hR m)⟩)
      atTop (𝓝 (p m : Z m)))
    (hcap : ∀ m, ball (p (m + 1)) (R m) ⊆ range (j m)) :
    ∃ (Y : Type uZ) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y), TendstoPointedGromovHausdorff X o b := by
  classical
  let Y := InductiveLimit hj
  let : ProperSpace Y :=
    properSpace_inductiveLimit_of_ball_capture hj p hp R hmono hRtop hcap
  let k (m : ℕ) := toInductiveLimit hj m
  let b : Y := k 0 (p 0)
  have hk (m : ℕ) : Isometry (k m) := toInductiveLimit_isometry hj m
  have hkb (m : ℕ) : k m (p m) = b := toInductiveLimit_basepoint hj p hp m
  have hcapture (m : ℕ) : ball b (R m) ⊆ range (k m) :=
    ball_subset_range_toInductiveLimit hj p hp R hmono hcap m
  let B (m i : ℕ) : Type _ := ↥(closedBall (o i) (R m))
  let oi (m i : ℕ) : B m i := ⟨o i, mem_closedBall_self (hR m)⟩
  let : ∀ m i, Nonempty (B m i) := fun m i => ⟨oi m i⟩
  let : ∀ m i, MeasurableSpace (B m i) := fun m i => borel (B m i)
  let : ∀ m i, BorelSpace (B m i) := fun _ _ => ⟨rfl⟩
  let : ∀ m, MeasurableSpace (Z m) := fun m => borel (Z m)
  let : ∀ m, BorelSpace (Z m) := fun _ => ⟨rfl⟩
  choose F δ _ hF0 _ hδ _ hFd hFden using fun m =>
    exists_pointed_measurable_hausdorff_approximations (B m) (e m) (he m)
      (L m) (hL m) (oi m) (p m) (hpoint m)
  let G (m i : ℕ) : closedBall (o i) (R m) → Y := k m ∘ F m i
  refine ⟨Y, inferInstance, inferInstance, b, ?_⟩
  apply tendstoPointedGromovHausdorff_of_exhausting_approximations X o b R hR hRtop
    G (fun m i => ?_) δ hδ (fun m i x y => ?_) (fun m i y hy => ?_)
  · exact (congrArg (k m) (hF0 m i)).trans (hkb m)
  · simpa only [G, Function.comp_apply, (hk m).dist_eq] using hFd m i x y
  · obtain ⟨z, rfl⟩ := hcapture m hy
    obtain ⟨x, hx⟩ := hFden m i z
    exact ⟨x, by simpa only [G, Function.comp_apply, (hk m).dist_eq] using hx⟩
end Metric
