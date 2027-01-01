/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ProperMeasuredExhaustion
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedHausdorffApproximation
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.CompatibleApproximation
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakApproximation

/-! Compatible measurable approximations and weak measures on one proper pointed limit.
The actual source inclusions determine the overlap errors via their joint graphs. -/

noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology
namespace Metric
universe u

theorem exists_pointed_measured_exhaustion_with_restrictions
    (X : ℕ → ℕ → Type*) [∀ m n, MetricSpace (X m n)]
    [∀ m n, CompactSpace (X m n)] [∀ m n, Nonempty (X m n)]
    [∀ m n, MeasurableSpace (X m n)] [∀ m n, BorelSpace (X m n)]
    (Z : ℕ → Type u) [∀ m, MetricSpace (Z m)] [∀ m, CompactSpace (Z m)]
    [∀ m, MeasurableSpace (Z m)] [∀ m, BorelSpace (Z m)]
    (inc : ∀ m n, X m n → X (m + 1) n) (hi : ∀ m n, Isometry (inc m n))
    (e : ∀ m n, X m n → Z m) (he : ∀ m n, Isometry (e m n))
    (L : ∀ m, NonemptyCompacts (Z m)) (j : ∀ m, L m → L (m + 1))
    (hj : ∀ m, Isometry (j m)) (p : ∀ m, L m)
    (hp : ∀ m, j m (p m) = p (m + 1))
    (o : ∀ m n, X m n)
    (hpoint : ∀ m, Tendsto (fun n => e m n (o m n)) atTop (𝓝 (p m : Z m)))
    (hL : ∀ m, Tendsto (fun n => hausdorffDist (range (e m n)) (L m : Set (Z m)))
      atTop (𝓝 0))
    (hgraph : ∀ m, Tendsto (fun n => hausdorffDist
      (range fun x => (e m n x, e (m + 1) n (inc m n x)))
      (range fun x : L m => ((x : Z m), (j m x : Z (m + 1))))) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : Monotone R) (hRtop : Tendsto R atTop atTop) (hR0 : 1 ≤ R 0)
    (σ : ∀ m n, FiniteMeasure (X m n)) (μ : ∀ m, FiniteMeasure (Z m))
    (hμ : ∀ m, Tendsto (fun n => (σ m n).map (e m n)) atTop (𝓝 (μ m)))
    (hsupp : ∀ m, (μ m : Measure (Z m)).support = (L m : Set (Z m)))
    (hunit : μ 0 (ball (p 0 : Z 0) 1) = 1)
    (hbound : ∀ m, (L m : Set (Z m)) ⊆ closedBall (p m : Z m) (R m))
    (hcapture : ∀ m, ball (p (m + 1) : Z (m + 1)) (R m) ∩
      (L (m + 1) : Set (Z (m + 1))) ⊆ range (fun x : L m => (j m x : Z (m + 1))))
    (hcompat : ∀ m, ((μ m).comap (Subtype.val : L m → Z m)).map
      (fun x => (j m x : Z (m + 1))) =
        (μ (m + 1)).restrict (ball (p (m + 1) : Z (m + 1)) (R m))) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y),
      let : MeasurableSpace Y := borel Y
      let : BorelSpace Y := ⟨rfl⟩
      ∃ (k : ∀ m, L m → Y) (b : Y) (ν : Measure Y)
        (F : ∀ m n, X m n → Y) (δ ε : ℕ → ℕ → ℝ),
        (∀ m, Isometry (k m)) ∧ (∀ m, k (m + 1) ∘ j m = k m) ∧
        (∀ m, k m (p m) = b) ∧ (⋃ m, range (k m)) = univ ∧
        (∀ m, ball b (R m) ⊆ range (k m)) ∧
        (∀ m, range (k m) ⊆ closedBall b (R m)) ∧
        IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
        (∀ m, ν.restrict (ball b (R m)) =
          ((μ m : Measure (Z m)).comap (Subtype.val : L m → Z m)).map (k m)) ∧
        (∀ m n, Measurable (F m n)) ∧ (∀ m n, F m n (o m n) = b) ∧
        (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
        (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
        (∀ m n x y, |dist (F m n x) (F m n y) - dist x y| ≤ 2 * δ m n) ∧
        (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
        (∀ m, Tendsto (ε m) atTop (𝓝 0)) ∧
        (∀ m n x, dist (F m n x) (F (m + 1) n (inc m n x)) ≤ ε m n) ∧
        (∀ m, Tendsto (fun n => (σ m n).map (F m n)) atTop
          (𝓝 (((μ m).comap (Subtype.val : L m → Z m)).map (k m)))) ∧
        (∀ m r, (μ m : Measure (Z m)) (sphere (p m : Z m) r) = 0 →
          Tendsto (fun n => ((σ m n).restrict (ball (o m n) r)).map (F m n)) atTop
            (𝓝 ((((μ m).comap (Subtype.val : L m → Z m)).map (k m)).restrict (ball b r)))) := by
  classical
  obtain ⟨Y, mY, pY, hY⟩ := NonemptyCompacts.exists_proper_measured_exhaustion
    Z L j hj p hp R hR hRtop hR0 μ hsupp hunit hbound hcapture hcompat
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨k, b, ν, hk, hkj, hkp, hcover, hcap, hkb, hνloc, hνsupp, hνunit, hνrest⟩ := hY
  choose F δ hFm hFo hδpos hδlim herr hdist hdense using fun m =>
    exists_pointed_measurable_hausdorff_approximations (X m) (e m) (he m)
      (L m) (hL m) (o m) (p m) (hpoint m)
  let G (m n : ℕ) := k m ∘ F m n
  let ε (m n : ℕ) := δ m n + δ (m + 1) n + 2 * hausdorffDist
    (range fun x => (e m n x, e (m + 1) n (inc m n x)))
    (range fun x : L m => ((x : Z m), (j m x : Z (m + 1))))
  refine ⟨Y, mY, pY, k, b, ν, G, δ, ε, hk, hkj, hkp, hcover, hcap, hkb,
    hνloc, hνsupp, hνunit, hνrest,
    (fun m n => (hk m).continuous.measurable.comp (hFm m n)),
    (fun m n => by dsimp [G]; rw [hFo, hkp]), hδpos, hδlim,
    (fun m n x => hkb m (mem_range_self (F m n x))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n x y
    simpa only [G, Function.comp_apply, (hk m).dist_eq] using hdist m n x y
  · intro m n z hz
    obtain ⟨w, rfl⟩ := hcap m hz
    obtain ⟨x, hx⟩ := hdense m n w
    exact ⟨x, by simpa only [G, Function.comp_apply, (hk m).dist_eq] using hx⟩
  · intro m
    simpa only [ε, zero_add, mul_zero] using
      ((hδlim m).add (hδlim (m + 1))).add ((hgraph m).const_mul 2)
  · intro m n x
    exact dist_compatible_approximations_le (e m n) (e (m + 1) n ∘ inc m n)
      (he m n).continuous ((he (m + 1) n).continuous.comp (hi m n).continuous)
      (L m) (L (m + 1)) (j m) (hj m).continuous (k m) (k (m + 1))
      (hk m) (hk (m + 1)) (hkj m) (F m n) (F (m + 1) n ∘ inc m n)
      (herr m n) (fun x => herr (m + 1) n (inc m n x)) x
  · intro m
    have ht := FiniteMeasure.tendsto_map_to_compact_of_uniform_dist
      (σ m) (e m) (fun n => (he m n).continuous.measurable) (L m) (F m) (hFm m)
      (hμ m) (hsupp m).subset (hδlim m) (herr m)
    have hh := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (hk m).continuous
    apply hh.congr
    intro n
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_map]
    exact Measure.map_map (hk m).continuous.measurable (hFm m n)
  · intro m r hsphere
    have ht := FiniteMeasure.tendsto_restrict_map_to_compact_of_uniform_dist
      (σ m) (e m) (he m) (L m) (F m) (hFm m) (o m) (p m) (hpoint m)
      (hμ m) (hsupp m).subset (hδlim m) (herr m) r hsphere
    have hh := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (hk m).continuous
    rw [FiniteMeasure.map_comap_restrict_ball_of_isometry (L m) (μ m)
      (k m) (hk m) (p m) r, hkp m] at hh
    apply hh.congr
    intro n
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_map]
    exact Measure.map_map (hk m).continuous.measurable (hFm m n)

/-- The cofinal-radius projection of the stronger restriction theorem. -/
theorem exists_pointed_measured_exhaustion
    (X : ℕ → ℕ → Type*) [∀ m n, MetricSpace (X m n)]
    [∀ m n, CompactSpace (X m n)] [∀ m n, Nonempty (X m n)]
    [∀ m n, MeasurableSpace (X m n)] [∀ m n, BorelSpace (X m n)]
    (Z : ℕ → Type u) [∀ m, MetricSpace (Z m)] [∀ m, CompactSpace (Z m)]
    [∀ m, MeasurableSpace (Z m)] [∀ m, BorelSpace (Z m)]
    (inc : ∀ m n, X m n → X (m + 1) n) (hi : ∀ m n, Isometry (inc m n))
    (e : ∀ m n, X m n → Z m) (he : ∀ m n, Isometry (e m n))
    (L : ∀ m, NonemptyCompacts (Z m)) (j : ∀ m, L m → L (m + 1))
    (hj : ∀ m, Isometry (j m)) (p : ∀ m, L m)
    (hp : ∀ m, j m (p m) = p (m + 1))
    (o : ∀ m n, X m n)
    (hpoint : ∀ m, Tendsto (fun n => e m n (o m n)) atTop (𝓝 (p m : Z m)))
    (hL : ∀ m, Tendsto (fun n => hausdorffDist (range (e m n)) (L m : Set (Z m)))
      atTop (𝓝 0))
    (hgraph : ∀ m, Tendsto (fun n => hausdorffDist
      (range fun x => (e m n x, e (m + 1) n (inc m n x)))
      (range fun x : L m => ((x : Z m), (j m x : Z (m + 1))))) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : Monotone R) (hRtop : Tendsto R atTop atTop) (hR0 : 1 ≤ R 0)
    (σ : ∀ m n, FiniteMeasure (X m n)) (μ : ∀ m, FiniteMeasure (Z m))
    (hμ : ∀ m, Tendsto (fun n => (σ m n).map (e m n)) atTop (𝓝 (μ m)))
    (hsupp : ∀ m, (μ m : Measure (Z m)).support = (L m : Set (Z m)))
    (hunit : μ 0 (ball (p 0 : Z 0) 1) = 1)
    (hbound : ∀ m, (L m : Set (Z m)) ⊆ closedBall (p m : Z m) (R m))
    (hcapture : ∀ m, ball (p (m + 1) : Z (m + 1)) (R m) ∩
      (L (m + 1) : Set (Z (m + 1))) ⊆ range (fun x : L m => (j m x : Z (m + 1))))
    (hcompat : ∀ m, ((μ m).comap (Subtype.val : L m → Z m)).map
      (fun x => (j m x : Z (m + 1))) =
        (μ (m + 1)).restrict (ball (p (m + 1) : Z (m + 1)) (R m))) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y),
      let : MeasurableSpace Y := borel Y
      let : BorelSpace Y := ⟨rfl⟩
      ∃ (k : ∀ m, L m → Y) (b : Y) (ν : Measure Y)
        (F : ∀ m n, X m n → Y) (δ ε : ℕ → ℕ → ℝ),
        (∀ m, Isometry (k m)) ∧ (∀ m, k (m + 1) ∘ j m = k m) ∧
        (∀ m, k m (p m) = b) ∧ (⋃ m, range (k m)) = univ ∧
        (∀ m, ball b (R m) ⊆ range (k m)) ∧
        (∀ m, range (k m) ⊆ closedBall b (R m)) ∧
        IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
        (∀ m, ν.restrict (ball b (R m)) =
          ((μ m : Measure (Z m)).comap (Subtype.val : L m → Z m)).map (k m)) ∧
        (∀ m n, Measurable (F m n)) ∧ (∀ m n, F m n (o m n) = b) ∧
        (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
        (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
        (∀ m n x y, |dist (F m n x) (F m n y) - dist x y| ≤ 2 * δ m n) ∧
        (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
        (∀ m, Tendsto (ε m) atTop (𝓝 0)) ∧
        (∀ m n x, dist (F m n x) (F (m + 1) n (inc m n x)) ≤ ε m n) ∧
        (∀ m, Tendsto (fun n => (σ m n).map (F m n)) atTop
          (𝓝 (((μ m).comap (Subtype.val : L m → Z m)).map (k m)))) := by
  obtain ⟨Y, mY, pY, hY⟩ := exists_pointed_measured_exhaustion_with_restrictions
    X Z inc hi e he L j hj p hp o hpoint hL hgraph R hR hRtop hR0 σ μ hμ hsupp hunit
    hbound hcapture hcompat
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨k, b, ν, F, δ, ε, hk, hkj, hkp, hcover, hcap, hkb, hloc, hs, hu, hr,
    hFm, hFo, hδp, hδlim, hFb, hdist, hdense, hεlim, hε, hweak, _⟩ := hY
  exact ⟨Y, mY, pY, k, b, ν, F, δ, ε, hk, hkj, hkp, hcover, hcap, hkb, hloc, hs, hu, hr,
    hFm, hFo, hδp, hδlim, hFb, hdist, hdense, hεlim, hε, hweak⟩
end Metric
