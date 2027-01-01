/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.HausdorffGraphMeasure
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakMovingRestriction

/-! Actual source restrictions pass through the same limiting compact graph. -/

noncomputable section
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology
namespace MeasureTheory.FiniteMeasure

/-- Moving-ball source restrictions identify the two weak limits through their original graph. -/
theorem map_comap_eq_restrict_of_compact_graphs
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : ∀ n, X n → A) (f : ∀ n, X n → B)
    (he : ∀ n, Continuous (e n)) (hf : ∀ n, Continuous (f n))
    (L : NonemptyCompacts A) (j : L → B) (hj : Continuous j)
    (σ : ∀ n, FiniteMeasure (X n)) (τ : ℕ → FiniteMeasure B)
    (μ : FiniteMeasure A) (ν : FiniteMeasure B)
    (hμ : Tendsto (fun n => (σ n).map (e n)) atTop (𝓝 μ))
    (hν : Tendsto τ atTop (𝓝 ν))
    (hG : Tendsto (fun n => hausdorffDist (range fun x => (e n x, f n x))
      (range fun x : L => ((x : A), j x))) atTop (𝓝 0))
    {ps : ℕ → B} {p : B} (hp : Tendsto ps atTop (𝓝 p))
    {rs : ℕ → ℝ} {r : ℝ} (hr : Tendsto rs atTop (𝓝 r))
    (hsphere : (ν : Measure B) (sphere p r) = 0)
    (hrestrict : ∀ᶠ n in atTop, (σ n).map (f n) = (τ n).restrict (ball (ps n) (rs n))) :
    (μ.comap (Subtype.val : L → A)).map j = ν.restrict (ball p r) := by
  apply map_comap_of_tendsto_compact_graphs X e f he hf L j hj σ μ _ hμ _ hG
  apply (tendsto_restrict_ball_of_sphere_null hν hp hr hsphere).congr'
  filter_upwards [hrestrict] with n hn
  exact hn.symm
end MeasureTheory.FiniteMeasure
