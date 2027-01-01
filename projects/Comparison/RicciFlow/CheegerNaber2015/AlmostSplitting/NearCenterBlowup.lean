/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.WeightedFiberLimit
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.PointedSequence

/-!
# Blowup of a near-center regular good fiber

A sequence of small-radius witnesses on the shrinking good slices supplies
the normalized centers and the common product and exact-slice limits.
-/

noncomputable section

open Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers HarmonicRadius

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- For the good regular fibers selected near the original basepoints, small elliptic
harmonic radius at the selected witnesses produces interior normalized centers.
The actual original slices in the rescaled ambient distances converge to the
transverse factor of the corresponding ambient product blowup. -/
theorem exists_exact_slice_product_blowup_from_nearCenter_witnesses
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {τ ε h : ℕ → ℝ} (hτ : ∀ i, τ i ≤ 1 / 4) (hε : Tendsto ε atTop (𝓝 0))
    (f : ∀ i, NearCenterGoodFiber (g i) (p i) (τ i) (ε i))
    (hh : Tendsto h atTop (𝓝 0))
    (hw : ∀ i, ellipticHarmonicRadius (g i) (1 / 2) 2 (f i).witness = ENNReal.ofReal (h i))
    (hpos : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) 1, euclideanTuple (f i).tuple y = (f i).value →
      0 < ellipticHarmonicRadius (g i) (1 / 2) 2 y) :
    ∃ (x : ∀ i, M i) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i),
      ∃ hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) (1 / 2),
      ∃ hxs : ∀ i, euclideanTuple (f i).tuple (x i) = (f i).value,
        (∀ i, t i ≤ h i) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ i, IsNormalizedFiberCenter (fun G => ellipticHarmonicRadius G (1 / 2) 2)
          (g i) (euclideanTuple (f i).tuple) (f i).value (x i) (t i) (h i) (ht i)) ∧
        HasExactSliceProductBlowup M g p x (fun i => (f i).tuple) (fun i => (f i).value) t ht
          (fun i => riemannianBallOf_mono _ _ (by norm_num) (hx i)) hxs := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  choose x hx hxs t ht hth hc using fun i =>
    exists_normalized_ellipticHarmonicRadius_fiber_center (g i) (hg i) (p i)
      (euclideanTuple (f i).tuple) (f i).value
      (HorizontalLift.contMDiffOn_euclideanTuple (f i).splitting.smooth).continuousOn
      (hpos i) (riemannianBallOf_mono _ _ (hτ i) (f i).near) (f i).fiber (hw i)
  exact ⟨x, t, ht, hx, hxs, hth, squeeze_zero (fun i => (ht i).le) hth hh, hc,
    exists_product_blowup_of_normalized_fiber_centers hn (by norm_num : 0 < (1 / 2 : ℝ))
      M g hg p x hRic (fun i => (f i).tuple) (fun i => (f i).value) (fun i => (f i).goodSet)
      hε ht hth hh (fun i => (f i).slicing) (by norm_num) (by norm_num) hx
      (fun i => (f i).good) hxs hc⟩

end DifferentialGeometry
