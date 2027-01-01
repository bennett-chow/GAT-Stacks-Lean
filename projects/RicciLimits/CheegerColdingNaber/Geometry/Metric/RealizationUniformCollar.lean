/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.IntrinsicCollarTransplant
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Actual intrinsic competitors transported from a compact limit boundary class. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Uniform realization convergence to two functions in the same compact
boundary class gives uniform source collar convergence. The source competitors
need not equal the ambient function exactly. -/
theorem uniform_collar_convergence_of_realization_convergence
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (o : ∀ i, M i)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    {F H₀ : Z → ℝ} {A B : ℝ≥0} (hF : LipschitzWith A F) (hH : LipschitzWith B H₀)
    {r : ℝ} (hr : r < 1)
    (hag : ∀ z ∈ (S : Set Z), r ≤ dist O z → F z = H₀ z)
    (f u : ∀ i, M i → ℝ)
    (hfclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |f i x - F (e i x)| < ε)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x ∈ riemannianBallOf (g i) (o i) 1 \
          riemannianBallOf (g i) (o i) ((1 + r) / 2), |f i x - u i x| < ε := by
  obtain ⟨a, _, heq, hcollar⟩ := exists_intrinsic_lipschitz_collar_transplant
    M g o e he S O hcenter hHaus hF hH hr hag u hclose
  intro ε hε
  filter_upwards [hfclose (ε / 2) (by positivity), hcollar (ε / 2) (by positivity)] with i hi hj
  intro x hx
  have hxc : x ∈ riemannianClosedBallOf (g i) (o i) 1 :=
    (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal 1 from hx.1).le
  have hfa : |f i x - a i x| < ε / 2 := by
    rw [heq i ⟨x, hxc⟩]
    exact hi ⟨x, hxc⟩
  have hau := hj x hx
  have htri := abs_sub_le (f i x) (a i x) (u i x)
  linarith
end DifferentialGeometry
