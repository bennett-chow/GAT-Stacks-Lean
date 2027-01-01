/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.SobolevLimit
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.L2Algebra
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.CoordinateRicci

/-! # Strong convergence of harmonic-coordinate Levi-Civita symbols -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Curvature Tensor0SBundle
  Tensor.Coordinates

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

def limitConnection (G : C(coordinateBall n r, MetricCoefficients n)) : ConnectionField n :=
  parameterChristoffel (limitEntry G) (limitInverseEntry G)

theorem IsSobolevChartLimit.connection (H : IsSobolevChartLimit h σ G)
    {V K : Set (Coordinates n)} (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K)
    (hKU : K ⊆ ball 0 r) (i j k : ModelIndex n) :
    StrongL2 (volume.restrict V) (fun s => (h (σ s)).chart.parameterConnection i j k)
      (limitConnection G i j k) := by
  have HH := H.strong V K hV hK hVK hKU
  have hD (a b c) := (HH b c).2.2 a
  have hA (a b) := (HH a b).2.1
  have hB (a b s) : ∀ᵐ x ∂volume.restrict V,
      |parameterScalar ((h (σ s)).chart.inverseEntry a b) x| ≤ coordinateInverseBound n m := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    let z : coordinateBall n r := ⟨x, hKU (hVK hx)⟩
    change |parameterScalar _ (z : Coordinates n)| ≤ _
    rw [parameterScalar_apply, IsChart.inverseEntry, (h (σ s)).chart.inner_grad_linearCoordinate]
    exact (h (σ s)).chart.chartInvGram_bound (h (σ s)).ellipticity z a b
  have hJ (a b c) : ∀ᵐ x ∂volume.restrict V,
      |partialDeriv a (limitEntry G b c) x| ≤ coordinateJetBound n / r := by
    apply (hD a b c).bound_limit
    intro s
    exact (ae_restrict_mem hV.measurableSet).mono fun x hx =>
      (h (σ s)).chart.partial_metricEntry_bound ⟨x, hKU (hVK hx)⟩ b c a
  apply StrongL2.const_mul
  apply StrongL2.finsetSum
  intro l _
  apply (hA k l).mul_bounded (D := 3 * (coordinateJetBound n / r))
    (((hD i l j).add (hD j l i)).sub (hD l i j))
    (hB k l)
  filter_upwards [hJ i l j, hJ j l i, hJ l i j] with x hx hy hz
  change |partialDeriv i (limitEntry G l j) x + partialDeriv j (limitEntry G l i) x -
    partialDeriv l (limitEntry G i j) x| ≤ 3 * (coordinateJetBound n / r)
  let a := partialDeriv i (limitEntry G l j) x
  let b := partialDeriv j (limitEntry G l i) x
  let c := partialDeriv l (limitEntry G i j) x
  calc
    |a + b - c| ≤ |a + b| + |c| := abs_sub _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le a b) le_rfl
    _ ≤ _ := by dsimp [a, b, c]; linarith

end DifferentialGeometry.HarmonicRadius
