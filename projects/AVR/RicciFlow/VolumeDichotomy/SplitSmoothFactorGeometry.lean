/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SplitRegularChartProduct

/-! # Realized factor geometry over the same Gaussian metric-flow split -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- Both genuine outputs over the same split: complete smooth specified factor
slices with exact zero sections, and actual local factor Ricci flows whose line
coordinates agree with the original Gaussian coordinate as germs. -/
def InteriorGaussianSplit.SmoothFactorGeometry
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : ∀ t : Iio h, F.IsIntrinsicAt t) : Prop :=
  L.SpecificSmoothThreeFactorSlices hreg hint ∧
  ∀ (φ : F.RegularChart), φ.dim = 4 → ∀ (l u : ℝ),
    Icc l u ⊆ φ.times → Ioo l u ⊆ φ.openTimes →
    ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo l u) (x : φ.Carrier),
      let S := nativeWorldlineClosedSolution φ.metric l u (le_of_lt (lt_trans ht₀.1 ht₀.2))
      CoordinateLocalRicciFactorAt S l u t₀ ht₀ x (L.chartLineCoordinate φ)

/-- Actual all-slice regularity and intrinsicness, together with the cached
ambient curvature cone, imply the realized factor geometry. No smooth factor,
common normal, or local product is a premise. -/
theorem InteriorGaussianSplit.smoothFactorGeometry_of_ambient_cone
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : ∀ t : Iio h, F.IsIntrinsicAt t) (hcone : AmbientRegularCurvatureCone F) :
    L.SmoothFactorGeometry hreg hint := by
  refine ⟨L.specificSmoothThreeFactorSlices_of_ambient_cone hreg hint hcone, ?_⟩
  intro φ hd l u hclosed hwindow t₀ ht₀ x
  exact L.coordinateLocalRicciFactorAt_on_regular_chart hreg hint hcone φ hd
    hclosed hwindow t₀ ht₀ x
end RicciFlow.VolumeDichotomy
