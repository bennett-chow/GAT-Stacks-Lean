/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SplitRegularChartNormal
import RicciFlow.VolumeDichotomy.DenseFourierLocalFactor
import RicciFlow.VolumeDichotomy.GoodSliceLineCoordinate
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution

/-! # Same-split local Ricci-flow factor charts at arbitrary interior times -/
noncomputable section
open Bundle Filter Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- On actual fully regular intrinsic slices, the original Gaussian split
produces actual local Ricci-flow-times-line charts, respecting its canonical
line coordinate as a germ. The reference time is arbitrary and interior. -/
theorem InteriorGaussianSplit.coordinateLocalRicciFactorAt_on_regular_chart
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : ∀ t : Iio h, F.IsIntrinsicAt t) (hcone : AmbientRegularCurvatureCone F)
    (φ : F.RegularChart) (hdim : φ.dim = 4) {l u : ℝ}
    (hclosed : Icc l u ⊆ φ.times) (hwindow : Ioo l u ⊆ φ.openTimes)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo l u) (x : φ.Carrier) :
    let S := nativeWorldlineClosedSolution φ.metric l u (le_of_lt (lt_trans ht₀.1 ht₀.2))
    CoordinateLocalRicciFactorAt S l u t₀ ht₀ x (L.chartLineCoordinate φ) := by
  intro S
  have hlu : l < u := lt_trans ht₀.1 ht₀.2
  have htimes : Ioo l u ⊆ φ.times := fun r hr => (hwindow hr).1
  have hRic (r : ℝ) (hr : r ∈ Ioo l u) (y : φ.Carrier)
      (v : TangentSpace (𝓡 φ.dim) y) : 0 ≤ ricciTensor (φ.metric r) y v v :=
    ricciTensor_nonnegative_of_curvatureOperator_nonnegative
      (φ.metric r) y (hcone φ r (hwindow hr) y) v
  have hgeom (r : ℝ) (hr : r ∈ Ioo l u) :
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (L.chartLineCoordinate φ r) ∧
      (∀ y, laplacian (LeviCivita (φ.metric r)) (φ.metric r)
        (L.chartLineCoordinate φ r) y = 0) ∧
      (∀ y, normGradSqFun (φ.metric r) (L.chartLineCoordinate φ r) y = 1) := by
    let t : Iio h := ⟨r, φ.times_subset (htimes hr)⟩
    have hg := L.chart_lineCoordinate_smooth_harmonic_unit t (hreg t) (hint t)
      (fun ψ hs y v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative
        (ψ.metric r) y (hcone ψ r hs y) v) φ (hwindow hr) hdim
    have heq : L.chartLineCoordinate φ r =
        (fun a => L.lineCoordinate t (φ.slice ⟨r, htimes hr⟩ a)) := by
      funext a
      simp only [InteriorGaussianSplit.chartLineCoordinate, dite_eq_left (htimes hr)]
      rfl
    rw [heq]
    exact hg
  apply coordinateLocalRicciFactorAt_of_dense_fourier_heat S
    (nativeWorldlineClosedSolution_isSolutionOn φ.isRicciFlowOn hlu hclosed)
    (by simpa only [finrank_euclideanSpace_fin] using hdim)
    (φ.isRicciFlowOn.mono htimes) t₀ ht₀ (fun _ hr => hr) hRic
    (L.chartLineCoordinate φ) (G := Ioo l u) (Subset.rfl) subset_closure t₀ ht₀
    (fun r hr => (hgeom r hr).1) (fun r hr => (hgeom r hr).2.1)
    (fun r hr y => by
      change normGradSqFun (φ.metric r) (L.chartLineCoordinate φ r) y = 1
      exact (hgeom r hr).2.2 y)
  · intro k a
    apply L.cosHeatOnRegularChart φ htimes ordConnected_Ioo
      (fun r hr => ⟨(l+r)/2, by constructor <;> linarith [hr.1, hr.2], by linarith [hr.1]⟩)
      l (fun r hr => le_of_lt hr.1) k a _
    intro r hr y
    simp only [InteriorGaussianSplit.chartLineCoordinate, dite_eq_left (htimes hr)]
end RicciFlow.VolumeDichotomy
