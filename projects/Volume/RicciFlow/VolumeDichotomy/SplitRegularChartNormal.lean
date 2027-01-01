/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SplitLineCosHeat
import RicciFlow.VolumeDichotomy.DenseFourierHeatNormal
import RicciFlow.VolumeDichotomy.SplitRegularSliceFactors

/-! # The actual Gaussian line coordinate has one common normal in regular charts -/
noncomputable section
open Bundle Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- An arbitrary extension off the native chart times; all conclusions below
are on genuine interior chart times. -/
def InteriorGaussianSplit.chartLineCoordinate
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (φ : F.RegularChart) (t : ℝ) (x : φ.Carrier) : ℝ := by
  classical
  exact if ht : t ∈ φ.times then
    L.lineCoordinate ⟨t,φ.times_subset ht⟩ (φ.slice ⟨t,ht⟩ x) else 0

/-- Bounded actual Fourier modes and spatial geometry on dense good times
produce a common smooth canonical coordinate and common parallel unit normal
through every reference time of an arbitrary bounded regular-chart window. -/
theorem InteriorGaussianSplit.chart_common_parallel_normal_of_dense_good_times
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (φ : F.RegularChart) {l u : ℝ} (hwindow : Ioo l u ⊆ φ.openTimes)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo l u) (hcone : AmbientRegularCurvatureCone F)
    {G : Set ℝ} (hG : G ⊆ Ioo l u) (hdense : Ioo l u ⊆ closure G)
    (s₀ : ℝ) (hs₀ : s₀ ∈ G)
    (hsmooth : ∀ r ∈ G, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (L.chartLineCoordinate φ r))
    (hlap : ∀ r ∈ G, ∀ x,
      laplacian (LeviCivita (φ.metric r)) (φ.metric r) (L.chartLineCoordinate φ r) x = 0)
    (hunit : ∀ r ∈ G, ∀ x,
      (φ.metric r).inner x (gradientFun (φ.metric r) (L.chartLineCoordinate φ r) x)
        (gradientFun (φ.metric r) (L.chartLineCoordinate φ r) x) = 1) :
    ∃ (B : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯)
      (V : Cₛ^∞⟮𝓡 φ.dim; EuclideanSpace ℝ (Fin φ.dim), TangentSpace (𝓡 φ.dim)⟯),
      (∀ r ∈ Ioo l u, ∀ x, L.chartLineCoordinate φ r x = B x) ∧
      (∀ x, (φ.metric t₀).inner x (V x) (V x) = 1) ∧
      (∀ r ∈ Ioo l u, ∀ x, (LeviCivita (φ.metric r)).toFun V x = 0) ∧
      (∀ r ∈ Ioo l u, ∀ x v,
        (φ.metric r).inner x (V x) v = (φ.metric t₀).inner x (V x) v) ∧
      ∀ r ∈ Ioo l u, ∀ x, V x = gradientFun (φ.metric r) B x := by
  have htimes : Ioo l u ⊆ φ.times := fun r hr => (hwindow hr).1
  apply exists_common_parallel_normal_of_dense_fourier_heat
    (φ.isRicciFlowOn.mono htimes) t₀ ht₀
    (fun r hr x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative
      (φ.metric r) x (hcone φ r (hwindow hr) x) v)
    (L.chartLineCoordinate φ) hG hdense s₀ hs₀ hsmooth hlap hunit
  intro k a
  apply L.cosHeatOnRegularChart φ htimes ordConnected_Ioo
    (fun r hr => ⟨(l+r)/2,by constructor <;> linarith [hr.1,hr.2],by linarith [hr.1]⟩)
    l (fun r hr => le_of_lt hr.1) k a
  intro r hr x
  simp only [chartLineCoordinate,dite_eq_left (htimes hr)]
end RicciFlow.VolumeDichotomy
