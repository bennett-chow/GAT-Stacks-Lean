/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothDatum
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Constructed annular Poisson data with actual inner and outer values. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual datum constant near the inner closed ball and supported inside
the outer ball has Laplacian zero at every point outside the open annulus. -/
theorem annular_datum_laplacian_eq_zero_outside
    (g : SmoothRiemannianMetric I M) (o : M) {d : M → ℝ}
    (hd : ContMDiff I 𝓘(ℝ) ∞ d)
    (hi : d =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1)
    (ho : tsupport d ⊆ riemannianBallOf g o 2) {x : M}
    (hx : (riemannianEDistOf g o x).toReal ∉ Ioo 1 2) :
    laplacian (Geometry.Connection.LeviCivita g) g d x = 0 := by
  by_cases hx1 : (riemannianEDistOf g o x).toReal ≤ 1
  · have hxK : x ∈ riemannianClosedBallOf g o 1 :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x)
        (by norm_num)).mpr hx1
    have heq : d =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      hi.filter_mono (nhds_le_nhdsSet hxK)
    rw [laplacian_congr_of_eventuallyEq (Geometry.Connection.LeviCivita g) g
      hd.contMDiffAt contMDiffAt_const heq, laplacian_const]
  · have hx2 : x ∉ riemannianBallOf g o 2 := by
      intro hxB
      apply hx
      exact ⟨lt_of_not_ge hx1, ENNReal.toReal_lt_of_lt_ofReal hxB⟩
    have hxs : x ∉ tsupport d := fun hs => hx2 (ho hs)
    have heq : d =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hxs
    rw [laplacian_congr_of_eventuallyEq (Geometry.Connection.LeviCivita g) g
      hd.contMDiffAt contMDiffAt_const heq, laplacian_const]
end DifferentialGeometry
