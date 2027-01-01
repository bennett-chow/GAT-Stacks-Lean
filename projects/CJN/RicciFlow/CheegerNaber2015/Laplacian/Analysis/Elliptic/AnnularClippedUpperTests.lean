/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.AnnularClippedExponential
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LipschitzUpperTestH1Energy
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Compact Lipschitz exponential barriers with their actual inner and outer values. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The clipped exponential retains the true strictly positive viscosity
Laplacian inequality on the open annulus, including cut-locus points. -/
theorem annular_clipped_exponential_upper_tests
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
    let δ := A * Real.exp (-A * 2) / (Real.exp (-A) - Real.exp (-A * 2))
    ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → ∀ ψ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) ∞ ψ x →
      IsLocalMax (fun y => annularClippedExponential g o y - ψ y) x →
      δ ≤ laplacian (LeviCivita g) g ψ x := by
  let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
  let Φ := annularExponentialProfile A 2
  let f := annularClippedExponential g o
  have heq := (annular_clipped_exponential_properties g hg o).2.2.2.2.2
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  dsimp only
  intro x hx ψ hψ hmax
  obtain ⟨b, hb, hbx, hble, hlap⟩ :=
    exists_lower_annular_exponential_support g hg o (by norm_num : (1 : ℝ) < 2)
      hRic hx.1.le hx.2
  have hfx : f x = Φ (riemannianEDistOf g o x).toReal := heq x ⟨hx.1.le, hx.2.le⟩
  have hnear : ∀ᶠ y in 𝓝 x, f y = Φ (riemannianEDistOf g o y).toReal := by
    filter_upwards [(isOpen_Ioo.preimage hd).mem_nhds hx] with y hy
    exact heq y ⟨hy.1.le, hy.2.le⟩
  let b' := fun y => b y - (f x - ψ x)
  have hb' : ContMDiffAt I 𝓘(ℝ) ∞ b' x := hb.sub contMDiffAt_const
  have he : b' x = ψ x := by
    change b x - (f x - ψ x) = ψ x
    rw [hfx]
    change b x = Φ (riemannianEDistOf g o x).toReal at hbx
    rw [hbx]
    ring
  have hle : ∀ᶠ y in 𝓝 x, b' y ≤ ψ y := by
    filter_upwards [hble, hnear, hmax] with y hy he hm
    change b y ≤ Φ (riemannianEDistOf g o y).toReal at hy
    change f y - ψ y ≤ f x - ψ x at hm
    rw [← he] at hy
    dsimp only [b']
    linarith
  have hcomp := laplacian_le_of_smooth_touching g hb' hψ he hle
  have hsub := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hb
    (contMDiffAt_const (c := f x - ψ x))
  change laplacian (LeviCivita g) g b' x = _ at hsub
  rw [hsub, laplacian_const, sub_zero] at hcomp
  exact hlap.trans hcomp
end DifferentialGeometry
