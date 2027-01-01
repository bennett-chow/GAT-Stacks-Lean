/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalChartViscosity
import CheegerColdingNaber.Geometry.Comparison.AnnularExponentialBarrier
import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
import DifferentialGeometry.Topology.LocallyLipschitzOperations

/-! Actual weak exponential barriers on annular chart subdomains. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Integral.Measure
  Integral.DivergenceTheorem Tensor.Coordinates Analysis Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The actual exponential distance barrier satisfies its strictly positive
weak Laplacian inequality on every annular chart subdomain, through the cut locus. -/
theorem annular_exponential_weak_barrier
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o a : M)
    {R : ℝ} (hR : 1 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩT : Ω ⊆ (extChartAt I a).target)
    (hΩr : ∀ y ∈ Ω, (riemannianEDistOf g o ((extChartAt I a).symm y)).toReal ∈ Ioo 1 R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
    let δ := A * Real.exp (-A * R) / (Real.exp (-A) - Real.exp (-A * R))
    let u := fun x => annularExponentialProfile A R (riemannianEDistOf g o x).toReal
    (∑ i, ∑ j, ∫ y, (chartInvGramOnE g a i j y * chartDensityOnE g a y) *
      lineDeriv ℝ (scalarOnE (I := I) a u) y (chartModelBasis E j) *
        fderiv ℝ φ y (chartModelBasis E i) ∂modelHaar) ≤
      ∫ y, -δ * (chartDensityOnE g a y * φ y) ∂modelHaar := by
  let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
  let δ := A * Real.exp (-A * R) / (Real.exp (-A) - Real.exp (-A * R))
  let Φ := annularExponentialProfile A R
  let r := fun x => (riemannianEDistOf g o x).toReal
  let u := fun x => Φ (r x)
  have hr : ∀ x y, edist (r x) (r y) ≤ ((1 : ℝ≥0) : ENNReal) *
      riemannianEDistOf g x y := by
    intro x y
    have ht₁ := riemannianEDistOf_toReal_triangle g o x y
      (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
    have ht₂ := riemannianEDistOf_toReal_triangle g o y x
      (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
    rw [riemannianEDistOf_comm g y x] at ht₂
    have hd : |r x - r y| ≤ (riemannianEDistOf g x y).toReal :=
      abs_le.mpr ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    simpa only [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)] using
      ENNReal.ofReal_le_ofReal hd
  have hrL := locallyLipschitzOn_scalarOnE_of_intrinsic_lipschitz g a hr
  have hΦ := (annular_exponential_profile_properties
    (m := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hR).2.1
  have hΦL : LocallyLipschitzOn univ Φ :=
    (hΦ.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn.locallyLipschitzOn_of_isOpen
      isOpen_univ
  have hu : LocallyLipschitzOn Ω (scalarOnE (I := I) a u) :=
    (hΦL.comp hrL (mapsTo_univ _ _)).mono hΩT
  apply weak_laplacian_ge_in_local_chart_of_upper_tests g a hΩ hΩT hu ?_
    hφ hφc hφs hφ0
  intro y hy x ψ hψ hmax
  obtain ⟨b, hb, hbx, hble, hlap⟩ :=
    exists_lower_annular_exponential_support g hg o hR hRic (hΩr y hy).1.le (hΩr y hy).2
  let b' := fun z => b z - (u x - ψ x)
  have hb' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ b' x := hb.sub contMDiffAt_const
  have heq : b' x = ψ x := by dsimp only [b']; change b x = u x at hbx; rw [hbx]; ring
  have hle : ∀ᶠ z in 𝓝 x, b' z ≤ ψ z := by
    filter_upwards [hble, hmax] with z hz hm
    change u z - ψ z ≤ u x - ψ x at hm
    change b z ≤ u z at hz
    dsimp only [b']
    linarith
  have hcomp := laplacian_le_of_smooth_touching g hb' hψ heq hle
  have hadd := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hb
    (contMDiffAt_const (c := u x - ψ x))
  change laplacian (LeviCivita g) g b' x = _ at hadd
  rw [hadd, laplacian_const, sub_zero] at hcomp
  change - -δ ≤ _
  simpa only [neg_neg] using hlap.trans hcomp
end DifferentialGeometry
