/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashNear
import RicciFlow.Bamler.Entropy.NashFar

/-!
# The actual kernel bound from its near and far integrals

Composition expresses the same original kernel through an intermediate
conjugate probability. Splitting that integral at one actual center ball
combines the near and far bounds, with their separate earlier coefficients.

This is the assembly at `eq_ux1_int_int` in Bamler I, arXiv:2008.07093v3,
proof of `Thm_HK_Linfty_bound`. Both earlier bootstrap coefficients remain
inputs here; normalization and universal affine absorption are separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual terminal kernel is bounded by the mass/volume term, local
oscillation from the earlier slice `m`, and entropy tail from the slice `r`.
One center and one original entropy reference are used in both integrals. -/
theorem kernel_le_center_split_of_entropy_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s m r t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsm : s < m) (hmr : m < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {Bm Br : ℝ} (hBm : 0 ≤ Bm) (hBr : 0 ≤ Br)
    (hboundm : ∀ y, |K y m w s| ≤ Bm *
      Real.exp (-pointedNashEntropy S.family.metric K s m y))
    (hboundr : ∀ y, |K y r w s| ≤ Br *
      Real.exp (-pointedNashEntropy S.family.metric K s r y))
    {x z : M} (hz : IsHnCenter S.family.metric K x t r z) (hA : 1 < A) :
    let ρ := Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))
    let V := (1 - A⁻¹) *
      (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x -
        Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - r) * Rmin) / (A - 1)))
    let C := Bm / Real.sqrt (2 * (r - m)) *
      Real.exp (2 * (r - m) *
        ((Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin) +
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
          (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ) -
        pointedNashEntropy S.family.metric K s t x)
    K x t w s ≤ Real.exp (-Rmin * (r - s)) / V + 2 * C * ρ +
      Br * Real.sqrt (A⁻¹) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x +
          2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let ρ := Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))
  let V := (1 - A⁻¹) *
    (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (pointedNashEntropy S.family.metric K s t x -
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - r) * Rmin) / (A - 1)))
  let C := Bm / Real.sqrt (2 * (r - m)) *
    Real.exp (2 * (r - m) *
      ((Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin) +
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ) -
      pointedNashEntropy S.family.metric K s t x)
  let Ω := riemannianBallOf (S.family.metric r) z ρ
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let f := fun y => K y r w s
  let : IsProbabilityMeasure ν :=
    hK.isProbabilityMeasure_conjugate (has.trans (hsm.trans hmr).le) hrt.le htb x
  have hsmooth := hK.classicalCore.spatialSmooth s r has (hsm.trans hmr)
    (hrt.le.trans htb) w
  have hi : Integrable f ν :=
    hsmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hball : Ω = Metric.ball z ρ := by
    ext y
    change edist z y < ENNReal.ofReal ρ ↔ dist y z < ρ
    rw [edist_lt_ofReal, dist_comm]
  have hΩ : MeasurableSet Ω := by
    rw [hball]
    exact measurableSet_ball
  have hcomposition : K x t w s = ∫ y, f y ∂ν :=
    (hK.classicalCore.evolution_fixed_pole has (hsm.trans hmr) hrt.le htb w x).symm.trans
      (hK.kernelEvolution_eq_integral (has.trans (hsm.trans hmr).le) hrt.le htb x f)
  have hnear := setIntegral_kernel_center_ball_le_of_entropy_bound S hS hK hg hflow hcarrier
    has hsm hmr hrt htb hn Rmin hR w hBm hboundm hz hA
  have hfar := setIntegral_compl_kernel_le_of_entropy_bound S hS hK hg hflow hcarrier
    has (hsm.trans hmr) hrt htb hn Rmin hR w hBr hboundr hz (zero_lt_one.trans hA)
  calc
    K x t w s = (∫ y in Ω, f y ∂ν) + ∫ y in Ωᶜ, f y ∂ν :=
      hcomposition.trans (integral_add_compl hΩ hi).symm
    _ ≤ Real.exp (-Rmin * (r - s)) / V + 2 * C * ρ +
        Br * Real.sqrt (A⁻¹) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x +
            2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) :=
      add_le_add hnear hfar

end RicciFlow.Bamler.Entropy
