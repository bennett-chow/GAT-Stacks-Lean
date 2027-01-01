/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashOscillation
import RicciFlow.Bamler.Kernel.ForwardMass
import RicciFlow.Bamler.Volume.CenterReference
import RicciFlow.MeasureTheory.Integral.LocalOscillation

/-!
# The near-ball part of the actual kernel integral

The earlier entropy-weighted kernel bound gives local oscillation on an
intermediate center ball. The actual forward mass and original-reference
center volume then control its integral against the conjugate probability.
The averaging volume and conjugate probability are distinct measures.

This is the near-ball ingredient in the proof of `Thm_HK_Linfty_bound`,
Bamler I, arXiv:2008.07093v3. It retains the earlier bootstrap coefficient;
universal elimination of that coefficient is a separate argument.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual near-ball kernel integral is bounded by forward mass divided
by the explicit original-reference volume lower bound, plus local oscillation.
Mass, volume, regularity, and gradient estimates are produced from the flow. -/
theorem setIntegral_kernel_center_ball_le_of_entropy_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s m r t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsm : s < m) (hmr : m < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |K y m w s| ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s m y))
    {x z : M} (hz : IsHnCenter S.family.metric K x t r z) (hA : 1 < A) :
    let ρ := Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))
    let V := (1 - A⁻¹) *
      (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x -
        Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - r) * Rmin) / (A - 1)))
    let C := B / Real.sqrt (2 * (r - m)) *
      Real.exp (2 * (r - m) *
        ((Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin) +
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
          (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ) -
        pointedNashEntropy S.family.metric K s t x)
    (∫ y in riemannianBallOf (S.family.metric r) z ρ, K y r w s
      ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      Real.exp (-Rmin * (r - s)) / V + 2 * C * ρ := by
  let ρ := Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))
  let V := (1 - A⁻¹) *
    (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (pointedNashEntropy S.family.metric K s t x -
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - r) * Rmin) / (A - 1)))
  let C := B / Real.sqrt (2 * (r - m)) *
    Real.exp (2 * (r - m) *
      ((Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin) +
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ) -
      pointedNashEntropy S.family.metric K s t x)
  let Ω := riemannianBallOf (S.family.metric r) z ρ
  let μ := sliceVolume S.family.metric r
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let f := fun y => K y r w s
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.family.metric r)
  let : IsProbabilityMeasure ν :=
    hK.isProbabilityMeasure_conjugate (has.trans (hsm.trans hmr).le) hrt.le htb x
  have hsmooth := hK.classicalCore.spatialSmooth s r has (hsm.trans hmr)
    (hrt.le.trans htb) w
  have hiμ : Integrable f μ :=
    hsmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiν : Integrable f ν :=
    hsmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᵐ[μ] f := ae_of_all _ (fun y =>
    (hK.positive s r has (hsm.trans hmr) (hrt.le.trans htb) y w).le)
  have hmass : (∫ y, f y ∂μ) ≤ Real.exp (-Rmin * (r - s)) :=
    kernel_later_mass_le_exp_of_initial_scalar_lower S hS hK hg hflow hcarrier
      has (hsm.trans hmr) (hrt.le.trans htb) hR w
  have hV : 0 < V := by
    dsimp only [V]
    exact mul_pos (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hA))
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)
  have hvolume : V ≤ μ.real Ω :=
    IsHnCenter.volume_lower_bound_original_reference S hS hK hg hflow hcarrier
      has (hsm.trans hmr) hrt htb hn hz hA Rmin hR
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hball : Ω = Metric.ball z ρ := by
    ext y
    change edist z y < ENNReal.ofReal ρ ↔ dist y z < ρ
    rw [edist_lt_ofReal, dist_comm]
  have hΩ : MeasurableSet Ω := by
    rw [hball]
    exact measurableSet_ball
  have hosc : ∀ p ∈ Ω, ∀ q ∈ Ω, f p ≤ f q + 2 * C * ρ := by
    intro p hp q hq
    have h := kernel_oscillation_on_center_ball_of_entropy_bound S hS hK hg
      hflow hcarrier has hsm hmr hrt.le htb hn Rmin hR w hB hbound hz hp hq
    have h' : f p - f q ≤ 2 * C * ρ := (le_abs_self _).trans h
    linarith only [h']
  exact setIntegral_le_div_add_of_oscillation hΩ hiμ hnonneg hmass hV hvolume
    hiν.integrableOn hosc

end RicciFlow.Bamler.Entropy
