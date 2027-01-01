/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Variance.CenterTransport

/-!
# Original-reference entropy near an actual center

The common-slice Nash comparison and the center's actual second moment
control the original-reference entropy on an intermediate ball. This is the
local entropy step in Bamler I, arXiv:2008.07093v3, `Thm_HK_Linfty_bound`.
The scalar lower bound is at the original reference `s`, in accordance with
the documented, approved correction of `Cor_NN_variation`.

The kernel, metric, center probability and entropy reference are unchanged.
The common slice can equal the terminal slice: then the center is the pole
and the estimate reduces to the spatial Lipschitz bound.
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

/-- Original-reference entropy comparison with an intermediate center and
an arbitrary point on that same intermediate metric. The center's root
second moment supplies the time error, including zero at `r = t`. -/
theorem pointedNashEntropy_sub_le_of_isHnCenter
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    {x z : M} (hz : IsHnCenter S.family.metric K x t r z) (y : M) :
    pointedNashEntropy S.family.metric K s t x -
      pointedNashEntropy S.family.metric K s r y ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) +
          (riemannianEDistOf (S.family.metric r) z y).toReal) := by
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  have hc := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    has hsr hrt le_rfl htb (hrt.trans htb) hn Rmin hR x z
  rw [div_self (sub_pos.mpr hsr).ne', Real.log_one, mul_zero, add_zero] at hc
  have hd : conjugateKernelProbability S.family.metric K hK
      (has.trans hsr.le) le_rfl (hrt.trans htb) z =
      (Measure.dirac z).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self S.family.metric K r z
  rw [hd, ProbabilityMeasure.wassersteinOne_comm] at hc
  have hw := hz.wassersteinOne_dirac_le hK (has.trans hsr.le) htb
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))
  have hl := pointedNashEntropy_lipschitz S hS hK hg hflow hcarrier
    has hsr (hrt.trans htb) hn Rmin hR
  have hl' := hl.dist_le_mul z y
  change |pointedNashEntropy S.family.metric K s r z -
      pointedNashEntropy S.family.metric K s r y| ≤
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
      (riemannianEDistOf (S.family.metric r) z y).toReal at hl'
  have hdiff := (le_abs_self _).trans hl'
  nlinarith only [hc', hdiff]

/-- On an actual intermediate center ball, the negative Nash weight is
bounded by the terminal weight times an explicit entropy oscillation factor.
The radius is arbitrary; it need not be tied to the center's time gap. -/
theorem exp_neg_pointedNashEntropy_le_on_center_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    {x z y : M} (hz : IsHnCenter S.family.metric K x t r z)
    (hy : y ∈ riemannianBallOf (S.family.metric r) z ρ) :
    Real.exp (-pointedNashEntropy S.family.metric K s r y) ≤
      Real.exp (Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ)) *
      Real.exp (-pointedNashEntropy S.family.metric K s t x) := by
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  have hd : (riemannianEDistOf (S.family.metric r) z y).toReal < ρ := by
    change edist z y < ENNReal.ofReal ρ at hy
    exact edist_lt_ofReal.mp hy
  have h := pointedNashEntropy_sub_le_of_isHnCenter S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR hz y
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hd.le) (Real.sqrt_nonneg _))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hh]

end RicciFlow.Bamler.Entropy
