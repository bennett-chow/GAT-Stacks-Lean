/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Analysis.Heat.Evolving.KernelMixtureComposition
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction

/-! # Transport comparison of actual Hn-centers

The two short-center estimate and the long/short comparison use canonical
Wasserstein distance, actual center second moments and the same supplied kernel.
The general time-interval theorem retains equal-time cases. Its normalized
corollary is exactly EntropyRevision iteration136, lem:center-transport.
Heat-kernel existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Every actual center gives its expected Dirac Wasserstein bound. -/
theorem IsHnCenter.wassersteinOne_dirac_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) :
    (riemannianWassersteinOne (g s) (Measure.dirac z).toProbabilityMeasure
      (conjugateKernelProbability g K hK has hz.1 htb x)).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) := by
  exact (riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment (g s)
    (conjugateKernelProbability g K hK has hz.1 htb x) z).trans (Real.sqrt_le_sqrt hz.2)

variable [I.Boundaryless]
/-- Centers of two terminal poles differ by at most terminal distance plus two root budgets. -/
theorem IsHnCenter.dist_le_center_transport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x y z w : M} (hz : IsHnCenter g K x t s z) (hw : IsHnCenter g K y t s w) :
    (riemannianEDistOf (g s) z w).toReal ≤ (riemannianEDistOf (g t) x y).toReal +
      2 * Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) := by
  let μ := conjugateKernelProbability g K hK has hz.1 htb x
  let ν := conjugateKernelProbability g K hK has hw.1 htb y
  have h1 := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z).toProbabilityMeasure μ (Measure.dirac w).toProbabilityMeasure
  have h2 := riemannianWassersteinOne_toReal_triangle (g s)
    μ ν (Measure.dirac w).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at h1
  rw [riemannianWassersteinOne_comm (g s) ν] at h2
  have h3 := hz.wassersteinOne_dirac_le hK has htb
  have h4 := hw.wassersteinOne_dirac_le hK has htb
  have h5 := ENNReal.toReal_mono (riemannianEDistOf_ne_top (g t) x y)
    (hK.wassersteinOne_conjugate_le hg has hz.1 htb hSR x y)
  change (riemannianWassersteinOne (g s) μ ν).toReal ≤ _ at h5
  linarith only [h1,h2,h3,h4,h5]
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Long and short centers compare using the actual intermediate metric and three root budgets. -/
theorem IsHnCenter.dist_le_long_short_transport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x v z z' w : M} (hz : IsHnCenter g K x t s z)
    (hz' : IsHnCenter g K x t r z') (hw : IsHnCenter g K v r s w) :
    (riemannianEDistOf (g s) z w).toReal ≤ (riemannianEDistOf (g r) z' v).toReal +
      Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) +
      Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) +
      Real.sqrt (Hn (Module.finrank ℝ E) * (r - s)) := by
  let μ := conjugateKernelProbability g K hK has (hsr.trans hrt) htb x
  let η := conjugateKernelProbability g K hK (has.trans hsr) hrt htb x
  let ν := conjugateKernelProbability g K hK has hsr (hrt.trans htb) v
  have h1 := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z).toProbabilityMeasure μ (Measure.dirac w).toProbabilityMeasure
  have h2 := riemannianWassersteinOne_toReal_triangle (g s)
    μ ν (Measure.dirac w).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at h1
  rw [riemannianWassersteinOne_comm (g s) ν] at h2
  have h3 := hz.wassersteinOne_dirac_le hK has htb
  have h4 := hw.wassersteinOne_dirac_le hK has (hrt.trans htb)
  have h5 := hK.wassersteinOne_mixture_le hg has hsr (hrt.trans htb) hSR η
    (Measure.dirac v).toProbabilityMeasure
  rw [show conjugateKernelMixture g K hK has hsr (hrt.trans htb) η = μ from
    hK.conjugateKernelMixture_conjugate has hsr hrt htb x,
    conjugateKernelMixture_dirac] at h5
  have h6 := ENNReal.toReal_mono (riemannianWassersteinOne_ne_top (g r) η
    (Measure.dirac v).toProbabilityMeasure) h5
  have h7 := riemannianWassersteinOne_toReal_triangle (g r) η
    (Measure.dirac z').toProbabilityMeasure (Measure.dirac v).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac,
    riemannianWassersteinOne_comm (g r) η (Measure.dirac z').toProbabilityMeasure] at h7
  have h8 := hz'.wassersteinOne_dirac_le hK (has.trans hsr) htb
  linarith only [h1,h2,h3,h4,h6,h7,h8]

/-- The exact normalized long/short-center constant from the blueprint. -/
theorem IsHnCenter.dist_le_long_short_transport_unit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {θ : ℝ}
    (hK : IsEvolvingHeatKernel g 0 1 K) (hg : MetricFamilyLocallySmoothOn g 0 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hSR : ∀ q ∈ Ioo 0 θ, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x v z z' w : M} (hz : IsHnCenter g K x 1 0 z)
    (hz' : IsHnCenter g K x 1 θ z') (hw : IsHnCenter g K v θ 0 w) :
    (riemannianEDistOf (g 0) z w).toReal ≤ (riemannianEDistOf (g θ) z' v).toReal +
      Real.sqrt (Hn (Module.finrank ℝ E)) * (1 + Real.sqrt (1 - θ) + Real.sqrt θ) := by
  have hb := hz.dist_le_long_short_transport hK hg le_rfl hθ.1.le hθ.2.le le_rfl hSR hz' hw
  rw [sub_zero, mul_one, sub_zero, Real.sqrt_mul (Hn_pos _).le,
    Real.sqrt_mul (Hn_pos _).le] at hb
  nlinarith only [hb]
end RicciFlow.Analysis.Heat.Evolving

