/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.ZeroDimension
import RicciFlow.Geometry.Metric.WassersteinOne

/-!
# Weighted conjugate measures and two poles in dimension zero

A full kernel on a nondegenerate slab forces a rank-zero manifold to be a
subsingleton. Its actual strict-pair weighted conjugate measures are Dirac
for every real exponent. Its original-metric Wasserstein distance vanishes
also when either or both comparison ages are zero.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every real exponential weight gives the original Dirac measure at a strict pair. -/
theorem weightedKernelMeasure_eq_dirac_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t α : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (p : M) :
    (conjugateKernelMeasure g K t p s).withDensity
      (fun y => ENNReal.ofReal (Real.exp (α * kernelPotential g K s t p y))) = Measure.dirac p := by
  simp only [kernelPotential_eq_zero_of_finrank_eq_zero hn hK has hst htb p,
    mul_zero, Real.exp_zero, ENNReal.ofReal_one, withDensity_const, one_smul]
  exact hK.conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero hn has hst.le htb p

/-- Two original poles give the same weighted measure, with arbitrary real exponents. -/
theorem weightedKernelMeasures_eq_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t₀ t₁ α₀ α₁ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst₀ : s < t₀) (ht₀b : t₀ ≤ b)
    (hst₁ : s < t₁) (ht₁b : t₁ ≤ b) (p q : M) :
    (conjugateKernelMeasure g K t₁ q s).withDensity
      (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential g K s t₁ q y))) =
    (conjugateKernelMeasure g K t₀ p s).withDensity
      (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential g K s t₀ p y))) := by
  let : PreconnectedSpace M := hK.preconnectedSpace (has.trans_lt (hst₀.trans_le ht₀b))
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  rw [weightedKernelMeasure_eq_dirac_of_finrank_eq_zero hn hK has hst₁ ht₁b q,
    weightedKernelMeasure_eq_dirac_of_finrank_eq_zero hn hK has hst₀ ht₀b p,
    Subsingleton.elim q p]

/-- The actual extended-real Wasserstein distance is zero, including both zero ages. -/
theorem kernelWasserstein_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (has : a ≤ s) (hst₀ : s ≤ t₀) (ht₀b : t₀ ≤ b)
    (hst₁ : s ≤ t₁) (ht₁b : t₁ ≤ b) (p q : M) :
    letI : PreconnectedSpace M := hK.preconnectedSpace hab
    riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has hst₀ ht₀b p)
      (conjugateKernelProbability g K hK has hst₁ ht₁b q) = 0 := by
  let : PreconnectedSpace M := hK.preconnectedSpace hab
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  have hp : conjugateKernelProbability g K hK has hst₀ ht₀b p =
      conjugateKernelProbability g K hK has hst₁ ht₁b q := by
    apply ProbabilityMeasure.toMeasure_injective
    change conjugateKernelMeasure g K t₀ p s = conjugateKernelMeasure g K t₁ q s
    rw [hK.conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero hn has hst₀ ht₀b p,
      hK.conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero hn has hst₁ ht₁b q,
      Subsingleton.elim p q]
  rw [hp]
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  unfold riemannianWassersteinOne
  exact ProbabilityMeasure.wassersteinOne_self _

end RicciFlow.Bamler.Structure
