/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure

/-!
# Wasserstein monotonicity on the original time interval

Actual conjugate heat probability families retain their original densities,
measures and adjoint equation on every smaller closed slab. Their metric
Wasserstein distance is monotone under the super-Ricci inequality. The pointed
kernel bound uses the same original kernel and includes the terminal Dirac face.

This is the connected-scope receiver for Bamler I, arXiv:2008.07093v3,
`Lem_monotonicity_W1`, lines403–411. The literal disconnected extended-distance
scope is a separate unresolved source obligation, not asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restrict an actual conjugate probability family without changing its
original density, moving volume, probability measure or adjoint equation. -/
theorem IsConjugateHeatProbability.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    {k : ℝ → M → ℝ} {ν : ℝ → ProbabilityMeasure M}
    (hν : IsConjugateHeatProbability g a b k ν) (has : a ≤ s) (htb : t ≤ b) :
    IsConjugateHeatProbability g s t k ν where
  continuous := hν.continuous.mono (Set.prod_mono_left (Icc_subset_Icc has htb))
  smooth := hν.smooth.mono (Set.prod_mono_left (Ioo_subset_Ioo has htb))
  nonnegative := fun r hr => hν.nonnegative r ⟨has.trans hr.1, hr.2.trans htb⟩
  measure_eq := fun r hr => hν.measure_eq r ⟨has.trans hr.1, hr.2.trans htb⟩
  equation := fun r hr => hν.equation r ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩

variable [I.Boundaryless] [PreconnectedSpace M]

/-- Arbitrary actual smooth conjugate probability solutions have monotone
Wasserstein distance on every admitted closed original time window. Their
kernel representation is derived from the adjoint PDE, never supplied. -/
theorem IsConjugateHeatProbability.wassersteinOne_monotoneOn
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    {a b : ℝ} {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂)
    (hK : IsEvolvingHeatKernelOn g J K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hwindow : Icc a b ⊆ J)
    (hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q) :
    MonotoneOn (fun r => riemannianWassersteinOne (g r) (ν₁ r) (ν₂ r)) (Icc a b) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he | hst
  · subst t
    exact le_rfl
  have hsub : Icc s t ⊆ J := (Icc_subset_Icc hs.1 ht.2).trans hwindow
  exact (hν₁.restrict hs.1 ht.2).wassersteinOne_mono (hν₂.restrict hs.1 ht.2)
    (hK s t hst hsub) (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub) hst.le
    (fun q hq => hSR q ⟨hs.1.trans_lt hq.1, hq.2.trans_le ht.2⟩)

/-- The same original interval kernel contracts the distance of terminal
Dirac probabilities. Equality time is the actual Dirac definition and does
not require any diagonal density or nondegenerate kernel restriction. -/
theorem IsEvolvingHeatKernelOn.wassersteinOne_conjugate_le
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x y : M) :
    riemannianWassersteinOne (g s)
      (conjugateKernelProbabilityOn g K hK hJ hs ht hst x)
      (conjugateKernelProbabilityOn g K hK hJ hs ht hst y) ≤
        riemannianEDistOf (g t) x y := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp only [conjugateKernelProbabilityOn_self, riemannianWassersteinOne_dirac_dirac,
      le_refl]
  have hsub := hJ.out hs ht
  have hKst := hK s t hst hsub
  rw [conjugateKernelProbabilityOn_eq_closed g K hK hJ hKst hs ht le_rfl hst.le le_rfl,
    conjugateKernelProbabilityOn_eq_closed g K hK hJ hKst hs ht le_rfl hst.le le_rfl]
  exact hKst.wassersteinOne_conjugate_le
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub) le_rfl hst.le le_rfl hSR x y

end RicciFlow.Analysis.Heat.Evolving
