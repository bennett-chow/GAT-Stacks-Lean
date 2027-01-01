/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTwoPointEquation
import RicciFlow.Geometry.Flow.SuperRicciFlow.DistanceComparison
import RicciFlow.Geometry.Metric.Variance
/-!
# KernelBound

Bamler Cor_HK_monotone_Hn for one supplied evolving heat kernel on a closed super-Ricci flow.
Equal-time measures are Dirac; existence remains separate. This is the pointed-kernel component
of ER-VAR-monotonicity; the general conjugate-probability statement is separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Conditional two-kernel squared-distance estimate, including the equal-time
Dirac case. Both factors are the same supplied evolving kernel. -/
theorem IsEvolvingHeatKernel.twoPoint_distance_sq_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x y : M) :
    twoPointKernelEvolution g K s (fun p => (riemannianEDistOf (g s) p.1 p.2).toReal ^ 2)
      t x y ≤ (riemannianEDistOf (g t) x y).toReal ^ 2 +
        (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (t-s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp only [twoPointKernelEvolution_self,sub_self,mul_zero,add_zero,le_refl]
  have hsb : s < b := hst.trans_le htb
  have hgs : MetricFamilyLocallySmoothOn g s b := by
    intro p hp
    obtain ⟨U,hU,l,hl,he⟩ := hg p ⟨⟨has.trans hp.1.1,hp.1.2⟩,hp.2⟩
    exact ⟨U,hU,l,hl,fun q hq hqs => he q hq ⟨⟨has.trans hqs.1.1,hqs.1.2⟩,hqs.2⟩⟩
  have hφ : Continuous (fun p : M × M => (riemannianEDistOf (g s) p.1 p.2).toReal ^ 2) := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    exact (continuous_fst.dist continuous_snd).pow 2
  exact twoPoint_heat_le_distance_sq_add hgs hsb.le
    (fun r hr => hSR r ⟨has.trans_lt hr.1,hr.2⟩)
    (hK.continuousOn_twoPointKernelEvolution has hsb _ hφ)
    ((hK.contMDiffOn_twoPointKernelEvolution has _ hφ).of_le (by simp))
    (fun r hr z w => hK.twoPointHeatOperator_twoPointKernelEvolution has hr _ hφ z w)
    (fun z w => by simp only [twoPointKernelEvolution_self,le_refl]) t ⟨hst.le,htb⟩ x y

theorem IsEvolvingHeatKernel.metricVariance_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x y : M) :
    (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
      (conjugateKernelMeasure g K t y s)).toReal ≤
      (riemannianEDistOf (g t) x y).toReal ^ 2 +
        (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (t-s) := by
  have he := riemannianMetricVariance_toReal_eq_integral_prod_sq (g s)
    (conjugateKernelProbability g K hK has hst htb x)
    (conjugateKernelProbability g K hK has hst htb y)
  simp only [coe_conjugateKernelProbability] at he
  rw [he]
  exact hK.twoPoint_distance_sq_bound hg hSR has hst htb x y
end RicciFlow.Analysis.Heat.Evolving
