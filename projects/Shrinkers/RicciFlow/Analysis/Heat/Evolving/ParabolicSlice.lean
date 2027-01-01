/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # The zero-time P-star neighborhood is the actual Riemannian ball -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III, Prop_basic_parab_nbhd(a), with the actual same-time
Dirac kernel and actual Riemannian ball. Zero spatial radius is included;
no super-Ricci inequality or metric-family smoothness is needed. -/
theorem kernelParabolicNeighborhood_zero_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p : M) (A : ℝ≥0) (ha : a ≤ T) (hTb : T ≤ b) :
    kernelParabolicNeighborhood hK (p, T) A 0 0 =
      riemannianBallOf (g T) p A ×ˢ {T} := by
  have hν (q : M) : conjugateKernelProbability g K hK ha le_rfl hTb q =
      (Measure.dirac q).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self g K T q
  have hdist (q : M) :
      riemannianWassersteinOne (g T)
        (conjugateKernelProbability g K hK ha le_rfl hTb p)
        (conjugateKernelProbability g K hK ha le_rfl hTb q) =
          riemannianEDistOf (g T) p q := by
    rw [hν, hν, riemannianWassersteinOne_dirac_dirac]
  have hfinite (q : M) : riemannianEDistOf (g T) p q ≠ ⊤ := by
    rw [← hdist q]
    exact riemannianWassersteinOne_ne_top _ _ _
  have hball (q : M) : (riemannianEDistOf (g T) p q).toReal < A ↔
      q ∈ riemannianBallOf (g T) p A := by
    simpa only [riemannianBallOf, mem_ofPred_eq, ENNReal.toReal_ofReal A.coe_nonneg] using
      (ENNReal.toReal_lt_toReal (hfinite q) (ENNReal.ofReal_ne_top (r := (A : ℝ))))
  ext ⟨q, t⟩
  simp only [kernelParabolicNeighborhood, mem_ofPred_eq,
    NNReal.coe_zero, sub_zero, add_zero, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hTt, _, htT, hc⟩
    have ht : t = T := le_antisymm htT hTt
    subst t
    refine ⟨(hball q).mp ?_, rfl⟩
    rwa [hdist q] at hc
  · rintro ⟨hq, rfl⟩
    refine ⟨ha, hTb, le_rfl, hTb, le_rfl, ?_⟩
    rw [hdist q]
    exact (hball q).mpr hq

end RicciFlow.Analysis.Heat.Evolving
