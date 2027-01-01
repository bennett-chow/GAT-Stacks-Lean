/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Production
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Quantitative recent entropy production

For an actual Ricci flow the canonical entropy sign supplies the basepoint
budget. The more general super Ricci estimate explicitly takes the sign at the
cut as an input. No assertion about the early homogeneous term follows here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Quantitative production for a super Ricci flow, once the canonical entropy
at the cut is known to be nonpositive. The production budget is derived. -/
theorem recentNashProduction_bound_of_nonpos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s σ t η M₀ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsσ : s < σ) (hη : 0 < η) (hgap : η < t - σ) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (hNσ : ∀ y, pointedNashEntropy g K s σ y ≤ 0) (x z : M)
    (hmoment : (∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2
      ∂conjugateKernelMeasure g K b x t) ≤ M₀) :
    0 ≤ recentNashProduction g K s σ t z ∧
      recentNashProduction g K s σ t z ≤
        Real.exp (M₀ / (4 * η)) *
          Real.sqrt (((Module.finrank ℝ E : ℝ) / (2 * (σ - s))) *
            (b - σ) * (-pointedNashEntropy g K s b x)) +
          ((Module.finrank ℝ E : ℝ) / (2 * (σ - s))) * η := by
  have hσb : σ < b := by linarith
  have hbudget : recentNashProduction g K s σ b x ≤ -pointedNashEntropy g K s b x := by
    rw [recentNashProduction_eq hK hg has hsσ hσb le_rfl hSR x]
    have hn : (∫ y, pointedNashEntropy g K s σ y
        ∂conjugateKernelMeasure g K b x σ) ≤ 0 := integral_nonpos hNσ
    linarith
  have hsmooth := (nashEntropyProduction_contMDiffOn hK hg has).mono
    (show Ioo σ b ×ˢ (univ : Set M) ⊆ Ioo s b ×ˢ univ from
      fun p hp => ⟨⟨hsσ.trans hp.1.1, hp.1.2⟩, hp.2⟩)
  exact kernelEvolution_recent_production_bound hK hg (has.trans hsσ.le)
    hη hgap htb (by positivity) (q := nashEntropyProduction g K s) hsmooth.continuousOn
    (fun r hr => contMDiffOn_univ.mp
      (hsmooth.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (s := univ) (fun y _ => ⟨hr, mem_univ y⟩)))
    (fun r hr => nashEntropyProduction_mem_Icc hK hg has hsσ hr.1.le hr.2
      (fun q hq => hSR q ⟨hq.1, hq.2.trans hr.2⟩))
    (fun r hr => hSR r ⟨hsσ.trans hr.1, hr.2⟩) x z hbudget hmoment

variable [NeZero (Module.finrank ℝ E)]

/-- Original-reference recent entropy production on an actual closed Ricci
flow. The only numerical coefficient supplied is a target second-moment bound;
the source, its bounds and the entropy budget are all derived. -/
theorem recentNashProduction_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b₀ b σ t η M₀ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b₀ K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b₀)
    (ha : a ≤ 0) (hσ : 0 < σ) (hη : 0 < η) (hgap : η < t - σ)
    (htb : t ≤ b) (hbb : b ≤ b₀)
    (hreg : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (x z : M)
    (hmoment : (∫ y, (riemannianEDistOf (S.family.metric t) z y).toReal ^ 2
      ∂conjugateKernelMeasure S.family.metric K b x t) ≤ M₀) :
    0 ≤ recentNashProduction S.family.metric K 0 σ t z ∧
      recentNashProduction S.family.metric K 0 σ t z ≤
        Real.exp (M₀ / (4 * η)) *
          Real.sqrt (((Module.finrank ℝ E : ℝ) / (2 * σ)) *
            (b - σ) * (-pointedNashEntropy S.family.metric K 0 b x)) +
          ((Module.finrank ℝ E : ℝ) / (2 * σ)) * η := by
  have hσb : σ < b := by linarith
  have hb : 0 < b := hσ.trans hσb
  have hKr : IsEvolvingHeatKernel S.family.metric a b K :=
    hK.restrict hg le_rfl (ha.trans_lt hb) hbb
  have hgr : MetricFamilyLocallySmoothOn S.family.metric a b :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.mono hg (Icc_subset_Icc le_rfl hbb)
  have hSR (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) (y : M) (V : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric r) y V V ≤
        deriv (fun u => (S.family.metric u).inner y V V) r := by
    have h := metricDerivAt S hS ⟨r, hreg ⟨ha.trans_lt hr.1, hr.2⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric r) y (vec2 V V)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hNσ (y : M) : pointedNashEntropy S.family.metric K 0 σ y ≤ 0 := by
    have hn := pointedNashEntropy_nonpos S hS hK hg (hσb.le.trans hbb)
      (fun r hr => hreg ⟨hr.1, hr.2.trans hσb⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans hσb.le⟩)
      (τ := σ) ⟨hσ, by linarith⟩ y
    simpa only [sub_self] using hn
  simpa only [sub_zero] using recentNashProduction_bound_of_nonpos hKr hgr ha hσ
    hη hgap htb hSR hNσ x z hmoment

end RicciFlow.Bamler.Entropy
