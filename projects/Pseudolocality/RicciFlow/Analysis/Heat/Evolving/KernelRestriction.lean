/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinSmooth
import RicciFlow.Geometry.Metric.Family.Extension

/-!
# Restriction of the same actual kernel to smaller closed slabs

Compact uniqueness survives restriction without extending a competing solution.
The canonical volume rate is unchanged at new endpoints because the original
local metric hypothesis supplies one genuine smooth coefficient extension.
All conclusions retain the original kernel values and original slice measures.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [TopologicalSpace M] in
/-- The actual positive-gap domain is monotone in its outer endpoints. -/
theorem kernelDomain_mono {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    kernelDomain M c d ⊆ kernelDomain M a b :=
  fun _ hp => ⟨hac.trans hp.1, hp.2.1, hp.2.2.trans hdb⟩

omit [FiniteDimensional ℝ E] in
/-- The original local smoothness hypothesis restricts without changing the metric. -/
theorem MetricFamilyLocallySmoothOn.mono
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a ≤ c) (hdb : d ≤ b) :
    MetricFamilyLocallySmoothOn g c d := by
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hg p ⟨⟨hac.trans hp.1.1, hp.1.2.trans hdb⟩, hp.2⟩
  exact ⟨U, hU, l, hl, fun z hz hzc => he z hz
    ⟨⟨hac.trans hzc.1.1, hzc.1.2.trans hdb⟩, hzc.2⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local smooth kernel extensions also serve on any smaller slab. -/
theorem KernelSmoothOn.mono {K : KernelFunction M} {a b c d : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hac : a ≤ c) (hdb : d ≤ b) :
    KernelSmoothOn (I := I) K c d := by
  intro p hp
  obtain ⟨U, hU, F, hF, he⟩ := hK p (kernelDomain_mono hac hdb hp)
  exact ⟨U, hU, F, hF, fun q hq => he ⟨hq.1, kernelDomain_mono hac hdb hq.2⟩⟩

/-- Restricting the terminal time preserves the exact finite solution class. -/
theorem IsHeatSolution.restrict_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {s b d : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s b φ u) (hdb : d ≤ b) : IsHeatSolution g s d φ u where
  continuous := hu.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  spatialC2 := fun t ht => hu.spatialC2 t ⟨ht.1, ht.2.trans_le hdb⟩
  equation := fun t ht => hu.equation t ⟨ht.1, ht.2.trans_le hdb⟩
  initial := hu.initial

variable [T2Space M] [CompactSpace M]

/-- The original endpoint volume rate is unchanged on a nondegenerate smaller
slab, including both of its new endpoints. No off-slab metric values are used. -/
theorem volumeRateWithin_restrict
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (ht : t ∈ Icc c d) (x : M) :
    volumeRateWithin g c d t x = volumeRateWithin g a b t x := by
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hc : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have ht' : t ∈ Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
  have hes : EqOn G g (Icc c d) := fun r hr => he r ⟨hac.trans hr.1, hr.2.trans hdb⟩
  rw [← volumeRateWithin_congr_metric hes ht x, ← volumeRateWithin_congr_metric he ht' x]
  rw [volumeRateWithin_eq_half_trace_of_smooth_collar G isOpen_Ioo hG hcd
    ((Icc_subset_Icc hac hdb).trans hc) ht x,
    volumeRateWithin_eq_half_trace_of_smooth_collar G isOpen_Ioo hG hab hc ht' x]

variable [I.Boundaryless]

/-- The same actual classical core restricts to any smaller time slab.
Uniqueness is re-proved by compact comparison on that slab itself. -/
theorem IsClassicalHeatKernelCore.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hac : a ≤ c) (hdb : d ≤ b) :
    IsClassicalHeatKernelCore g c d K := by
  have hsol : ∀ s ∈ Ico c d, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s d φ (kernelEvolution g K s φ) := by
    intro s hs φ hφ
    exact (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).restrict_terminal hdb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_⟩
  · intro s t hcs hst htd
    exact hK.continuousPoles s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.spatialSmooth s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.nonnegative s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd x y
    exact (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc le_rfl hdb)
  · intro s t hcs hst htd
    exact hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.mass s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s r t hcs hsr hrt htd
    exact hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  · intro s hs φ hφ u hu
    exact ((isHeatSolution_iff_potential_zero g s d φ u).mp hu).unique
      ((isHeatSolution_iff_potential_zero g s d φ _).mp (hsol s hs φ hφ))
      continuousOn_const
  · intro s hs φ hφ U hU
    exact Filter.Eventually.filter_mono (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))
      (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ U hU)

/-- The exact original full kernel contract restricts, including the
endpoint-safe adjoint, original uniqueness class and both diagonal filters.
This is a conditional law and does not assert existence of a full kernel. -/
theorem IsEvolvingHeatKernel.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) : IsEvolvingHeatKernel g c d K := by
  have hsol : ∀ s ∈ Ico c d, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s d φ (kernelEvolution g K s φ) := by
    intro s hs φ hφ
    exact (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).restrict_terminal hdb
  refine ⟨hK.smooth.mono hac hdb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hcs hst htd
    exact hK.positive s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd x y
    exact (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc le_rfl hdb)
  · intro s t hcs hst htd x y
    rw [volumeRateWithin_restrict hg hac hcd hdb ⟨hcs, hst.le.trans htd⟩ y]
    exact (hK.adjoint s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc hac le_rfl)
  · intro s t hcs hst htd
    exact hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.mass s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s r t hcs hsr hrt htd
    exact hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  · intro s hs φ hφ u hu
    exact ((isHeatSolution_iff_potential_zero g s d φ u).mp hu).unique
      ((isHeatSolution_iff_potential_zero g s d φ _).mp (hsol s hs φ hφ)) continuousOn_const
  · intro s hs φ hφ
    exact (hK.smoothPositiveTimeData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Ioc_subset_Ioc le_rfl hdb) Subset.rfl)
  · intro s hs φ hφ U hU
    exact Filter.Eventually.filter_mono (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))
      (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ U hU)
  · intro s hs φ hφ
    exact (hK.smoothInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  · intro t ht x φ hφ
    exact (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ).mono_left
      (nhdsWithin_mono t (Ico_subset_Ico hac le_rfl))
  · intro s hs y φ hφ
    exact (hK.weakLater s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ y φ hφ).mono_left
      (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))

/-- The exact original analytic restriction field follows from the full
kernel and original local coefficient hypothesis in the general normed model. -/
theorem IsEvolvingHeatKernel.restrictionLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.RestrictionLaw g K a b := fun _ _ hac hcd hdb => hK.restrict hg hac hcd hdb

end RicciFlow.Analysis.Heat.Evolving
