/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Entropy and almost selfsimilarity on the original admitted interval -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]


/-- A small original Nash drop gives the full selfsimilarity predicate for the
same metric, kernel, pole and radius; all analytic slab inputs are derived. -/
theorem isAlmostSelfsimilar_of_nash_drop_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hslab : Icc (splittingStart T δ r) T ⊆ D.carrier)
    (hsmall : δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p) :
    IsAlmostSelfsimilar S K T ε r p := by
  have haT : splittingStart T δ r < T := by
    exact sub_lt_self T (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr))
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval haT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hKslab := hK (splittingStart T δ r) T haT hslab
  have hreg : Ioo (splittingStart T δ r) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact isAlmostSelfsimilar_of_nash_drop S hS hKslab hg le_rfl hreg hslab
    le_rfl hδ hε hr hsmall p hanchor hdrop

/-- Almost selfsimilarity on the actual interval controls the original entropy
on the complete inner scale band, including its endpoints. -/
theorem IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε) (hsmall : δ ≤ selfsimilarEntropyThreshold Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2))
    (hτ₁ : τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
    |pointedNashEntropy S.base.metric K (T - τ₀) T p -
      pointedNashEntropy S.base.metric K (T - τ₁) T p| ≤ ε := by
  have haT : splittingStart T δ r < T := by
    exact sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected hinterval haT h.time_domain
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension h.time_domain
  have hreg : Ioo (splittingStart T δ r) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans h.time_domain)).trans hregular
  exact h.pointedNashEntropy_oscillation_le_of_le_threshold hS
    (hK (splittingStart T δ r) T haT h.time_domain) hg le_rfl le_rfl
    hreg h.time_domain hε hsmall hanchor hτ₀ hτ₁

end RicciFlow.Bamler.Structure
