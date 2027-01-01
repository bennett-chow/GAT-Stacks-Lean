/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingInterval
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.Bamler.Transport.Neighborhoods

/-! # Original smooth transport neighborhoods as metric-flow P-star neighborhoods

The original metrics, heat kernel and points are retained. Equality of the actual
kernel measures (including Dirac rows) and Wasserstein duality identify the two
neighborhoods. All three nonnegative radii may vanish. This supplies original-object
correspondence for Bamler III, arXiv:2009.03243v2, Section15, using the completed-II
smooth metric-flow construction; no limit mass estimate is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open RicciFlow.Bamler.Transport Bamler.MetricFlow MeasureTheory.ProbabilityMeasure
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.SmoothFlow
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}
  (hJ : J.OrdConnected)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
    MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every original metric-flow kernel row equals the original conjugate measure,
including the equal-time Dirac case. -/
theorem evolvingMetricFlowOfSuperRicciFlowOn_kernel_eq_conjugateKernelMeasure
    {s t : J} (hst : s ≤ t) (p : M) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s t hst p =
      conjugateKernelMeasure g K t p s := by
  change timeKernel (sliceVolume g) K s t p = _
  rcases hst.lt_or_eq with hlt | heq
  · ext A hA
    rw [timeKernel_of_lt _ _ hlt,
      densityKernel_apply _
        ((isReproducingDensity_of_forall_isEvolvingHeatKernel hK).measurable s s.2 t t.2 hlt),
      conjugateKernelMeasure_of_lt g K hlt, withDensity_apply _ hA]
  · subst t
    rw [timeKernel_self, Kernel.id_apply, conjugateKernelMeasure_self]

/-- The original inclusion of a smooth slab identifies its transport neighborhood
with the metric-flow P-star neighborhood, with unchanged spatial and time radii. -/
theorem mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ J) (hb : b ∈ J)
    (p q : SlabPoint M a b) (A Tminus Tplus : ℝ≥0)
    (hpast : a ≤ p.2.1 - Tminus) :
    let F := evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf
    let lift : SlabPoint M a b → SpaceTime F :=
      fun z => ⟨⟨z.2.1, hJ.out ha hb z.2.2⟩, z.1⟩
    lift q ∈ parabolicNeighborhood F (lift p) A Tminus Tplus
      (hJ.out ha hb ⟨hpast, (sub_le_self _ Tminus.coe_nonneg).trans p.2.2.2⟩) ↔
    q ∈ transportNeighborhood g K (hK a ha b hb hab) p A Tminus Tplus := by
  let F := evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf
  let hs := hJ.out ha hb ⟨hpast, (sub_le_self _ Tminus.coe_nonneg).trans p.2.2.2⟩
  let s : J := ⟨p.2.1 - Tminus, hs⟩
  have heq (z : SlabPoint M a b) (hz : p.2.1 - Tminus ≤ z.2.1) :
      F.kernelProbability s ⟨z.2.1, hJ.out ha hb z.2.2⟩ hz z.1 =
        conjugateKernelProbability g K (hK a ha b hb hab) hpast hz z.2.2.2 z.1 := by
    apply Subtype.ext
    exact evolvingMetricFlowOfSuperRicciFlowOn_kernel_eq_conjugateKernelMeasure
      hJ hg hK hsrf hz z.1
  have hw (hz : p.2.1 - Tminus ≤ q.2.1) :
      wassersteinOnePrimal
        (F.kernelProbability s ⟨p.2.1, hJ.out ha hb p.2.2⟩
          (sub_le_self _ Tminus.coe_nonneg) p.1)
        (F.kernelProbability s ⟨q.2.1, hJ.out ha hb q.2.2⟩ hz q.1) =
      ENNReal.ofReal (distanceAt g K (hK a ha b hb hab) p q hpast
        (sub_le_self _ Tminus.coe_nonneg) hz) := by
    rw [wassersteinOnePrimal_eq_wassersteinOne, heq p, heq q]
    exact (ofReal_conjugateKernelDistance g K (hK a ha b hb hab) hpast
      (sub_le_self _ Tminus.coe_nonneg) p.2.2.2 hz q.2.2.2 p.1 q.1).symm
  dsimp only
  constructor
  · rintro ⟨hz, ht, hc⟩
    refine ⟨hpast, sub_le_self _ Tminus.coe_nonneg, hz, ht, ?_⟩
    rw [hw hz] at hc
    exact (ENNReal.ofReal_lt_coe_iff
      (distanceAt_nonneg g K (hK a ha b hb hab) p q hpast
        (sub_le_self _ Tminus.coe_nonneg) hz)).mp hc
  · rintro ⟨_, _, hz, ht, hc⟩
    refine ⟨hz, ht, ?_⟩
    rw [hw hz]
    exact (ENNReal.ofReal_lt_coe_iff
      (distanceAt_nonneg g K (hK a ha b hb hab) p q hpast
        (sub_le_self _ Tminus.coe_nonneg) hz)).mpr hc
end Bamler.SmoothFlow
