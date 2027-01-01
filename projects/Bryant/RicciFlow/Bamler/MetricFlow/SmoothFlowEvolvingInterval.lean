/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingConcentration
import RicciFlow.Analysis.Heat.EvolvingKernelRestriction

/-!
# The evolving metric flow of journal Theorem 3.36 over an arbitrary interval of times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
first assertion and (B), for a super Ricci flow `g_t` over an arbitrary interval `I` of times on
a compact connected boundaryless manifold. The compact-slab theorems
(`evolvingMetricFlowOfSuperRicciFlow`, `isHConcentrated_evolvingFlowOn_bamlerHn`) need `g` and
its heat kernel on a closed slab `[a, b]` containing the times. Here the interval `J` may be
left-open with `g` not extending to its left end (e.g. `(a, b]`), or unbounded (e.g. `(-∞, 0]`).
The hypotheses are only local in time:

- `g` is smooth on every compact slab `[c, d] ⊆ J` (`MetricFamilySmoothOn`);
- one kernel `K` satisfies the evolving heat-kernel contract on every such slab. By
  `exists_isEvolvingHeatKernel_of_ordConnected` such a `K` exists as soon as every slab has a
  heat kernel (`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn`);
- `∂ₜg ≥ -2 Ric` at interior times of `J`.

All Definition 3.1 axioms, and the `H_n`-concentration, involve finitely many times, and are
taken from the compact slab spanned by them. The metric flow is the repository's
`smoothMetricFlow` over `J`.

- `evolvingMetricFlowOfSuperRicciFlowOn`: the metric flow over `J`; rows `K(x,t;·,s) dg_s`
  (`evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply`);
- `isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn`: Theorem 3.36(B) over `J`;
- `forall_isEvolvingHeatKernel_of_lt`: the contract on the nondegenerate slabs `[c, d]`, `c < d`,
  suffices, since it is vacuous on a degenerate slab `[c, c]`.

This is the repository's one construction of the evolving metric flow over a set of times.
Its consumers:
- the heat-flow and natural-topology assertions (C), (D) over `J`
  (`SmoothFlowEvolvingIntervalHeat`, `SmoothFlowEvolvingIntervalTopology`);
- the parabolic self-similarities of `SmoothFlowEvolvingSelfSimilar`;
- the metric soliton of a compact gradient shrinking soliton, journal Example 3.44
  (`ShrinkingSolitonMetricSoliton`, `ShrinkingSolitonPotential`).
-/

open Set MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}

attribute [local instance] borelOf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- On a degenerate slab `[c, c]` the evolving heat-kernel contract is vacuous: each field
quantifies over times `c ≤ s < t ≤ c`, `s ∈ [c, c)` or `t ∈ (c, c]`. -/
private theorem isEvolvingHeatKernel_self (c : ℝ) : IsEvolvingHeatKernel g c c K where
  smooth _ hp := (not_lt.mpr hp.2.2 (hp.1.trans_lt hp.2.1)).elim
  positive _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  forward _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  adjoint _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  integrableEarlier _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  integrableLater _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  mass _ _ hcs hst htc := (not_lt.mpr htc (hcs.trans_lt hst)).elim
  composition _ _ _ hcs hsr hrt htc := (not_lt.mpr htc (hcs.trans_lt (hsr.trans hrt))).elim
  solvesContinuousData _ hs := (not_lt.mpr hs.1 hs.2).elim
  uniqueContinuousData _ hs := (not_lt.mpr hs.1 hs.2).elim
  smoothPositiveTimeData _ hs := (not_lt.mpr hs.1 hs.2).elim
  uniformInitial _ hs := (not_lt.mpr hs.1 hs.2).elim
  smoothInitial _ hs := (not_lt.mpr hs.1 hs.2).elim
  weakEarlier _ ht := (not_lt.mpr ht.2 ht.1).elim
  weakLater _ hs := (not_lt.mpr hs.1 hs.2).elim

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- **The contract on nondegenerate slabs suffices.** A kernel satisfying the evolving heat-kernel
contract on every slab `[c, d]`, `c < d` in `J`, satisfies it on every compact slab of `J`, since
the contract is vacuous on a degenerate slab `[c, c]`. -/
theorem forall_isEvolvingHeatKernel_of_lt
    (hK : ∀ c ∈ J, ∀ d ∈ J, c < d → IsEvolvingHeatKernel g c d K) :
    ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K := fun c hc d hd hcd =>
  hcd.lt_or_eq.elim (hK c hc d hd) fun h => h ▸ isEvolvingHeatKernel_self c

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- A kernel satisfying the evolving heat-kernel contract on every compact slab of `J` is a
reproducing density over `J`. -/
theorem isReproducingDensity_of_forall_isEvolvingHeatKernel
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K) :
    IsReproducingDensity (sliceVolume g) K J where
  measurable s hs t ht hst :=
    (isReproducingDensity_of_isEvolvingHeatKernel (hK s hs t ht hst.le)).measurable s
      ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst
  pos s hs t ht hst := (hK s hs t ht hst.le).positive s t le_rfl hst le_rfl
  mass s hs t ht hst := (hK s hs t ht hst.le).mass s t le_rfl hst le_rfl
  reproduction r hr s _ t ht hrs hst x z :=
    (hK r hr t ht (hrs.trans hst).le).composition r s t le_rfl hrs hst le_rfl x z

/-- On an order-connected `J`, the open interval between two times lies in the interior. -/
private theorem Ioo_subset_interior (hJ : J.OrdConnected) {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) :
    Ioo c d ⊆ interior J :=
  interior_maximal (Ioo_subset_Icc_self.trans (hJ.out hc hd)) isOpen_Ioo

/-- The `Φ`-gradient estimate over `J`, from the compact slabs of `J`. -/
theorem phiGradientEstimate_of_forall_isEvolvingHeatKernel (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    PhiGradientEstimate g (timeKernel (sliceVolume g) K) J := by
  intro s hs t ht hst
  exact phiGradientEstimate_evolving_of_superRicciFlow (hK s hs t ht hst.le)
    (hsrf.mono (Ioo_subset_interior hJ hs ht))
    (metricFamilyTimeDifferentiableOn_of_smoothOn hst.le (hg s hs t ht hst.le))
    (metricFamilyGradientNormContinuousOn_of_smoothOn hst.le (hg s hs t ht hst.le))
    s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst

/-- **Journal Theorem 3.36, first assertion, over an arbitrary interval of times `J`.** Let `g`
be smooth on every compact slab of the order-connected set `J`, with `∂ₜg ≥ -2 Ric` at interior
times, and let `K` satisfy the evolving heat-kernel contract on every compact slab of `J`. Then
the length-metric slices of `g_t` and the conjugate heat-kernel measures `K(x,t;·,s) dg_s` form a
metric flow over `J`. -/
def evolvingMetricFlowOfSuperRicciFlowOn (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) : MetricFlow.{u} J :=
  smoothMetricFlow g J (sliceVolume g) K (isReproducingDensity_of_forall_isEvolvingHeatKernel hK)
    (phiGradientEstimate_of_forall_isEvolvingHeatKernel hJ hg hK hsrf)

/-- The slices of `evolvingMetricFlowOfSuperRicciFlowOn` are the length-metric slices of `g_t`
(definitionally). -/
theorem evolvingMetricFlowOfSuperRicciFlowOn_slice (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) (t : J) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).Slice t = RiemannianSlice (g t) :=
  rfl

/-- Strictly earlier rows of `evolvingMetricFlowOfSuperRicciFlowOn` are `K(x,t;·,s) dg_s`. -/
theorem evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) {s t : J} (hst : s < t) (x : M) (A : Set M) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
  smoothMetricFlow_kernel_apply g J _ K _ _ hst x A

/-- **Journal Theorem 3.36(B) over an arbitrary interval of times.** Under the hypotheses of
`evolvingMetricFlowOfSuperRicciFlowOn`, the metric flow over `J` is `H_n`-concentrated,
`H_n = (n - 1)π²/2 + 4`. Each pair of times `s < t` uses the slab `[s, t]`. -/
theorem isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
  intro s t hst x y
  rcases (Subtype.coe_le_coe.mpr hst).lt_or_eq with hlt | heq
  · exact metricVariance_timeKernel_le hlt.le (hg s s.2 t t.2 hlt.le) (hK s s.2 t t.2 hlt.le)
      (hsrf.mono (Ioo_subset_interior hJ s.2 t.2)) le_rfl hlt le_rfl x y
  · have hts : t = s := (Subtype.ext heq).symm
    subst hts
    rw [(evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel_refl, Kernel.id_apply,
      Kernel.id_apply, metricVariance_dirac_dirac]
    exact le_self_add

/-- **Existence form over an arbitrary interval of times, conditional only on heat-kernel
existence on compact slabs.** If `g` is smooth with `∂ₜg ≥ -2 Ric` over the order-connected
set `J` and has a heat kernel on every compact slab of `J`, then one kernel `K` satisfies the
contract on every compact slab, its metric flow over `J` has rows `K(x,t;·,s) dg_s`, and that
flow is `H_n`-concentrated. -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn (hJ : J.OrdConnected)
    (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    (hex : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → CompactEvolvingHeatKernelConclusion g c d)
    (hsrf : IsSuperRicciFlowOn g (interior J)) :
    ∃ (K : KernelFunction M) (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K),
      (∀ (s t : J) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s) ∧
      (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).IsHConcentrated
        (bamlerHn (Module.finrank ℝ E)) := by
  obtain ⟨K, hK⟩ := exists_isEvolvingHeatKernel_of_ordConnected hJ hg fun c hc d hd hcd =>
    compactEvolvingHeatKernelConclusion_iff.mp (hex c hc d hd hcd)
  exact ⟨K, hK, fun _ _ hst x A =>
      evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hJ hg hK hsrf hst x A,
    isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hJ hg hK hsrf⟩

end Bamler.SmoothFlow

end
