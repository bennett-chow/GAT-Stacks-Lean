/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalCompactTestHeatCommutator
import RicciFlow.VolumeDichotomy.ClosedTerminalTestPairingRecovery
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowKernelSliceJets

/-! # Pointwise identification of the two original commutator limits on prescribed charts -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- For each initial compact test, the two actual physical operators can have
only the same locally uniform limit on a prescribed later comparison.
Its sequence, volume convergence, embeddings and terminal tests are coupled
through one regular slice comparison. -/
theorem original_compact_chart_pointwise_heat_commutation
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {s t : ℝ} (st : s < t) (past : t < 0)
    {d n : ℕ} {U X : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    [IsManifold (𝓡 d) ∞ U] [T2Space U] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (a : X → Z) (ha : Topology.IsOpenEmbedding a) (μ : Measure Z)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (g : SmoothRiemannianMetric (𝓡 n) X) (x : X)
    (C : RegularSliceComparison g x (fun i => P.metric i t) (P.sliceKernel t)
      (fun S => μ.real (a '' S)))
    (G : SmoothRiemannianMetric (𝓡 d) U) (e : ℕ → U → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i)) (hi : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (C.seq i) s) (e i) (he i)) G G)
    (φ : U → ℝ) (smooth : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ) (compact : HasCompactSupport φ) :
    let R := P.subsequence C.seq C.strict.tendsto_atTop
    let seed i := (e i).extend φ 0
    let h i := kernelEvolution (R.metric i) (R.originalKernel i) s (seed i)
    let f i r := kernelPotential (R.metric i) (R.originalKernel i) r 0 (R.pole i)
    let D i r (z : N → ℝ) (y : N) := (0-r) * (sliceLaplacian (R.metric i) r z y -
      (R.metric i r).inner y (gradientFun (R.metric i r) (f i r) y)
        (gradientFun (R.metric i r) z y))
    let b i := D i t (h i t)
    let w i := kernelEvolution (R.metric i) (R.originalKernel i) s (D i s (seed i)) t
    ∀ v q : C.domain → ℝ, TendstoLocallyUniformly (fun i => b i ∘ C.embed i) v atTop →
      TendstoLocallyUniformly (fun i => w i ∘ C.embed i) q atTop → v = q := by
  intro R seed h f D b w v q l₁ l₂
  let : MeasurableSpace C.domain := borel C.domain
  let : BorelSpace C.domain := ⟨rfl⟩
  let : SigmaCompactSpace C.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) C.domain.isOpen)
  let j : C.domain → Z := a ∘ Subtype.val
  have hj : Topology.IsOpenEmbedding j := ha.comp C.domain.isOpen.isOpenEmbedding_subtypeVal
  let ν i := P.sliceKernel t (C.seq i)
  have hrows : ∀ᶠ i in atTop, -((R.depth i : ℝ)+1) ≤ s := by
    have deep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp R.depth_tendsto
    filter_upwards [deep.eventually_ge_atTop (-s)] with i hi
    change -s ≤ (R.depth i : ℝ) at hi
    linarith only [hi]
  have reg : ∀ᶠ i in atTop, Continuous (b i) ∧ Continuous (w i) := by
    filter_upwards [hrows] with i deep
    have hk := R.originalKernel_on_slab i
    have seedReg := closedLine_compact_chart_seed_smooth (e i) (he i) (hi i) smooth compact
    have data (z : N → ℝ) (sz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ z) :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (kernelEvolution (R.metric i) (R.originalKernel i) s z t) :=
      contMDiffOn_univ.mp ((hk.smoothInitial s ⟨deep,st.trans past⟩ z sz).comp
        (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨⟨st.le,past.le⟩,mem_univ _⟩))
    have bracket (r : ℝ) (hr : -((R.depth i : ℝ)+1) ≤ r) (hr' : r < 0)
        (z : N → ℝ) (sz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ z) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (D i r z) :=
      contMDiff_const.mul ((contMDiff_laplacian_leviCivita _ sz).sub
        (contMDiff_g_inner_of_smooth_sections _ ⟨_,gradientFun_smooth _
          (kernelPotential_contMDiff hk hr hr' le_rfl (R.pole i))⟩ ⟨_,gradientFun_smooth _ sz⟩))
    exact ⟨(bracket t (deep.trans st.le) past _ (data _ seedReg)).continuous,
      (data _ (bracket s deep (st.trans past) _ seedReg)).continuous⟩
  have em (i : ℕ) : MeasurableEmbedding (C.embed i) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (C.localDiffeo i).contMDiff.continuous (C.injective i)
      (C.localDiffeo i).isOpenMap).measurableEmbedding
  apply closedKernel_equal_chart_limits_of_terminal_test_pairings (n := n) C.embed j em hj ν μ
    (hrows.mono fun i deep => (R.originalKernel_on_slab i).isProbabilityMeasure_conjugate
      (deep.trans st.le) past.le le_rfl (R.pole i)) (fun S hS => by
        simpa only [ν,j,image_comp] using C.compactMass S hS)
    b w v q (reg.mono fun i hi => hi.1.comp (C.localDiffeo i).contMDiff.continuous)
    (reg.mono fun i hi => hi.2.comp (C.localDiffeo i).contMDiff.continuous) l₁ l₂
  intro ψ hs hc
  exact R.compact_chart_weighted_laplacian_heat_commutator (hε.comp C.strict.tendsto_atTop)
    (C.strict.tendsto_atTop.eventually good) st past G e he hi hg _ C.embed C.localDiffeo
    C.injective C.metric smooth compact hs hc

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
