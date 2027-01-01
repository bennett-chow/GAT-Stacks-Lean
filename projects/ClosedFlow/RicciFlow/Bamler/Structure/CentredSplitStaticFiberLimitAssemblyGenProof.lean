/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticLimitGenSplit
import RicciFlow.Bamler.Structure.HLimGenFlatModelProof
import RicciFlow.Bamler.Structure.HLimGenShiAssembly
import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry
import RicciFlow.Bamler.Structure.HLimGenForwardFlatCharts
import RicciFlow.Bamler.Structure.CentredForwardExtensionShiftedProof
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-! # hLim-Gen child Asm: the fiber limit from the flat core and forward compactness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`,
lines 7126–7150, read on the flat model. Proof of the frozen
`CentredSplitStaticFiberLimitAssemblyStatementGen E n` (`CentredSplitStaticLimitGenSplit.lean`)
for every `n`: the flat core (`CentredFlatCoreStatementGen`) and forward compactness
(`CentredForwardCompactnessStatementGen`) give the centred static split fiber limit
(`CentredSplitStaticFiberLimitStatementGen`).

The proof is the dimension-`n` port of the proved dimension-four chain

* `centredSplitStaticPastFiberLimit''_of_core` (`CentredFlatCoreProof.lean`): the limit is the
  flat model, here `FlatModelGen n` (row 19, `flatModelGenStatement`), with charts `ψ i ∘ ι`;
  the past convergence and the coordinate convergence are those of the core read through
  `ι ∘ c.symm = id`; the initial geometry at the slices `sᵢ` and `sᵢ - τ` comes from
  `chartsInitialGeometryGen` (row 18 part, proved for every `n`);
* `centredForwardStaticExtension''_of_children` (`CentredForwardExtensionShiftedProof.lean`):
  pseudolocality at the earlier time `sᵢ - τ`
  (`ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry_gen`, proved here) gives a
  uniform forward curvature bound, the interior Shi estimate `centredForwardInteriorShiGen`
  (row 22) gives uniform forward derivative bounds, and forward compactness (the binder)
  gives forward convergence;
* `centredSplitStaticFiberLimit_of_children''`: the past and forward windows are glued.

`Fin 4`, `𝓡 4` and `Fin 2` become `Fin n`, `𝓡 n` and `Fin (n - 2)`; the `local_split`,
`fiber_complete` and `fiber_curvature` fields are those of `FlatModelGen n` at its origin.
The premise `2 ≤ n` is used only by pseudolocality and the chart initial geometry. At `n = 2`
the coordinate family is empty and the fiber is the whole flat plane; nothing changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Shifted pseudolocality on the rows, in dimension `n ≥ 2`.** If the time-`(s - τ)` ball
of radius `r` about `y` is `δ`-almost Euclidean, for the `δ, r` of
`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen` at `a = b = 1`, then
`|Rm|(y, s + t) ≤ 1/τ + 1` for `t ∈ [0, 1/2]`. The dimension-four form is
`ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry`. -/
theorem ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry_gen {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s τ : ℝ),
      0 < τ → τ ≤ 1 / 2 → Icc (s - 3) (s + 3) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric (X.data.S.base.metric (s - τ))) (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y ≤
          1 / τ + 1 := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen.{u} (E := E) hdim hn
      one_pos one_pos le_rfl
  refine ⟨δ, hδ, r, hr, fun X s τ hτ hτ1 hreg y hy t ht => ?_⟩
  have hw : Icc (s - τ - 2) (s - τ + 2) ⊆ X.domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hreg
  have h := hrow X (s - τ) hw y hy (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : s - τ + (t + τ) = s + t := by ring
  rw [he] at h
  have hinv : 1 / (t + τ) ≤ 1 / τ := one_div_le_one_div_of_le hτ (by linarith [ht.1])
  linarith

/-- **Child Asm of hLim-Gen child 1, proved for every `n`.** The flat core and forward
compactness give the centred static split fiber limit, built on the flat model `ℝⁿ`. -/
theorem centredSplitStaticFiberLimitAssemblyGen {n : ℕ} :
    CentredSplitStaticFiberLimitAssemblyStatementGen.{u} E n := by
  intro hCore hAA hdim hn hW A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, ψ, hC, ⟨τ, hτ, hτ2, hCτ⟩, hS, hPast⟩ :=
    hCore hdim hn hW A X y s p B δ D hrows
  obtain ⟨FM⟩ := flatModelGenStatement.{u} n
  have hcont : Continuous FM.toEuclidean := FM.toEuclidean_smooth.continuous
  have hIG := chartsInitialGeometryGen.{u} (E := E) n hdim hn
  have hwin2 : ∀ j, Icc (s j - 2) (s j + 2) ⊆ (X j).domain.regular := fun j =>
    centred_window_subset (hrows.tol_pos j) (hrows.tol_le j) (hrows.regular j)
  have hwin3 : ∀ j, Icc (s j - 3) (s j + 3) ⊆ (X j).domain.regular := fun j =>
    centred_window_subset_three (hrows.tol_pos j) (hrows.tol_le j) (hrows.regular j)
  have hwin1 : ∀ i, Icc (s (φ i) - 1) (s (φ i) + 1) ⊆ (X (φ i)).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hwin3 (φ i))
  -- The limit data: the flat model with charts `ψ i ∘ ι`.
  let dom : ℕ → Set FM.carrier := fun i => FM.toEuclidean ⁻¹' U i
  let ch : ∀ i, FM.carrier → (X (φ i)).data.M := fun i x => ψ i (FM.toEuclidean x)
  have hdom : ∀ i, IsOpen (dom i) := fun i => (hC.1 i).1.preimage hcont
  have hexh : ∀ K : Set FM.carrier, IsCompact K → ∀ᶠ i in atTop, K ⊆ dom i := by
    intro K hK
    filter_upwards [hC.2.1 _ (hK.image hcont)] with i hi x hx
    exact hi (mem_image_of_mem _ hx)
  have hch : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (ch i) (dom i) := fun i =>
    (hC.2.2.1 i).1.comp FM.toEuclidean_smooth.contMDiffOn fun x hx => hx
  -- Past convergence, read through `ι ∘ c.symm = id`.
  have hpast : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) FM.carrier, ∀ K ⊆ c.target,
      IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
        MapCPConvergenceOn
          (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
          (fun i => rowMetricCoord (X (φ i)).data.S.base.metric (s (φ i)) (ch i) c)
          (limitMetricCoord FM.metric c) := by
    intro c hc K _ hK
    obtain ⟨η, hη, h⟩ := hPast K hK
    refine ⟨η, hη, fun q => ?_⟩
    have e : (fun i => rowMetricCoord (X (φ i)).data.S.base.metric (s (φ i)) (ch i) c) =
        fun i => rowMetricCoord (X (φ i)).data.S.base.metric (s (φ i)) (ψ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) := by
      funext i
      refine rowMetricCoord_congr _ _ (funext fun v => ?_)
      change ψ i (FM.toEuclidean (c.symm v)) = ψ i v
      rw [FM.atlas_symm c hc v]
    rw [e, FM.metric_coord c hc]
    exact h q
  -- Pseudolocality from the slice `sᵢ`.
  have hPL : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set FM.carrier, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (φ i)).data.S.base.metric (s (φ i) + t)) (ch i x) ≤ a / t + b := by
    intro a ha b hb hb1 K hK
    obtain ⟨δ', hδ', r, hr, hrow⟩ :=
      ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen.{u} (E := E) hdim hn
        ha hb hb1
    filter_upwards [hIG (fun i => X (φ i)) (fun i => s (φ i)) (fun i => p (φ i)) U ψ hC δ'
      hδ' r hr _ (hK.image hcont)] with i hi x hx
    exact hrow (X (φ i)) _ (hwin2 _) (ch i x) (hi _ (mem_image_of_mem _ hx))
  -- A uniform forward curvature bound, by pseudolocality from the slice `sᵢ - τ`.
  obtain ⟨δ₀, hδ₀, r₀, hr₀, hrow₀⟩ :=
    ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry_gen.{u} (E := E) hdim hn
  have hCurv : ∀ K : Set FM.carrier, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (φ i)).data.S.base.metric (s (φ i) + t)) (ch i x) ≤ C := by
    intro K hK
    refine ⟨1 / τ + 1, ?_⟩
    filter_upwards [hIG (fun i => X (φ i)) (fun i => s (φ i) - τ) (fun i => p (φ i)) U ψ hCτ
      δ₀ hδ₀ r₀ hr₀ _ (hK.image hcont)] with i hi x hx t ht
    exact hrow₀ (X (φ i)) (s (φ i)) τ hτ hτ2 (hwin3 _) (ch i x)
      (hi _ (mem_image_of_mem _ hx)) t ht
  -- Interior Shi bounds and forward compactness.
  have hShi := centredForwardInteriorShiGen.{u} (E := E) n hdim hn (fun i => X (φ i))
    (fun i => s (φ i)) FM.carrier FM.metric dom ch hwin1 hdom hexh hch hpast hCurv
  have hFwd := hAA hdim (fun i => X (φ i)) (fun i => s (φ i)) FM.carrier FM.metric dom ch
    hwin1 hdom hexh hch hpast hPL hShi
  refine ⟨{
    subsequence := φ
    strictMono := hφ
    Limit := FM.carrier
    metric := FM.metric
    coordinate := flatCoordinateGen n FM.toEuclidean
    coordinate_smooth := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨a.1 + 2, by omega⟩ : Fin n)).contMDiff.comp
        FM.toEuclidean_smooth
    basepoint := FM.origin
    domain := dom
    domain_open := hdom
    exhausts := hexh
    chart := ch
    chart_smooth := hch
    lift := fun _ => FM.origin
    lift_spec := Eventually.of_forall fun i => by
      refine ⟨?_, ?_⟩
      · change FM.toEuclidean FM.origin ∈ U i
        rw [FM.origin_spec]
        exact (hC.1 i).2.1
      · change ψ i (FM.toEuclidean FM.origin) = p (φ i)
        rw [FM.origin_spec]
        exact (hC.1 i).2.2
    lift_tendsto := tendsto_const_nhds
    metric_converges := ?_
    coordinate_converges := ?_
    ricci_flat := FM.ricci_flat
    local_split := FM.local_split
    fiber_complete := FM.fiber_complete FM.origin
    fiber_curvature := FM.fiber_curvature FM.origin }⟩
  · intro c hc K hKc hK
    obtain ⟨η₁, hη₁, hp⟩ := hpast c hc K hKc hK
    obtain ⟨η₂, hη₂, hf⟩ := hFwd c hc K hKc hK
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q => ((hp q).union (hf q)).mono_set ?_⟩
    intro v hv
    rcases le_total v.1 0 with h | h
    · exact Or.inl ⟨⟨by linarith [hv.1.1, min_le_left η₁ η₂], h⟩, hv.2⟩
    · exact Or.inr ⟨⟨h, by linarith [hv.1.2, min_le_right η₁ η₂]⟩, hv.2⟩
  · intro a c hc K hK _ q
    change MapCPConvergenceOn K q (fun i v => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i))) a (s (φ i))
        (ψ i (FM.toEuclidean (c.symm v))))
      (fun v => FM.toEuclidean (c.symm v) ⟨a.1 + 2, by omega⟩)
    simp only [FM.atlas_symm c hc]
    refine mapCPConvergenceOn_of_eventually (fun m ε hε => ?_) q
    filter_upwards [hS K hK m ε hε] with i hi x hx
    exact hi x hx a

/-- **hLim-Gen child 1 over the flat core, forward compactness and the blow-down**: the
assembly child is now proved. -/
theorem centredSplitStaticLimitGen_of_core_forward_blowDown {n : ℕ}
    (hCore : CentredFlatCoreStatementGen.{u} E n)
    (hAA : CentredForwardCompactnessStatementGen.{u} E n)
    (hBlow : CentredBlowDownEntropyStatementGen.{u} E n) :
    CentredSplitStaticLimitStatementGen.{u} E n :=
  centredSplitStaticLimitGen_of_coreChildren centredSplitStaticFiberLimitAssemblyGen hCore hAA
    hBlow

end RicciFlow.Bamler.Structure
