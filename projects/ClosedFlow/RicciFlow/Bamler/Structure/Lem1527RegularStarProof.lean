/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem1527RegularChartDimProof
import RicciFlow.Bamler.Structure.BoxesTwoSixteenEighteenSweep
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.NashLowerBoundPiece
import RicciFlow.Bamler.Structure.OriginalParabolicLimit
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric

/-! # `ℛ ⊆ ℛ*` below the top time for the pole of Lemma 15.27 (J141)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Cor_RRstar_RR` (l.5264),
`Thm_NN_in_limit` (l.5245), setting `subsec_setup_limit` (l.4471–4495); Bamler I,
Proposition 5.2 (monotonicity of `𝒩`) and Theorem 10.2 (`ε`-regularity).

`Lem1527RegularStarStatement n` (`Lem1527RegularChartDimProof.lean`, J128) is proved over the
primed `𝒮*` cover `NashRowStarCoverStatement'` (`hstar`) alone.

## Route

* **Uniform noncollapsing** (`lem1527UniformNoncollapsing`): the eventual bound
  `𝒩_{p_k, T}(τ₀) ≥ -Y` becomes a bound for every `k` at the smaller scale
  `τ₁ = min(τ₀, min_{k ≤ N} (T - s_k))`, by the monotonicity of `τ ↦ 𝒩(τ)` for large `k` and
  finiteness for small `k`.
* **The setting.** `original_terminal_support_setting` inserts the singleton top slice into `C1`;
  the result `C'` satisfies `Setting Pρ C' {T} (H_n)`, and point convergence within `C'` on `{T}`
  is point convergence within `C1` on `∅`.
* **The rows** of `Pρ` are whole support rows (`NashSupportRow'`) with data `τ₁`, `Y₁`, pole time
  `T`.
* **The generic step** (`mem_smoothSet_of_nashTransferCore'`): in any `Setting` with such rows,
  the primed Nash transfer core and `ε`-regularity give a radius floor along a sequence
  converging to a regular point, and `rowRadiusFloorSmooth'` puts the point in `ℛ*`.
* The core is `nashTransferCore'_of_rowStarCover_sweep hstar` (J105).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- **Generic `ℛ ⊆ ℛ*` from the primed Nash transfer core.** In the setting of Section 9.4
with restriction-branch support rows of bounded pole times, every regular point of the limit
below a later limit time is a point of smooth convergence: a sequence converges to it
(`exists_pointConvergesWithin_of_full_times`), the core gives `𝒩 ≥ -ε` on a window of scale
`r` along it, Bamler I, Theorem 10.2 gives `r_Rm ≥ ε r`, and `rowRadiusFloorSmooth'` applies. -/
theorem mem_smoothSet_of_nashTransferCore' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (hcore : NashTransferCoreStatement'.{u} E)
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (z : (P none).flow.SpaceTime)
    (hz : z ∈ (P none).flow.regularPart) (hlt : ∃ s ∈ I none, (z.time : ℝ) < s) :
    z ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' := by
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨X, hX0, hXc, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun n => hS.fullyDefined (some n))
    (fun n => (hIn (some n)).nonempty) hS.hConcentrated z
  subst hX0
  obtain ⟨r, hr, hev⟩ := hcore P C W hS τ₀ Y₀ hτ₀ ρ hTop X hz hlt hXc ε hε
  refine rowRadiusFloorSmooth' P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hlt hXc (ε * r) (mul_pos hε hr) ?_
  filter_upwards [hev] with k hk
  exact hreg (ρ k).toNashSupportRow.M (ρ k).toNashSupportRow.timeInterval
    (ρ k).toNashSupportRow.solution (ρ k).ordConnected (fun _ h => h) (ρ k).isRicciFlowOn
    (ρ k).kernel (ρ k).isKernel _ _ r hr hk.1 hk.2

/-- **Uniform noncollapsing at a smaller scale.** An eventual pole bound
`𝒩_{p_k, T}(τ₀) ≥ -Y` with `T - τ₀` eventually a time gives one scale `τ₁ ∈ (0, τ₀]` and one
`Y₁` with `T - τ₁` a time of every row and `𝒩_{p_k, T}(τ₁) ≥ -Y₁` for every `k`: for large `k`
by the monotonicity of the pointed Nash entropy in the scale (Bamler I, Proposition 5.2,
`pointedNashEntropy_antitoneOn_window`), for the finitely many other `k` by taking `τ₁` below
`T - s_k` for earlier times `s_k` and `Y₁` above `-𝒩_{p_k, T}(τ₁)`. -/
theorem lem1527UniformNoncollapsing {n : ℕ} [NeZero n] {M : ℕ → Type u}
    [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)} (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ D k, ∃ s ∈ D k, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k)) {T τ₀ Y : ℝ}
    (hT : ∀ k, IsGreatest (D k) T) (hτ₀ : 0 < τ₀) (p : ∀ k, M k)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ D k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (g k) (K k) (T - τ₀) T (p k)) :
    ∃ τ₁ Y₁ : ℝ, 0 < τ₁ ∧ τ₁ ≤ τ₀ ∧
      ∀ k, T - τ₁ ∈ D k ∧ -Y₁ ≤ pointedNashEntropy (g k) (K k) (T - τ₁) T (p k) := by
  obtain ⟨N, hNk⟩ := eventually_atTop.1 (hanchor.and hN)
  choose s hs hsT using fun k => hleft k T (hT k).1
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  set δ : ℝ := (Finset.range (N + 1)).inf' hne (fun k => T - s k) with hδdef
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun k _ => sub_pos.2 (hsT k)
  set τ₁ : ℝ := min τ₀ δ with hτ₁def
  have hτ₁ : 0 < τ₁ := lt_min hτ₀ hδ
  have hτ₁₀ : τ₁ ≤ τ₀ := min_le_left _ _
  have hτ₁δ : τ₁ ≤ δ := min_le_right _ _
  have hmem : ∀ k, T - τ₁ ∈ D k := by
    intro k
    rcases lt_or_ge k N with hk | hk
    · have hle : δ ≤ T - s k :=
        Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      exact (hi k).out (hs k) (hT k).1 ⟨by linarith, by linarith⟩
    · exact (hi k).out (hNk k hk).1 (hT k).1 ⟨by linarith, by linarith⟩
  set Y₁ : ℝ := max Y ((Finset.range (N + 1)).sup' hne
    (fun k => -pointedNashEntropy (g k) (K k) (T - τ₁) T (p k))) with hY₁def
  refine ⟨τ₁, Y₁, hτ₁, hτ₁₀, fun k => ⟨hmem k, ?_⟩⟩
  rcases lt_or_ge k N with hk | hk
  · have h1 := Finset.le_sup' (fun k => -pointedNashEntropy (g k) (K k) (T - τ₁) T (p k))
      (Finset.mem_range.2 (by omega : k < N + 1))
    have h2 := le_max_right Y ((Finset.range (N + 1)).sup' hne
      (fun k => -pointedNashEntropy (g k) (K k) (T - τ₁) T (p k)))
    linarith
  · obtain ⟨hA, hB⟩ := hNk k hk
    have hanti := pointedNashEntropy_antitoneOn_window (hf k) (hK k) (a := T - τ₀) (T := T)
      (by linarith) ((hi k).out hA (hT k).1) (p k)
    have h := hanti ⟨hτ₁, by linarith⟩ ⟨hτ₀, by linarith⟩ hτ₁₀
    have h2 := le_max_left Y ((Finset.range (N + 1)).sup' hne
      (fun k => -pointedNashEntropy (g k) (K k) (T - τ₁) T (p k)))
    linarith

/-- **`ℛ ⊆ ℛ*` below the top time for the pole of Lemma 15.27, over the primed `𝒮*` cover**
(`Cor_RRstar_RR`, l.5264). -/
theorem lem1527RegularStar_of_starCover {n : ℕ} [NeZero n]
    (hstar : NashRowStarCoverStatement'.{u} (EuclideanSpace ℝ (Fin n))) :
    Lem1527RegularStarStatement.{u, u} n := by
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK
    T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hconv ρ hρ
    Pinf Cρ domainsρ Pρ C1 hC1 hC1t hconv1 hI hIn hcompat x hx hxT
  have hfullP : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  have heq : Pinf.times = Iinf := Pinf.subset.antisymm hfullP
  have hIinf : Iinf.OrdConnected := heq ▸ hiInf
  have hleftI : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t := heq ▸ hleftInf
  have hTI : IsGreatest Iinf T := heq ▸ hTInf
  obtain ⟨_tm, _hsub, hS, hiff⟩ := original_terminal_support_setting
    (D := fun k => (D (ρ k)).carrier) (g := fun k => (S (ρ k)).base.metric)
    (K := fun k => K (ρ k)) (fun k => hi (ρ k)) (fun k => hleft (ρ k)) (fun k => hf (ρ k))
    (fun k => hK (ρ k)) (fun k => hT (ρ k)) (fun k => p (ρ k)) Pinf hfullP hIinf hleftI hHInf
    hTI hpoint C1 hconv1
  set C' := C1.insertPoint T subset_rfl hTI.1 _tm _hsub with hC'
  have hS' : Setting Pρ C' {T} (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by
    rw [finrank_euclideanSpace_fin]
    exact hS
  obtain ⟨τ₁, Y₁, hτ₁, -, hunif⟩ := lem1527UniformNoncollapsing
    (D := fun k => (D k).carrier) (g := fun k => (S k).base.metric) hi hleft hf hK hT hτ₀ p
    hanchor hN
  let row : ∀ k, NashSupportRow'.{u} (EuclideanSpace ℝ (Fin n)) τ₁ Y₁ (Pρ (some k)) :=
    fun k =>
    { M := M (ρ k)
      D := (D (ρ k)).carrier
      ordConnected := hi (ρ k)
      metric := (S (ρ k)).base.metric
      isRicciFlowOn := hf (ρ k)
      kernel := K (ρ k)
      isKernel := hK (ρ k)
      top := T
      isGreatest := hT (ρ k)
      pole := p (ρ k)
      ambient_subset := subset_rfl
      noncollapsed_mem := (hunif (ρ k)).1
      noncollapsed := (hunif (ρ k)).2
      point := fun z => z.point.val
      realize := ⟨(MetricFlowPair.restrict_self_of_times_eq _ rfl).symm, fun z z' h => by
        have hz := NashSupportRow'.point_spec_self (sources (ρ k)) rfl z z' h
        subst hz
        rfl⟩ }
  have hsm := mem_smoothSet_of_nashTransferCore' (nashTransferCore'_of_rowStarCover_sweep hstar)
    Pρ C' {T} hS' hIn hτ₁ row ⟨T, fun _ => le_rfl⟩ x hx ⟨T, hTI.1, hxT⟩
  obtain ⟨w⟩ := hsm
  exact ⟨{ w with converges := (hiff _ _ (hTInf.2 x.time.2)).mp w.converges }⟩

/-- **ConeALE box #1′ with `hpole` over the primed `𝒮*` cover.** `bamStruct_thm_2_16'_of_sweep''`
(J128) with the binder `hstarPole` (`Lem1527RegularStarStatement`) discharged by
`lem1527RegularStar_of_starCover` from `hstar`; all other binders unchanged. -/
theorem bamStruct_thm_2_16'_of_sweep'''
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hG : Box216BridgeGlobalChartStatement) (hM : Box216BridgeStaticModelStatement)
    (hR : Box216BridgeRegularStarStatement)
    (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' :=
  bamStruct_thm_2_16'_of_sweep'' hA hDevWA hstar hvol
    (fun n _ => lem1527RegularStar_of_starCover (hstar n)) hEnergy hFinBridge h1560S
    h1560X hG hM hR hFinStar h222' h229b h229d hMink hRem hExt h246

end RicciFlow.Bamler.Structure
