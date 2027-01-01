/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSlicePointKernelChildrenProof
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology

/-! # Child (b) of `RowSlicePointKernelLimitStatementGen'`: uniqueness of kernel limits

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.7, Definition 6.10 (kernel form),
Theorem 6.15(a), and the identification of the limit in `Thm_conv_parab_nbhd` (l.6202);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742–5856). Child (a), `LimitPointRegularGen'`, is a step the paper does not state; it stays
open here.

* `ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some`: two within-`C` limits of the
  same conjugate heat flows agree, if every limit time has a nontrivial later compact interval
  of ambient limit times. At almost every time of that interval both embedded limits are
  `W₁`-limits of one sequence; the embeddings are isometric closed embeddings; reproduction
  carries the equality back.
* `kernelConvergenceGen'_holds`: child (b), `KernelConvergenceGen'`, with no hypotheses.
* `rowSlicePointKernelLimitGen'_of_limitPointRegular`: the frozen
  `RowSlicePointKernelLimitStatementGen'` from child (a) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v uE

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Equality of two embedded limits at one time.** If the embedded probabilities of one
sequence of conjugate heat flows at a time `t` tend in `W₁` to the embedded probabilities of
both `μ none` and `ν none`, these agree at `t`. -/
theorem probability_eq_of_wassersteinOnePrimal_limits {C : Correspondence.{u, v} F A}
    (hsep : ∀ s, TopologicalSpace.SeparableSpace (C.Space s))
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ ν : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow}
    (hsome : ∀ n, μ (some n) = ν (some n)) {m : ℕ → ℕ} {t : ℝ} (h₀ : t ∈ S none)
    (hev : ∀ᶠ k in atTop, t ∈ S (some (m k)) ∧ t ∈ C.commonTimes (some (m k)) none)
    (hμW : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ (hn : t ∈ S (some (m k)))
      (h₀ : t ∈ S none) (hc : t ∈ C.commonTimes (some (m k)) none),
        wassersteinOnePrimal
          (((μ (some (m k))).probability ⟨t, hn⟩).map (C.embedding (some (m k)) ⟨t, hc.1⟩))
          (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ ε)
    (hνW : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ (hn : t ∈ S (some (m k)))
      (h₀ : t ∈ S none) (hc : t ∈ C.commonTimes (some (m k)) none),
        wassersteinOnePrimal
          (((ν (some (m k))).probability ⟨t, hn⟩).map (C.embedding (some (m k)) ⟨t, hc.1⟩))
          (((ν none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ ε) :
    (μ none).probability ⟨t, h₀⟩ = (ν none).probability ⟨t, h₀⟩ := by
  classical
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hc₀ : t ∈ C.times none := hk₀.2.2
  have _ := hsep ⟨t, C.subset_ambient none hc₀⟩
  have _ := UniformSpace.secondCountable_of_separable (C.Space ⟨t, C.subset_ambient none hc₀⟩)
  let e := C.embedding none ⟨t, hc₀⟩
  let α := ((μ none).probability ⟨t, h₀⟩).map e
  let β := ((ν none).probability ⟨t, h₀⟩).map e
  let ξ : ℕ → ProbabilityMeasure (C.Space ⟨t, C.subset_ambient none hc₀⟩) := fun k =>
    if hk : t ∈ S (some (m k)) ∧ t ∈ C.commonTimes (some (m k)) none then
      ((μ (some (m k))).probability ⟨t, hk.1⟩).map (C.embedding (some (m k)) ⟨t, hk.2.1⟩)
    else α
  have hα : Tendsto ξ atTop (𝓝 α) := by
    refine tendsto_of_wassersteinOnePrimal_tendsto_zero (ENNReal.tendsto_nhds_zero.2 ?_)
    intro ε hε
    filter_upwards [hev, hμW ε hε] with k hk hW
    simp only [ξ, hk]
    exact hW hk.1 h₀ hk.2
  have hβ : Tendsto ξ atTop (𝓝 β) := by
    refine tendsto_of_wassersteinOnePrimal_tendsto_zero (ENNReal.tendsto_nhds_zero.2 ?_)
    intro ε hε
    filter_upwards [hev, hνW ε hε] with k hk hW
    simp only [ξ, hk]
    have h' := hW hk.1 h₀ hk.2
    rw [← hsome] at h'
    exact h'
  have hαβ : α = β := tendsto_nhds_unique hα hβ
  have hE : MeasurableEmbedding e :=
    (C.isClosedEmbedding_embedding none ⟨t, hc₀⟩).measurableEmbedding
  apply toMeasure_injective
  have h2 : Measure.map e ((μ none).probability ⟨t, h₀⟩).toMeasure =
      Measure.map e ((ν none).probability ⟨t, h₀⟩).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hαβ
  exact (hE.comap_map _).symm.trans ((congrArg (Measure.comap e) h2).trans (hE.comap_map _))

/-- **Within-`C` limits of conjugate heat flows are unique.** Two families that agree at every
source index and converge within `C` on compact intervals have equal limits, provided every
limit time `s` lies below a nontrivial compact interval of limit times inside the ambient
times. -/
theorem ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
    {C : Correspondence.{u, v} F A}
    (hsep : ∀ s, TopologicalSpace.SeparableSpace (C.Space s))
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ ν : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts S hS μ J)
    (hν : C.ConjugateFlowConvergesWithinOnCompacts S hS ν J)
    (hsome : ∀ n, μ (some n) = ν (some n))
    (hlater : ∀ s ∈ S none, ∃ a b : ℝ, s ≤ a ∧ a < b ∧ Icc a b ⊆ S none ∩ A) :
    μ none = ν none := by
  apply ConjugateHeatFlow.ext
  intro s
  obtain ⟨a, b, hsa, hab, habS⟩ := hlater s s.2
  have hIcc : Icc a b ⊆ S none := fun x hx => (habS hx).1
  obtain ⟨κ, hκ, N, hN, hgμ⟩ := (hμ a b hIcc).exists_subsequence_ae_strict strictMono_id
  obtain ⟨κ₂, hκ₂, N₂, hN₂, hgν⟩ := (hν a b hIcc).exists_subsequence_ae_strict hκ
  have hpos : volume (Icc a b \ (N ∪ N₂)) ≠ 0 := by
    rw [measure_sdiff_null (measure_union_null hN hN₂), Real.volume_Icc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨t, htI, htN⟩ := nonempty_of_measure_ne_zero hpos
  have ht₀ : t ∈ S none := hIcc htI
  have ht₁ : t ∈ (S none ∩ (A ∩ Icc a b)) \ N :=
    ⟨⟨ht₀, (habS htI).2, htI⟩, fun h => htN (Or.inl h)⟩
  have ht₂ : t ∈ (S none ∩ (A ∩ Icc a b)) \ N₂ :=
    ⟨⟨ht₀, (habS htI).2, htI⟩, fun h => htN (Or.inr h)⟩
  obtain ⟨-, hWμ⟩ := hgμ t ht₁
  obtain ⟨hevν, hWν⟩ := hgν t ht₂
  have heq : (μ none).probability ⟨t, ht₀⟩ = (ν none).probability ⟨t, ht₀⟩ :=
    probability_eq_of_wassersteinOnePrimal_limits (C := C.restrictTime inter_subset_left)
      (fun r => hsep _) hsome (m := fun k => κ (κ₂ k)) ht₀ hevν
      (fun ε hε => hκ₂.tendsto_atTop.eventually (hWμ ε hε)) hWν
  have hst : s ≤ (⟨t, ht₀⟩ : S none) := by
    change (s : ℝ) ≤ t
    exact hsa.trans htI.1
  apply toMeasure_injective
  rw [(μ none).reproduction s ⟨t, ht₀⟩ hst, (ν none).reproduction s ⟨t, ht₀⟩ hst, heq]

end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure

open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlowPair DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (b) holds.** The time of the limit point is `-a` (the row times converge to it);
the kernels of the points converge within `C` to the kernel of `p` (Definition 6.10, kernel
form) and to `μ`, so the two agree (`eq_none_of_eq_some`): every time `s < -a` lies below the
interval `[s, (s - a)/2]` of limit times. -/
theorem kernelConvergenceGen'_holds {n k Δ : ℕ} : KernelConvergenceGen'.{u} E n k Δ := by
  intro hdim hn _ A X δ y hrows htime _ φ hφ R hR _ _ _ C _ hCs _ t _ a ha hlim σ hσ xs hxt
    ha' μ hμ p hpc
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc
  have ht : Tendsto t atTop (𝓝 (-a)) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ))).sub hlim
    simp only [htime, zero_sub, neg_neg] at h
    exact h
  have hT' : Tendsto (fun m => ((xs m).time : ℝ)) atTop (𝓝 (-a)) := by
    simp only [hxt]
    exact ht.comp (hφ.comp hσ).tendsto_atTop
  have hpt : ((p.time : ℝ)) = -a := tendsto_nhds_unique hT hT'
  obtain ⟨⟨pt, hpt'⟩, pp⟩ := p
  dsimp only at hpt
  subst hpt
  refine ⟨pp, ?_⟩
  have hν := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := rowSlabFamily X hrows.hasRegularKernelSlab φ R) (C := C)
    (f := Option.map σ) (g := Option.map σ) rfl
    (S' := fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R (o.map σ)).times ∩
      Iio (o.elim (-a) fun m => ((xs m).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ pp inter_subset_left
          fun _ hs => hs.2.le
      | some m => MetricFlow.kernelFlowFrom _ (xs m).time (xs m).point inter_subset_left
          fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hker
  refine MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
    (C := C.reindex (Option.map σ)) (fun s => hCs s) hμ hν (fun _ => rfl) ?_
  rintro s ⟨hsR, hsa⟩
  have hsa' : s < -a := hsa
  refine ⟨s, (s + -a) / 2, le_rfl, by linarith, fun r hr => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change r ∈ R.times
    rw [hR]
    exact mem_Iic.2 (by linarith [hr.2, ha.1])
  · change r < -a
    linarith [hr.2]
  · exact mem_Iic.2 (by linarith [hr.2, ha.1])

/-- **`RowSlicePointKernelLimitStatementGen'` from child (a) alone**: child (b) is
`kernelConvergenceGen'_holds`. -/
theorem rowSlicePointKernelLimitGen'_of_limitPointRegular {n k Δ : ℕ}
    (hA : LimitPointRegularGen'.{u} E n k Δ) :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ :=
  rowSlicePointKernelLimitGen'_of_children hA kernelConvergenceGen'_holds

end RicciFlow.Bamler.Structure
