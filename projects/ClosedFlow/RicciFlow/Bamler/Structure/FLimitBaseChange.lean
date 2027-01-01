/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit
import RicciFlow.MeasureTheory.Measure.ConullRightLimitClosure

/-! # Change of basepoint and uniqueness of `𝔽`-limits (generic)

Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`:
`Thm_change_basepoints` (Theorem 6.40, l.3925–3949, case (ii) l.3938, proof l.3951–),
`Lem_mu_T_conv_mf_conv` (l.3821), `Prop_supp_XX` (l.1194–1200),
`Thm_extend_isometry` (Theorem 4.17, l.2470). Journal numbering in the repository: Theorem 6.18
(change of basepoint), Lemma 6.4 (uniqueness of limits), Theorem 4.17 (extension).

Two shared generic statements, both PROVED here:

* (BP) `FLimitChangeBasepointStatement`, proved by `fLimitChangeBasepoint`: the change of
  basepoint theorem with `J = ∅` WITHIN THE GIVEN correspondence `C` (truncated to the open
  pasts of the basepoints), for converging points `xᵢ → x∞` with varying times.
* (G₀) `FLimitUniqueIsometryStatement`, proved by `fLimitUniqueIsometry`: two `𝔽`-limits of the
  same pairs, within possibly different correspondences, future continuous and
  H-concentrated, are flow isometric over every open window of the limit domain.

The engine for (G₀) is `exists_flowIsometry_restrict_open`: a flow isometry over a conull subset
of an open window extends to the whole window (Theorem 4.17 with full support,
`sliceSupport_eq_univ`, and right density of conull sets in open sets).

The re-pointed pair `MetricFlowPair.repointed` restricts a pair to the open past of a point and
replaces the distinguished flow by the conjugate kernel of the point. Its full support is
`Prop_supp_XX` in the form `sliceSupport_eq_kernel_support` plus `sliceSupport_eq_univ`, so no
support restriction (`ofConjugateHeatFlowSupport`) is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v w

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-! ## The re-pointed pair -/

section Repointed
variable {I : Set ℝ}

/-- **The re-pointed pair** `(𝒳_{< T}, ν_{x})`: the pair restricted to the actual times before
`T`, with the backward conjugate kernel of `x ∈ 𝒳_T` as its distinguished flow. The ambient set is
`I ∩ (-∞, T)`. Full support of `ν_{x;t}`, `t < T`, is `Prop_supp_XX`. -/
def repointed (P : MetricFlowPair.{u} I) (T : P.times) (x : P.flow.Slice T) :
    MetricFlowPair.{u} (I ∩ Iio (T : ℝ)) where
  times := P.times ∩ Iio (T : ℝ)
  subset := inter_subset_inter P.subset subset_rfl
  null_compl :=
    measure_mono_null (fun t (ht : t ∈ (I ∩ Iio (T : ℝ)) \ (P.times ∩ Iio (T : ℝ))) =>
      (⟨ht.1.1, fun h => ht.2 ⟨h, ht.1.2⟩⟩ : t ∈ I \ P.times)) P.null_compl
  flow := P.flow.restrict inter_subset_left
  conjugate := P.flow.kernelFlowFrom T x inter_subset_left fun _ hs => hs.2.le
  fullSupport t := by
    change (P.flow.kernel ⟨t, t.2.1⟩ T _ x).support = univ
    rw [← MetricFlow.sliceSupport_eq_kernel_support P.flow ⟨t, t.2.1⟩ T t.2.2 x]
    exact P.sliceSupport_eq_univ _

@[simp] theorem repointed_times (P : MetricFlowPair.{u} I) (T : P.times) (x : P.flow.Slice T) :
    (P.repointed T x).times = P.times ∩ Iio (T : ℝ) := rfl

end Repointed

/-! ## (BP) Change of basepoint within the given correspondence -/

/-- **(BP) Change of basepoint, `J = ∅`, within the given correspondence** (Bamler II
`Thm_change_basepoints`, Theorem 6.40 (ii), l.3925–3949; journal Theorem 6.18 (ii)). Let pairs
`P o` over an interval limit domain converge within `C` on compact time-intervals, the limit
flow being H-concentrated, and let points `x o ∈ 𝒳^o_{T o}` converge within `C` (journal
Definition 6.10, `PointConvergesWithin`; the times `T o` may vary). Suppose the limit has an
interval `(s, T∞)` of actual times. Then the re-pointed pairs `(𝒳^o_{< T o}, ν_{x o})`
(`repointed`) converge on compact time-intervals within the SAME correspondence `C`, truncated
to the open pasts `(P o).times ∩ (-∞, T o)` over the ambient set `A ∩ (P none).times ∩ (-∞, T∞)`
(`Correspondence.truncate`: same ambient slices and embeddings), to `(𝒳^∞_{< T∞}, ν_{x∞})`.

*Route (proved).* Case (ii) of Theorem 6.40 holds since `J = ∅`. The kernel flows of the points
converge on the compact intervals of the hull `(P none).times ∩ (-∞, T∞)` (the kernel form of
Definition 6.10, `pointConvergesWithin_iff`), so the hull form of Theorem 6.18 (ii)
(`ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate_of_hull`, which uses
`Lem_mu_T_conv_mf_conv` and time-wise selection) gives the within-distance limit on every window;
the moment condition is the H-centre bound; varying times only enter the eventual window
inclusion, through `T (some n) → T∞`. The new pairs have full support by `Prop_supp_XX`.

*Refute verdict (adversarial).* Not vacuous: for a constant sequence of static flat pairs and a
constant point the conclusion is the trivial convergence. The open pasts exclude the basepoint
slices, where the kernels are Dirac masses and the pairs could fail full support; the interval
hypothesis `(s, T∞) ⊆ (P none).times` is needed by the hull form (a limit with dense null holes
before `T∞` has no hull intervals) and holds for every limit with `R.times = Iic 0`. A version
with a compatibility clause (a canonical identification of the limits through row points) may be
added later if a consumer needs it; it is not implied by (G₀) alone. -/
def FLimitChangeBasepointStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) {H : ℝ≥0},
    (I none).OrdConnected → (P none).flow.IsHConcentrated H →
    ConvergesWithinOnCompacts P C ∅ →
    ∀ (T : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (T o)),
    C.PointConvergesWithin T x ∅ →
    (∃ s, s < (T none : ℝ) ∧ Ioo s (T none : ℝ) ⊆ (P none).times) →
    ConvergesWithinOnCompacts (I := fun o => I o ∩ Iio (T o : ℝ))
      (fun o => (P o).repointed (T o) (x o))
      (C.truncate (fun o => (P o).times ∩ Iio (T o : ℝ)) (fun _ => inter_subset_left)
        (inter_subset_left : A ∩ ((P none).times ∩ Iio (T none : ℝ)) ⊆ A)) ∅

/-- **(BP), proved.** See `FLimitChangeBasepointStatement`. -/
theorem ConvergesWithinOnCompacts.repointed {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}
    (h : ConvergesWithinOnCompacts P C ∅) (hI : (I none).OrdConnected)
    (hH : (P none).flow.IsHConcentrated H)
    (T : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (T o))
    (hpt : C.PointConvergesWithin T x ∅)
    (hleft : ∃ s, s < (T none : ℝ) ∧ Ioo s (T none : ℝ) ⊆ (P none).times) :
    ConvergesWithinOnCompacts (I := fun o => I o ∩ Iio (T o : ℝ))
      (fun o => (P o).repointed (T o) (x o))
      (C.truncate (fun o => (P o).times ∩ Iio (T o : ℝ)) (fun _ => inter_subset_left)
        (inter_subset_left : A ∩ ((P none).times ∩ Iio (T none : ℝ)) ⊆ A)) ∅ := by
  obtain ⟨s₀, hs₀, hs₀P⟩ := hleft
  let S : Option ℕ → Set ℝ := fun o => (P o).times ∩ Iio (T o : ℝ)
  have hS : ∀ o, S o ⊆ (P o).times := fun _ => inter_subset_left
  let μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow := fun o =>
    (P o).flow.kernelFlowFrom (T o) (x o) inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ ∅ (S none) :=
    ConjugateFlowConvergesWithinOnCompactsIn.congr_flows (K := S none) hpt.2
      fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hIoo : Ioo s₀ (T none : ℝ) ⊆ I none := fun t ht => (P none).subset (hs₀P ht)
  have hK : Ioo s₀ (T none : ℝ) ⊆ S none := fun t ht => ⟨hs₀P ht, ht.2⟩
  intro a b hab
  have hab₀ : Icc a b ⊆ I none := fun t ht => (hab ht).1
  obtain ⟨hA, hev, -⟩ := h a b hab₀
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null (fun t ht => ?_) (measure_union_null hA (P none).null_compl)
    by_cases htA : t ∈ A
    · exact Or.inr ⟨(hab ht.1).1, fun htP => ht.2 ⟨htA, htP, (hab ht.1).2⟩⟩
    · exact Or.inl ⟨ht.1, htA⟩
  · by_cases hab' : a ≤ b
    · have hb : b < (T none : ℝ) := (hab ⟨hab', le_rfl⟩).2
      filter_upwards [hev, hpt.1.eventually (lt_mem_nhds hb)] with n hn hbn
      exact ⟨fun t ht => ⟨hn.1 ht, lt_of_le_of_lt ht.2 hbn⟩,
        fun t ht => absurd ht.1 (notMem_empty t)⟩
    · exact Eventually.of_forall fun _ => ⟨fun t ht => absurd (ht.1.trans ht.2) hab',
        fun t ht => absurd ht.1 (notMem_empty t)⟩
  · have hlim := h.tendsto_fDistanceWithin_truncate_of_hull hI hS
      (fun _ _ hs _ ht' hst => ⟨hs, hst.trans_lt ht'.2⟩) hμ hs₀ hIoo hK
      subset_rfl (fun _ hs => mem_Iic.mpr (le_of_lt hs.2))
      (fun _ hs => absurd hs.1 (notMem_empty _))
      (fun s hs _ => by
        obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter hH ⟨s, hs.1⟩ (T none)
          hs.2.le (x none)
        refine ⟨z, ?_⟩
        rw [ProbabilityMeasure.wassersteinOnePrimal_comm]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz))
      hab₀
    simp only [empty_inter] at hlim ⊢
    exact hlim

/-- **(BP), proved** (`ConvergesWithinOnCompacts.repointed`). -/
theorem fLimitChangeBasepoint : FLimitChangeBasepointStatement.{u, v} := by
  intro I P A C H hI hH h T x hpt hleft
  exact ConvergesWithinOnCompacts.repointed h hI hH T x hpt hleft

/-! ## The extension engine over an open window -/

/-- **A flow isometry over a conull subset of an open window extends to the window**
(journal Theorem 4.17, `existsUnique_flowIsometryOver_of_futureContinuous`). Both pairs are
H-concentrated and future continuous at the times of the window; full support of every slice
is `sliceSupport_eq_univ`; every time of an open set is a right limit of any subset of full
measure in it. -/
theorem exists_flowIsometry_restrict_open {I₁ I₂ : Set ℝ} (P : MetricFlowPair.{u} I₁)
    (Q : MetricFlowPair.{u} I₂) {HP HQ : ℝ≥0} (hP : P.flow.IsHConcentrated HP)
    (hQ : Q.flow.IsHConcentrated HQ) {W S : Set ℝ} (hW : IsOpen W) (hWP : W ⊆ P.times)
    (hWQ : W ⊆ Q.times) (hSW : S ⊆ W) (hnull : volume (W \ S) = 0)
    (hcP : ∀ t (ht : t ∈ W), P.flow.IsFutureContinuousAt ⟨t, hWP ht⟩)
    (hcQ : ∀ t (ht : t ∈ W), Q.flow.IsFutureContinuousAt ⟨t, hWQ ht⟩)
    (f : MetricFlow.FlowIsometry (P.flow.restrict (hSW.trans hWP))
      (Q.flow.restrict (hSW.trans hWQ))) :
    Nonempty (MetricFlow.FlowIsometry (P.flow.restrict hWP) (Q.flow.restrict hWQ)) := by
  have hLR : W ⊆ rightLimitClosure S := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW t ht
    have hsub : Icc t (t + ε / 2) ⊆ W := by
      intro r hr
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact ordConnected_Icc.mem_rightLimitClosure_of_conull
      (measure_mono_null (sdiff_subset_sdiff_left hsub) hnull)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  obtain ⟨ψ, -, -⟩ := MetricFlow.existsUnique_flowIsometryOver_of_futureContinuous
    (P.flow.restrict (hSW.trans hWP)) P.flow Q.flow hP hQ hSW hWP hWQ hLR
    (MetricFlow.FlowIsometry.refl _) f (fun t _ => hcP t t.2) (fun t _ => hcQ t t.2)
    (fun t _ => P.sliceSupport_eq_univ _) (fun t _ => Q.sliceSupport_eq_univ _)
    (fun t ht => by
      obtain ⟨T, hTS, htT, -⟩ := mem_rightLimitClosure_iff.mp (hLR t.2) 1 one_pos
      exact ⟨⟨T, hTS⟩, lt_of_le_of_ne htT fun h => ht (h ▸ hTS), P.nonempty_slice _⟩)
  exact ⟨ψ⟩

/-! ## (G₀) Uniqueness of `𝔽`-limits over open windows -/

/-- **(G₀) Two `𝔽`-limits of the same pairs are flow isometric over every open window**
(journal Lemma 6.4 = `ConvergesWithinOnCompacts.isAEIsometricOn_withLimit`, upgraded by journal
Theorem 4.17 = Bamler II `Thm_extend_isometry`, l.2470). The same pairs `P (some n)` converge on
compact time-intervals with `J = ∅` to `P none` within `C₁` and to `Q` within `C₂` (possibly
different correspondences), over an interval limit domain `I none` on which both limits are
defined at every time. If both limits are H-concentrated and future continuous, then for every
open `W ⊆ I none` there is a flow isometry between the restrictions of the two limit flows to
`W`. No compatibility with the correspondences is asserted.

*Route (proved, `fLimitUniqueIsometry`).* Lemma 6.4 gives an almost-always isometry with conull
common times `S₀`; it restricts to `W ∩ S₀`, which is conull in `W`;
`exists_flowIsometry_restrict_open` extends it to `W`.

*Refute verdict (adversarial).* Open windows exclude a greatest time, where final slices are not
unique (the doubled top slice, `PairFutureContinuousUniqueness.lean`). Not vacuous: two copies of
one limit. The isometry is not canonical: a rotation of a round limit composed with the identity
on the sequence side gives another isometry, so no compatibility clause with row points follows
from this statement. -/
def FLimitUniqueIsometryStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) (Q : MetricFlowPair.{u} (I none))
    {A₁ A₂ : Set ℝ} (C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁)
    (C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂) {H : ℝ≥0}
    (hP : (P none).times = I none) (hQ : Q.times = I none),
    (I none).OrdConnected → (P none).flow.IsHConcentrated H → Q.flow.IsHConcentrated H →
    (P none).flow.IsFutureContinuous → Q.flow.IsFutureContinuous →
    ConvergesWithinOnCompacts P C₁ ∅ → ConvergesWithinOnCompacts (withLimit P Q) C₂ ∅ →
    ∀ (W : Set ℝ) (hW : W ⊆ I none), IsOpen W →
    Nonempty (MetricFlow.FlowIsometry ((P none).flow.restrict (hW.trans hP.symm.subset))
        (Q.flow.restrict (hW.trans hQ.symm.subset)))

/-- **(G₀), proved.** -/
theorem fLimitUniqueIsometry : FLimitUniqueIsometryStatement.{u, v, w} := by
  intro I P Q A₁ A₂ C₁ C₂ H hP hQ hI hHP hHQ hcP hcQ h₁ h₂ W hW hWo
  obtain ⟨e, -⟩ := h₁.isAEIsometricOn_withLimit hI h₂
  have hWP : W ⊆ (P none).times := hW.trans hP.symm.subset
  have hSe : W ∩ e.times ⊆ e.times := inter_subset_right
  have hsub : W \ (W ∩ e.times) ⊆ (P none).times \ e.times :=
    fun t ht => ⟨hWP ht.1, fun he => ht.2 ⟨ht.1, he⟩⟩
  have hnull : volume (W \ (W ∩ e.times)) = 0 := measure_mono_null hsub e.null_left
  exact exists_flowIsometry_restrict_open (P none) Q hHP hHQ hWo hWP (hW.trans hQ.symm.subset)
    inter_subset_left hnull (fun _ _ => hcP _) (fun _ _ => hcQ _) (e.iso.restrict hSe)

end Bamler.MetricFlowPair
