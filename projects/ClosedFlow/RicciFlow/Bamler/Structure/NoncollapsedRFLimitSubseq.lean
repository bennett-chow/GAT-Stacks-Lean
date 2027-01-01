/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # Subsequences of the noncollapsed `𝔽`-limit setting

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3 (l.640–681): every strictly
increasing `κ : ℕ → ℕ` gives a setting `L.subseq κ hκ : NoncollapsedRFLimit n Y₀ τ₀ T∞` with the
same limit, rows `L.toSmoothSeq` along `κ`, and the correspondence `𝔉` reindexed along
`Option.map κ`. No claim of the paper is proved; this is infrastructure.

## Design

The family `pairFamily (S.comp κ) T∞ Q` of the subsequence and the reindexed family
`fun o => pairFamily S T∞ Q (o.map κ)` agree definitionally at `none` and at every `some i`, but
not for a variable `o` (their time domains are `o.elim …` and `(o.map κ).elim …`). So the
correspondence of the subsequence, `subseqCorrespondence`, is built by `match` on `o`; it is
heterogeneously equal to `L.C.reindex (Option.map κ)` (`subseq_C_heq`). Generic transport
lemmas along heterogeneously equal families (`smoothSet_heq_of_heq`, `Setting.of_heq`,
`ConvergesWithinOnCompacts.of_heq`) then move every statement between the two forms; the key
consumer form is `smoothSet_subseq`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped NNReal ENNReal Topology
universe u v w

/-! ## Generic transport along heterogeneously equal families -/

namespace Bamler.MetricFlow.Correspondence

/-- **Heterogeneous extensionality for correspondences**: correspondences of heterogeneously
equal families agree when their spaces, metrics, embedding times and embeddings agree. -/
theorem heq_of_heq {ι : Type w} {I₁ I₂ : ι → Set ℝ} {F₁ : ∀ i, MetricFlow.{u} (I₁ i)}
    {F₂ : ∀ i, MetricFlow.{u} (I₂ i)} {A : Set ℝ} {C₁ : Correspondence.{u, v} F₁ A}
    {C₂ : Correspondence.{u, v} F₂ A} (hI : I₁ = I₂) (hF : HEq F₁ F₂)
    (hSpace : C₁.Space = C₂.Space) (hmetric : HEq C₁.metric C₂.metric)
    (htimes : C₁.times = C₂.times) (hemb : HEq C₁.embedding C₂.embedding) : HEq C₁ C₂ := by
  subst hI
  obtain rfl := eq_of_heq hF
  cases C₁
  cases C₂
  dsimp only at hSpace htimes hmetric hemb
  subst hSpace htimes
  obtain rfl := eq_of_heq hmetric
  obtain rfl := eq_of_heq hemb
  rfl

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.SmoothConvergence

variable {I₁ I₂ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
  {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)} {A : Set ℝ}
  {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A}
  {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A}

/-- `R*` is invariant under heterogeneously equal families and correspondences. -/
theorem smoothSet_heq_of_heq (hI : I₁ = I₂) (hP : HEq P₁ P₂) (hC : HEq C₁ C₂) (J : Set ℝ)
    (hI₁ : ∀ o, (P₁ o).times.OrdConnected) (hIn₁ : ∀ o, (P₁ o).times.Nontrivial)
    (hc₁ : RegularPartsCompatible P₁) (hI₂ : ∀ o, (P₂ o).times.OrdConnected)
    (hIn₂ : ∀ o, (P₂ o).times.Nontrivial) (hc₂ : RegularPartsCompatible P₂) :
    HEq (smoothSet C₁ J hI₁ hIn₁ hc₁) (smoothSet C₂ J hI₂ hIn₂ hc₂) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

/-- The standing assumptions are invariant under heterogeneously equal families and
correspondences. -/
theorem Setting.of_heq (hI : I₁ = I₂) (hP : HEq P₁ P₂) (hC : HEq C₁ C₂) {J : Set ℝ}
    {H : ℝ≥0} (h : Setting P₂ C₂ J H) : Setting P₁ C₁ J H := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  exact h

end Bamler.MetricFlow.SmoothConvergence

namespace Bamler.MetricFlowPair

variable {I₁ I₂ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
  {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)} {A : Set ℝ}
  {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A}
  {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A}

/-- Convergence on compact time-intervals is invariant under heterogeneously equal families
and correspondences. -/
theorem ConvergesWithinOnCompacts.of_heq (hI : I₁ = I₂) (hP : HEq P₁ P₂) (hC : HEq C₁ C₂)
    {J : Set ℝ} (h : ConvergesWithinOnCompacts P₂ C₂ J) : ConvergesWithinOnCompacts P₁ C₁ J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  exact h

end Bamler.MetricFlowPair

namespace RicciFlow.Bamler.Structure

/-! ## Rows along a subsequence -/

namespace SmoothSeq

variable {n : ℕ} [NeZero n]

/-- **The rows along `κ`**: the `i`-th row is the `κ i`-th row of `S`. -/
def comp (S : SmoothSeq n) (κ : ℕ → ℕ) : SmoothSeq n where
  M i := S.M (κ i)
  topology i := S.topology (κ i)
  charted i := S.charted (κ i)
  smooth i := S.smooth (κ i)
  t2 i := S.t2 (κ i)
  compact i := S.compact (κ i)
  connected i := S.connected (κ i)
  T i := S.T (κ i)
  T_pos i := S.T_pos (κ i)
  g i := S.g (κ i)
  isRicciFlowOn i := S.isRicciFlowOn (κ i)
  K i := S.K (κ i)
  isKernel i := S.isKernel (κ i)
  μ i := S.μ (κ i)
  variance_tendsto i := S.variance_tendsto (κ i)

variable (S : SmoothSeq n) (κ : ℕ → ℕ)

@[simp] theorem comp_T (i : ℕ) : (S.comp κ).T i = S.T (κ i) := rfl

theorem comp_pair (i : ℕ) : (S.comp κ).pair i = S.pair (κ i) := rfl

theorem comp_rowNash (i : ℕ) (τ : ℝ) : (S.comp κ).rowNash i τ = S.rowNash (κ i) τ := rfl

end SmoothSeq

variable {n : ℕ} [NeZero n]

/-- The ambient time domains of the family along `κ` are those of the reindexed family. -/
theorem pairFamily_comp_index_eq (S : SmoothSeq n) (κ : ℕ → ℕ) (Tinf : ℝ≥0∞) :
    (fun o : Option ℕ => o.elim (limitTimes Tinf) fun i => limitTimes ((S.comp κ).T i)) =
      fun o : Option ℕ => (o.map κ).elim (limitTimes Tinf) fun i => limitTimes (S.T i) := by
  funext o
  cases o <;> rfl

/-- **The family along `κ` is the reindexed family** (heterogeneously: the time domains are
equal, `pairFamily_comp_index_eq`, but not definitionally for a variable `o`). -/
theorem pairFamily_comp_heq (S : SmoothSeq n) (κ : ℕ → ℕ) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf)) :
    HEq (pairFamily (S.comp κ) Tinf Q) fun o : Option ℕ => pairFamily S Tinf Q (o.map κ) := by
  refine Function.hfunext rfl fun o o' h => ?_
  obtain rfl := eq_of_heq h
  cases o <;> rfl

/-- Pointwise form of `pairFamily_comp_heq`. -/
theorem pairFamily_comp_heq_apply (S : SmoothSeq n) (κ : ℕ → ℕ) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf)) (o : Option ℕ) :
    HEq (pairFamily (S.comp κ) Tinf Q o) (pairFamily S Tinf Q (o.map κ)) := by
  cases o <;> rfl

/-- The actual time domains of the family along `κ` are those of the reindexed family. -/
theorem pairFamily_comp_times_eq (S : SmoothSeq n) (κ : ℕ → ℕ) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf)) :
    (fun o => (pairFamily (S.comp κ) Tinf Q o).times) =
      fun o : Option ℕ => (pairFamily S Tinf Q (o.map κ)).times := by
  funext o
  cases o <;> rfl

/-- The flows of the family along `κ` are those of the reindexed family. -/
theorem pairFamily_comp_flow_heq (S : SmoothSeq n) (κ : ℕ → ℕ) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf)) :
    HEq (fun o => (pairFamily (S.comp κ) Tinf Q o).flow)
      fun o : Option ℕ => (pairFamily S Tinf Q (o.map κ)).flow := by
  refine Function.hfunext rfl fun o o' h => ?_
  obtain rfl := eq_of_heq h
  cases o <;> rfl

/-! ## The correspondence along a subsequence -/

/-- **The correspondence `𝔉` along `κ`**, for the family along `κ`: the ambient slices of `𝔉`,
and at the index `o` the times and embedding of `𝔉` at `o.map κ` (by `match`, since the two
families agree only casewise). It is `C.reindex (Option.map κ)` up to `HEq`
(`subseqCorrespondence_heq`). -/
def subseqCorrespondence (S : SmoothSeq n) (Tinf : ℝ≥0∞) (Q : MetricFlowPair.{0} (limitTimes Tinf))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (pairFamily S Tinf Q o).flow)
      (limitTimes Tinf)) (κ : ℕ → ℕ) :
    MetricFlow.Correspondence.{0, 0} (fun o => (pairFamily (S.comp κ) Tinf Q o).flow)
      (limitTimes Tinf) where
  Space := C.Space
  metric := C.metric
  times o := C.times (o.map κ)
  subset_domain o := by cases o <;> exact C.subset_domain _
  subset_ambient o := C.subset_ambient (o.map κ)
  embedding o := match o with
    | none => C.embedding none
    | some i => C.embedding (some (κ i))
  isometry_embedding o := by cases o <;> exact C.isometry_embedding _

/-- **The correspondence along `κ` is `C.reindex (Option.map κ)`**, heterogeneously. -/
theorem subseqCorrespondence_heq (S : SmoothSeq n) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (pairFamily S Tinf Q o).flow)
      (limitTimes Tinf)) (κ : ℕ → ℕ) :
    HEq (subseqCorrespondence S Tinf Q C κ) (C.reindex (Option.map κ)) := by
  refine MetricFlow.Correspondence.heq_of_heq (pairFamily_comp_times_eq S κ Tinf Q)
    (pairFamily_comp_flow_heq S κ Tinf Q) rfl HEq.rfl rfl ?_
  refine Function.hfunext rfl fun o o' h => ?_
  obtain rfl := eq_of_heq h
  cases o <;> rfl

/-! ## The setting along a subsequence -/

namespace NoncollapsedRFLimit

variable {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The noncollapsed `𝔽`-limit setting along a strictly increasing `κ`**: the same limit,
`T∞`, `Y₀`, `τ₀` and `J`, the rows `L.toSmoothSeq` along `κ`, and the correspondence
`L.C.reindex (Option.map κ)` (as `subseqCorrespondence`). -/
def subseq (κ : ℕ → ℕ) (hκ : StrictMono κ) : NoncollapsedRFLimit n Y₀ τ₀ Tinf where
  toSmoothSeq := L.toSmoothSeq.comp κ
  Tinf_pos := L.Tinf_pos
  T_tendsto := L.T_tendsto.comp hκ.tendsto_atTop
  limit := L.limit
  fullyDefined := L.fullyDefined
  futureContinuous := L.futureContinuous
  hConcentrated := L.hConcentrated
  C := subseqCorrespondence L.toSmoothSeq Tinf L.limit L.C κ
  J := L.J
  converges := ConvergesWithinOnCompacts.of_heq (pairFamily_comp_index_eq L.toSmoothSeq κ Tinf)
    (pairFamily_comp_heq L.toSmoothSeq κ Tinf L.limit)
    (subseqCorrespondence_heq L.toSmoothSeq Tinf L.limit L.C κ)
    (L.converges.comp_strictMono hκ)
  τ₀_pos := L.τ₀_pos
  τ₀_lt i := L.τ₀_lt (κ i)
  noncollapsed i := L.noncollapsed (κ i)

variable (κ : ℕ → ℕ) (hκ : StrictMono κ)

@[simp] theorem subseq_toSmoothSeq : (L.subseq κ hκ).toSmoothSeq = L.toSmoothSeq.comp κ := rfl

@[simp] theorem subseq_limit : (L.subseq κ hκ).limit = L.limit := rfl

@[simp] theorem subseq_J : (L.subseq κ hκ).J = L.J := rfl

theorem subseq_C : (L.subseq κ hκ).C = subseqCorrespondence L.toSmoothSeq Tinf L.limit L.C κ :=
  rfl

theorem subseq_flow : (L.subseq κ hκ).flow = L.flow := rfl

theorem subseq_regularPart : (L.subseq κ hκ).flow.regularPart = L.flow.regularPart := rfl

theorem subseq_regSpacetime : (L.subseq κ hκ).regSpacetime = L.regSpacetime := rfl

theorem subseq_nash : (L.subseq κ hκ).nash = L.nash := rfl

theorem subseq_limitNash : (L.subseq κ hκ).limitNash = L.limitNash := rfl

theorem subseq_T (i : ℕ) : (L.subseq κ hκ).toSmoothSeq.T i = L.toSmoothSeq.T (κ i) := rfl

theorem subseq_rowNash (i : ℕ) (τ : ℝ) :
    (L.subseq κ hκ).toSmoothSeq.rowNash i τ = L.toSmoothSeq.rowNash (κ i) τ := rfl

/-- The limit entry of the family along `κ` is the limit. -/
theorem pairFamily_subseq_none :
    pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit none =
      pairFamily L.toSmoothSeq Tinf L.limit ((none : Option ℕ).map κ) := rfl

/-- The `i`-th row of the family along `κ` is the `κ i`-th row. -/
theorem pairFamily_subseq_some (i : ℕ) :
    pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit (some i) =
      pairFamily L.toSmoothSeq Tinf L.limit ((some i).map κ) := rfl

/-- **The family along `κ` is the reindexed family**, heterogeneously for a variable `o`
(the time domains differ syntactically; `pairFamily_comp_index_eq`). -/
theorem pairFamily_subseq (o : Option ℕ) :
    HEq (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit o)
      (pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) :=
  pairFamily_comp_heq_apply L.toSmoothSeq κ Tinf L.limit o

/-- **The correspondence along `κ` is `L.C.reindex (Option.map κ)`**, heterogeneously. -/
theorem subseq_C_heq : HEq (L.subseq κ hκ).C (L.C.reindex (Option.map κ)) :=
  subseqCorrespondence_heq L.toSmoothSeq Tinf L.limit L.C κ

/-- **`R*` of the subsequence is `R*` of the reindexed family** (the form of
`NoncollapsedRFLimitStarCover.lean`), for any retained set `W` and any interval, nontriviality
and compatibility proofs on either side. -/
theorem smoothSet_subseq (W : Set ℝ)
    (hI₁ : ∀ o, (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit o).times.OrdConnected)
    (hIn₁ : ∀ o, (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (hc₁ : RegularPartsCompatible (pairFamily (L.subseq κ hκ).toSmoothSeq Tinf L.limit))
    (hI₂ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)).times.OrdConnected)
    (hIn₂ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)).times.Nontrivial)
    (hc₂ : RegularPartsCompatible fun o : Option ℕ =>
      pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) :
    smoothSet (L.subseq κ hκ).C W hI₁ hIn₁ hc₁ =
      smoothSet (P := fun o : Option ℕ => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
        (L.C.reindex (Option.map κ)) W hI₂ hIn₂ hc₂ :=
  eq_of_heq (smoothSet_heq_of_heq (pairFamily_comp_index_eq L.toSmoothSeq κ Tinf)
    (pairFamily_comp_heq L.toSmoothSeq κ Tinf L.limit) (L.subseq_C_heq κ hκ) W
    hI₁ hIn₁ hc₁ hI₂ hIn₂ hc₂)

include hκ in
/-- **The standing assumptions of the subsequence** in the reindexed form: the setting of the
original sequence along `κ`, for every `W ⊆ L.J`. -/
theorem toSetting_subseq {W : Set ℝ} (hW : W ⊆ L.J) :
    Setting (fun o : Option ℕ => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
      (L.C.reindex (Option.map κ)) W (bamlerHn n) :=
  Setting.of_heq (pairFamily_comp_index_eq L.toSmoothSeq κ Tinf).symm
    (pairFamily_comp_heq L.toSmoothSeq κ Tinf L.limit).symm (L.subseq_C_heq κ hκ).symm
    ((L.subseq κ hκ).toSetting hW)

/-- `R*` of the subsequence, with the proofs from its own setting, is `R*` of the reindexed
family with the reindexed proofs of the original setting (the exact binder form of
`NoncollapsedRFLimitSubseqStarCoverStatement`). -/
theorem smoothSet_subseq_toSetting
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial) :
    smoothSet (L.subseq κ hκ).C ∅ ((L.subseq κ hκ).toSetting (empty_subset _)).ordConnected_times
        (L.subseq κ hκ).pairs_nontrivial
        ((L.subseq κ hκ).toSetting (empty_subset _)).regularPartsCompatible' =
      smoothSet (P := fun o : Option ℕ => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
        (L.C.reindex (Option.map κ)) ∅
        (fun o : Option ℕ => hS.ordConnected_times (o.map κ)) (fun o : Option ℕ => hIn (o.map κ))
        (fun o : Option ℕ => hS.regularPartsCompatible' (o.map κ)) :=
  L.smoothSet_subseq κ hκ ∅ _ _ _ _ _ _

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
