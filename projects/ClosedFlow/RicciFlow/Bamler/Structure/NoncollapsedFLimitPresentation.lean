/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.PairVaryingIncreasingLimit
import RicciFlow.Bamler.Entropy.Nash

/-! # The general noncollapsed `𝔽`-limit presentation (skeleton node D01)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`:
- the setting of Subsection 2.1 (l.465–483): pointed Ricci flows
  `(M_i, (g_{i,t})_{t ∈ (-T_i, 0]}, (x_i, 0))` on compact `n`-manifolds, `T_i → T_∞ ∈ (0, ∞]`,
  `𝔽`-converging within a correspondence `𝔉` to a future continuous, `H_n`-concentrated metric
  flow pair `(𝒳, (ν_{x_∞;t}))` of full support over `(-T_∞, 0]`, under the noncollapsing
  bound `𝒩_{x_i,0}(τ_0) ≥ -Y_0` (eq. `eq_intro_non_collapsing`, l.479);
- the restatement of this setting in Subsection 15.1 (`subsec_setup_limit`, l.4471–4568), with
  the unlabelled Lemma "`𝒳` is intrinsic" (l.4504–4510), the decomposition `𝒳 = R* ⊔ S*`
  (`eq_reg_sing_dec_star`, l.4545) and the diffeomorphisms `ψ_i : U_i → V_i` describing the
  smooth convergence on `R*` (l.4552–4561, from Bamler II, Theorem 9.31 in the arXiv numbering
  cited by Bamler III, journal Theorem 9.21);
- Theorem 2.5 (`Thm_R_RR_star_intro`, l.534–537): the convergence is smooth on all of `R`,
  `R* = R`; in Section 15 this is Corollary `Cor_RRstar_RR` (l.5264).

## Design

* **General dimension.** The rows are modelled on a finite-dimensional inner product space `E`
  (`𝓘(ℝ, E)`, as in `ClosedUnitRicciSource`), and `n = finrank ℝ E`. Bamler III states the
  setting for every `n`; the four-dimensional consumers specialise by `finrank ℝ E = 4`.
* **Rows** (`ClosedPointedRicciSequence`): closed connected manifolds, left-open
  order-connected time domains with common greatest time `T` (the basepoint time), Ricci flows,
  their full evolving heat kernels, and poles. Their metric-flow pairs are the support pairs of
  the conjugate heat kernels at the poles (`ClosedPointedRicciSequence.pair`), exactly as in
  `exists_original_singleton_terminal_setting`.
* **The `𝔽`-limit** (`NoncollapsedFLimit`): a subsequence, the limit times
  `(-T_∞, T]` written intrinsically as `{t ≤ T | ∃ s < t, s ∈ I_{φ(k)} eventually}`, a limit
  pair, future continuity, a singleton terminal slice and one correspondence satisfying the
  standing assumptions `SmoothConvergence.Setting` of Bamler II, Section 9.4, with time-wise
  set `{T}` (Bamler II requires time-wise convergence at `t_max`).
* **`R*` is named**: `NoncollapsedFLimit.regularStar` is `smoothSet`, Bamler II Definition 9.20.
  Its intrinsic Ricci flow spacetime structure is the one of the regular part
  (`IsHConcentrated.regularPartSpacetime`).
* **The presentation** (`NoncollapsedFLimitPresentation`) adds: the limit is intrinsic, `R* = R`
  below `T`, every regular chart meeting a time below `T` has dimension `n`, and the charts from
  `R*` into the rows in the project's atlas form of Bamler II Theorem 9.21 (hereditary along
  further subsequences, as in `thm921_atlas_of_setting_isOpen`).

## Children

`noncollapsedFLimitPresentation_of_children` closes the frozen
`NoncollapsedFLimitPresentationStatement` over four named children. The chart field is not a
child: it is `thm921_atlas_of_setting_isOpen`, applied to the setting of the limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The rows -/

/-- A sequence of pointed Ricci flows on closed connected manifolds modelled on `E`, over
left-open order-connected time domains with the common greatest time `time` (the time of the
poles), with their full evolving heat kernels. This is the sequence
`(M_i, (g_{i,t})_{t ∈ (-T_i, 0]}, (x_i, 0))` of Bamler III, Subsection 15.1, with `0` replaced
by `time`. -/
structure ClosedPointedRicciSequence (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- The manifolds `M_i`. -/
  M : ℕ → Type u
  /-- Their topologies. -/
  [topology : ∀ k, TopologicalSpace (M k)]
  /-- Their charts. -/
  [charted : ∀ k, ChartedSpace E (M k)]
  /-- They are smooth manifolds. -/
  [smooth : ∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)]
  /-- They are Hausdorff. -/
  [t2 : ∀ k, T2Space (M k)]
  /-- They are closed. -/
  [compact : ∀ k, CompactSpace (M k)]
  /-- They are connected. -/
  [connected : ∀ k, ConnectedSpace (M k)]
  /-- The time domains `I_i`. -/
  domain : ℕ → Set ℝ
  /-- The time domains are intervals. -/
  ordConnected : ∀ k, (domain k).OrdConnected
  /-- The time domains are left-open, as `(-T_i, 0]`. -/
  leftOpen : ∀ k, ∀ t ∈ domain k, ∃ s ∈ domain k, s < t
  /-- The common final time, the time of the poles. -/
  time : ℝ
  /-- The final time is the greatest time of every domain. -/
  isGreatest : ∀ k, IsGreatest (domain k) time
  /-- The metrics `g_{i,t}`. -/
  metric : ∀ k, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M k)
  /-- They are Ricci flows on the domains. -/
  isRicciFlowOn : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (metric k) (domain k)
  /-- The heat kernels. -/
  kernel : ∀ k, KernelFunction (M k)
  /-- They are full evolving heat kernels on the domains. -/
  isKernel : ∀ k, IsEvolvingHeatKernelOn (metric k) (domain k) (kernel k)
  /-- The poles `x_i`. -/
  pole : ∀ k, M k

attribute [instance] ClosedPointedRicciSequence.topology ClosedPointedRicciSequence.charted
  ClosedPointedRicciSequence.smooth ClosedPointedRicciSequence.t2
  ClosedPointedRicciSequence.compact ClosedPointedRicciSequence.connected

namespace ClosedPointedRicciSequence
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The noncollapsing condition** `𝒩_{x_i,0}(τ_0) ≥ -Y_0` (Bamler III, l.479 and l.4476),
with `τ_0 > 0` and `-τ_0` (here `time - τ_0`) a time of every row. -/
def IsNoncollapsed (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ) : Prop :=
  0 < τ₀ ∧ (∀ k, S.time - τ₀ ∈ S.domain k) ∧
    ∀ k, -Y₀ ≤ pointedNashEntropy (S.metric k) (S.kernel k) (S.time - τ₀) S.time (S.pole k)

variable [NeZero (Module.finrank ℝ E)]

/-- The metric-flow pair of a row: the original metric flow with the support pair of the
conjugate heat kernel `ν_{x_i, 0; t}` based at the pole. -/
def pair (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) : MetricFlowPair.{u} (S.domain k) :=
  MetricFlowPair.ofConjugateHeatFlowSupport
    ((metricFlowOfRicciFlowOn (S.ordConnected k) (S.isRicciFlowOn k)
      (S.isKernel k)).conjugateHeatKernelOfGreatest (S.isGreatest k) (S.pole k))

/-- The rows along a subsequence `φ`, with a limit pair `Q` in the slot `∞`. -/
def family (S : ClosedPointedRicciSequence.{u} E) (φ : ℕ → ℕ) {L : Set ℝ}
    (Q : MetricFlowPair.{u} L) :
    ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim L (fun k => S.domain (φ k))) :=
  varyingFamily (I := fun k => S.domain (φ k)) (fun k => S.pair (φ k)) Q

end ClosedPointedRicciSequence

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-! ## The `𝔽`-limit -/

/-- **An `𝔽`-limit of the rows** (Bamler III, Subsection 15.1, l.4481–4490): along a
subsequence, a future continuous limit pair over `(-T_∞, T]` with a singleton final slice,
and a correspondence in which the standing assumptions of Bamler II, Section 9.4 hold, with
time-wise convergence at the final time. -/
structure NoncollapsedFLimit (S : ClosedPointedRicciSequence.{u} E) where
  /-- The subsequence. -/
  subsequence : ℕ → ℕ
  /-- It is strictly increasing. -/
  strictMono : StrictMono subsequence
  /-- The limit times `I_∞ = (-T_∞, T]`. -/
  times : Set ℝ
  /-- `I_∞` is `(-T_∞, T]`, `T_∞ = lim T_{φ(k)}`, in intrinsic form. -/
  times_eq : times = {t | t ≤ S.time ∧ ∃ s < t, ∀ᶠ k in atTop, s ∈ S.domain (subsequence k)}
  /-- `T` is the greatest limit time (in particular `T_∞ > 0`). -/
  times_greatest : IsGreatest times S.time
  /-- The limit pair `(𝒳, (ν_{x_∞;t}))`. -/
  limit : MetricFlowPair.{u} times
  /-- The limit is future continuous. -/
  futureContinuous : limit.flow.IsFutureContinuous
  /-- The final slice is a single point `x_∞`. -/
  singleton : limit.HasSingletonSlice S.time
  /-- The correspondence `𝔉`. -/
  correspondence : MetricFlow.Correspondence.{u, u}
    (fun o => (S.family subsequence limit o).flow) times
  /-- The standing assumptions of Bamler II, Section 9.4, with time-wise set `{T}`: the
  convergence on compact time-intervals, `H_n`-concentration, left-open domains, intrinsic
  rows. -/
  setting : Setting (S.family subsequence limit) correspondence {S.time}
    (bamlerHn (Module.finrank ℝ E))

namespace NoncollapsedFLimit
variable {S : ClosedPointedRicciSequence.{u} E}

/-- The family of the rows along the subsequence and the limit. -/
abbrev pairs (L : NoncollapsedFLimit S) :
    ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim L.times (fun k => S.domain (L.subsequence k))) :=
  S.family L.subsequence L.limit

/-- The actual time domains are intervals. -/
theorem ordConnected (L : NoncollapsedFLimit S) : ∀ o, (L.pairs o).times.OrdConnected :=
  L.setting.ordConnected_times

/-- The actual time domains are nontrivial. -/
theorem nontrivial (L : NoncollapsedFLimit S) : ∀ o, (L.pairs o).times.Nontrivial := by
  intro o
  have heq : (L.pairs o).times = o.elim L.times (fun k => S.domain (L.subsequence k)) :=
    (L.pairs o).subset.antisymm (L.setting.fullyDefined o)
  have hT : S.time ∈ o.elim L.times (fun k => S.domain (L.subsequence k)) := by
    cases o with
    | none => exact L.times_greatest.1
    | some k => exact (S.isGreatest (L.subsequence k)).1
  obtain ⟨s, hs, hlt⟩ := L.setting.leftOpen o S.time hT
  rw [heq]
  exact ⟨s, hs, S.time, hT, hlt.ne⟩

/-- The regular charts are compatible (Bamler II, Claim 9.12.1). -/
theorem compatible (L : NoncollapsedFLimit S) : RegularPartsCompatible L.pairs :=
  L.setting.regularPartsCompatible'

/-- **The set `R*`** of points of the limit at which the convergence is smooth (Bamler II,
Definition 9.20; Bamler III, l.4545). -/
def regularStar (L : NoncollapsedFLimit S) : Set L.limit.flow.SpaceTime :=
  smoothSet L.correspondence {S.time} L.ordConnected L.nontrivial L.compatible

end NoncollapsedFLimit

/-! ## The presentation -/

/-- **The noncollapsed `𝔽`-limit presentation** (skeleton node D01): an `𝔽`-limit of the rows
whose limit is intrinsic, whose `R*` is the regular part below the final time (Bamler III,
Theorem 2.5), whose regular part below the final time is `n`-dimensional, and with the charts
from `R*` into the rows of Bamler II, Theorem 9.21, in the project's atlas form. -/
structure NoncollapsedFLimitPresentation (S : ClosedPointedRicciSequence.{u} E) where
  /-- The `𝔽`-limit. -/
  base : NoncollapsedFLimit S
  /-- The limit is intrinsic (Bamler III, Lemma of Subsection 15.1, l.4504). -/
  intrinsic : base.limit.flow.IsIntrinsic
  /-- `R* = R` below the final time (Bamler III, Theorem 2.5). -/
  regularStar_eq : base.regularStar ∩ {z | (z.time : ℝ) < S.time} =
    base.limit.flow.regularPart ∩ {z | (z.time : ℝ) < S.time}
  /-- Every regular chart through a time below the final time is `n`-dimensional. -/
  dim_eq : ∀ φ : base.limit.flow.RegularChart, ∀ p : φ.Carrier × φ.times,
    (p.2 : ℝ) < S.time → φ.dim = Module.finrank ℝ E
  /-- The charts from `R*` into the rows: Bamler II, Theorem 9.21, atlas form, along a further
  subsequence of every subsequence (`thm921_atlas_of_setting_isOpen`). -/
  atlas : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∃ (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => base.pairs (o.map (σ ∘ ns)))
        (base.correspondence.reindex (Option.map (σ ∘ ns))) {S.time}),
      (⋃ α, range (K α).lim.toSpaceTime) =
        base.regularStar ∩ {z | ∃ s ∈ base.times, (z.time : ℝ) < s} ∧
      LocallyFinite (fun α => (Subtype.val :
        ↥(base.regularStar ∩ {z | ∃ s ∈ base.times, (z.time : ℝ) < s}) → _) ⁻¹'
          range (K α).lim.toSpaceTime) ∧
      (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
      (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
      (∀ α, TimewiseTendsto (K α)) ∧
      ∀ α, IsOpen (K α).lim.times

/-! ## The frozen statement and its children -/

/-- **D01, frozen.** Every noncollapsed sequence of pointed closed Ricci flows has a
noncollapsed `𝔽`-limit presentation (Bamler III, Subsections 2.1 and 15.1, with Theorem 2.5). -/
def NoncollapsedFLimitPresentationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    Nonempty (NoncollapsedFLimitPresentation S)

/-- **Child 1 (compactness).** Rows with a uniform positive backward lifespan have an
`𝔽`-limit. Source: Bamler III, l.4491–4493, citing Bamler II, Corollary 7.5 and Theorem 7.6 (macros
`SYNCorCompactness`, `SYNThmCompactnessFutCont`, Bamler II arXiv numbering); the
repository forms are `exists_futureContinuous_limit_of_varying_intervals` (varying intervals)
and `exists_original_singleton_terminal_setting` (insertion of the final point, giving the
`Setting` with time-wise set `{T}`). True: the compactness theorem applies to the restrictions
of the rows to `(-T_∞, T]` after passing to a subsequence along which the lifespans converge. -/
def NoncollapsedFLimitCompactnessStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ S : ClosedPointedRicciSequence.{u} E, (∃ τ : ℝ, 0 < τ ∧ ∀ k, S.time - τ ∈ S.domain k) →
    Nonempty (NoncollapsedFLimit S)

/-- **Child 2 (intrinsic limit).** Every `𝔽`-limit of the rows is intrinsic. Source: Bamler III,
Lemma of Subsection 15.1 (l.4504–4510), citing Bamler II's intrinsic-limit theorems
(Theorems 8.2 and 8.4, macro `SYNThmsIntrinsic`). True: the limit is almost always intrinsic
(Bamler II, Theorem 8.4), so it is intrinsic on a dense set of times, and then future
continuity, `H_n`-concentration and full support give intrinsicness at every time before `T`
(`isIntrinsicAt_of_isFutureContinuous`, Bamler II, Theorem 8.2); the final slice is a point. -/
def NoncollapsedFLimitIntrinsicStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (L : NoncollapsedFLimit S), L.limit.flow.IsIntrinsic

/-- **Child 3 (`R* = R`).** Under the noncollapsing bound, `R* = R` below the final time.
Source: Bamler III, Theorem 2.5 (`Thm_R_RR_star_intro`, l.534), proved as Corollary
`Cor_RRstar_RR` (l.5264). The inclusion `R* ⊆ R` is Bamler II, Theorem 9.21; the reverse
inclusion is the content of Section 15 (smooth convergence wherever the limit is regular). -/
def NoncollapsedRegularStarStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ L : NoncollapsedFLimit S, L.regularStar ∩ {z | (z.time : ℝ) < S.time} =
      L.limit.flow.regularPart ∩ {z | (z.time : ℝ) < S.time}

/-- **Child 4 (dimension of the regular part).** Under the noncollapsing bound, every regular
chart of the limit through a time below the final time has dimension `n`. Source: Bamler III,
Subsection 15.1 (l.4552–4561): `R*` is locally diffeomorphic, through the time-preserving maps
`ψ_i`, to open subsets of `M_i × I_i`, of dimension `n + 1`; with `R* = R` below the final
time (Child 3) and the compatibility of regular charts, every regular chart meeting a time below
`T` has dimension `n`. False without the noncollapsing bound (collapsed limits). -/
def NoncollapsedRegularDimensionStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (φ : L.limit.flow.RegularChart) (p : φ.Carrier × φ.times),
      (p.2 : ℝ) < S.time → φ.dim = Module.finrank ℝ E

/-- **D01 closed over its four children.** The atlas is `thm921_atlas_of_setting_isOpen`. -/
theorem noncollapsedFLimitPresentation_of_children
    (hcpt : NoncollapsedFLimitCompactnessStatement.{u} E)
    (hint : NoncollapsedFLimitIntrinsicStatement.{u} E)
    (hstar : NoncollapsedRegularStarStatement.{u} E)
    (hdim : NoncollapsedRegularDimensionStatement.{u} E) :
    NoncollapsedFLimitPresentationStatement.{u} E := by
  intro S τ₀ Y₀ hnc
  obtain ⟨L⟩ := hcpt S ⟨τ₀, hnc.1, hnc.2.1⟩
  exact ⟨{ base := L
           intrinsic := hint S L
           regularStar_eq := hstar S τ₀ Y₀ hnc L
           dim_eq := hdim S τ₀ Y₀ hnc L
           atlas := thm921_atlas_of_setting_isOpen L.setting L.ordConnected L.nontrivial
             L.compatible }⟩

/-- **D01, every-limit form (add-only, after refutation).** Under noncollapsing, every
𝔽-limit of the rows carries a presentation with that limit as its base. A consumer that
already holds a limit (for example from `KernelSlabPairLimit`) uses this form. -/
def NoncollapsedFLimitPresentationOfLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ L : NoncollapsedFLimit S, ∃ P : NoncollapsedFLimitPresentation S, P.base = L

/-- The every-limit form of D01 closed over the intrinsic, `R* = R` and dimension
children; no compactness child is needed. -/
theorem noncollapsedFLimitPresentationOfLimit_of_children
    (hint : NoncollapsedFLimitIntrinsicStatement.{u} E)
    (hstar : NoncollapsedRegularStarStatement.{u} E)
    (hdim : NoncollapsedRegularDimensionStatement.{u} E) :
    NoncollapsedFLimitPresentationOfLimitStatement.{u} E := by
  intro S τ₀ Y₀ hnc L
  exact ⟨{ base := L
           intrinsic := hint S L
           regularStar_eq := hstar S τ₀ Y₀ hnc L
           dim_eq := hdim S τ₀ Y₀ hnc L
           atlas := thm921_atlas_of_setting_isOpen L.setting L.ordConnected L.nontrivial
             L.compatible }, rfl⟩

end RicciFlow.Bamler.Structure
