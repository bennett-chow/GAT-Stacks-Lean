/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashTransferCore
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic

/-! # Theorem 15.45(b): `ε`-regularity in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (b)
(TeX l.5245–5256, proof l.5304), with Lemma `Lem_tdrrm` (Lemma 15.16, l.4740, part (a) l.4745,
part (g) l.4752), Bamler I (arXiv:2008.07093v3) Theorem 10.2 (`ε`-regularity,
`exists_entropy_regularity_scale_model`), and Bamler II's existence of converging sequences
(`exists_pointConvergesWithin_of_full_times`).

## Setting and readings

* The setting is that of `NashTransferEntropyConvergenceStatement` (`NashTransferCore.lean`):
  pairs `P o`, `o ∈ ℕ ∪ {∞}`, in the standing assumptions `Setting P C W (bamlerHn n)` of
  Bamler II, Section 9.4, `n = dim E`, whose rows are noncollapsed support rows
  (`NashSupportRow`). Under `Setting` all time sets are intervals
  (`Setting.ordConnected_times`), so the restricted rows have `OrdConnected` time sets.
* **The radius `r̃`.** `r̃` of `Lem_tdrrm` lives along a subsequence; the statement takes the
  family `P` (which a consumer instantiates with the subsequence) and any radius
  `R : 𝒳 → [0, ∞]` with the defining property `Lem_tdrrm` (a): along every sequence
  `x_k → z` within the correspondence, `z` below a later limit time, the rows' curvature radii
  `r_Rm(x_k)` converge to `R z`. This determines `R` below the final time, since every limit
  point is approached by such a sequence; so `R` is the radius `R` of the canonical
  source-cover atlas `CanonicalOriginalRadiusSourceCoverAtlas` (its field `hlim`) used in
  `Lem1527EtaCutoff.lean`, for the same subsequence, and one obtained witness serves both
  consumers. Only property (a) is assumed (not `R > 0 ↔ R*`); membership in `R*` is proved.
* `r_Rm` of a row is `curvatureRadius` of its metric family on its own time domain
  (`NashSupportRow.radius`), Bamler I, Definition 10.1.
* `x` lies below a later limit time (`∃ s ∈ I none, t(x) < s`): `r̃` is defined on `𝒳_{<0}`
  only (`Lem_tdrrm`), and `R*` below the final time is what both consumers use.
* The null condition `eq_dnu_SS_0_condition` is a hypothesis, in the form of
  `NashTransferEntropyConvergenceStatement`; `[t(x) - r², t(x)] ⊆ I_∞` as printed.
* **Conclusion** (printed): `x ∈ R*` (`smoothSet C W`) and `r̃(x) ≥ ε₀ r`.

## Intrinsic (subsequence-free) corollary

`Thm1545bIntrinsicStatement E`, same hypotheses without `R`: `x ∈ R*`, `x ∈ ℛ`, and the
intrinsic curvature radius of the limit at `x` is at least `ε₀ r`, in the form of `Lem_tdrrm`
(g): for some `T* ∈ (0, (ε₀ r)²]` the open two-sided neighbourhood
`P°(x; ε₀ r, -(ε₀ r)², T*)` lies in `R*`, is unscathed, and carries `|Rm| ≤ (ε₀ r)⁻²`. The
forward time `T*` cannot be taken to be `(ε₀ r)²` in general: by `Lem_tdrrm` (g) points of `ℛ`
can stop surviving at `t(x) + T*` (TeX l.4757).

## Refutation pass

* Non-vacuous: a constant sequence of flat tori on `(-1, 0]` satisfies `Setting`, `R* = 𝒳`,
  the null condition is `ν(∅) = 0`, `R ≡ ∞` satisfies (a), and `𝒩_x(r²) → 0` as `r → 0`.
* Junk values of `limitPointedNash`: `0` for `τ ≤ 0` or `t(x) - τ ∉ I` is excluded by `r > 0`
  and the window; a non-integrable integrand gives `-n/2`. The proof does not inspect
  `limitPointedNash`: it only uses Theorem 15.45(a) (child), which identifies it as the limit of
  the rows' smooth entropies, junk included.
* Time sets: the limit and the rows have interval time sets by `Setting` (the defect of the
  sibling `NashSupportRowLimitPointedNashStatement` with non-`OrdConnected` restricted rows does
  not arise at this level). The final time is excluded by the "later time" hypothesis.

## Children

* `NashTransferEntropyConvergenceStatement E` (Thm 15.45(a), existing open child).
* `RowRadiusFloorSmoothStatement E` (Claim `Cl_rrm_RRstar_conv` (a), l.4764).
* `RowRadiusFloorGeometryStatement E` (`Lem_tdrrm` (g) from a radius floor; intrinsic only).

Proved here: `thm1545b_of_children`, `thm1545b_intrinsic_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-! ## The curvature radius of a support row -/

namespace NashSupportRow

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- The time domain of a support row as a real time interval (regular times: the interior). -/
def timeInterval (ρ : NashSupportRow.{u} E τ₀ Y₀ P) : RealTimeInterval where
  carrier := ρ.D
  regular := interior ρ.D
  initial := ρ.top
  initial_mem := ρ.isGreatest.1
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht

/-- The metric family of a support row as a solution on its time interval. -/
def solution (ρ : NashSupportRow.{u} E τ₀ Y₀ P) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := ρ.M) ρ.timeInterval :=
  ⟨⟨ρ.metric⟩⟩

/-- **Bamler's curvature radius `r_Rm` of a row** (Bamler I, Definition 10.1) at the row point
of a space-time point of `P`, at its time, on the row's own time domain. -/
def radius (ρ : NashSupportRow.{u} E τ₀ Y₀ P) (z : P.flow.SpaceTime) : ℝ≥0∞ :=
  curvatureRadius ρ.solution (ρ.point z) z.time

end NashSupportRow

/-! ## The frozen statements -/

variable (E) in
/-- **Bamler III, Theorem 15.45(b)** (`Thm_NN_in_limit` (b), arXiv:2009.03243v2, TeX
l.5245–5256, `ε`-regularity in the limit). There is `ε₀ > 0`, depending only on `E` (through
Bamler I, Theorem 10.2), such that: in the setting of `NashTransferEntropyConvergenceStatement`,
for every radius `R` with the defining property `Lem_tdrrm` (a) of `r̃` (the limit of the rows'
curvature radii along every converging sequence, below a later time), every limit point `x`
below a later limit time, and `r > 0` with `[t(x) - r², t(x)] ⊆ I_∞` and
`ν_{x; t(x) - r²}(𝒮*) = 0` (`eq_dnu_SS_0_condition`), if `𝒩_x(r²) ≥ -ε₀` then `x ∈ R*` and
`r̃(x) ≥ ε₀ r`. See the module docstring for the readings. -/
def Thm1545bStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)),
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞,
      (∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
        C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
        Tendsto (fun k => (ρ k).radius (X (some k))) atTop (𝓝 (R (X none)))) →
    ∀ (x : (P none).flow.SpaceTime) (r : ℝ), 0 < r → (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∀ hwin : Icc ((x.time : ℝ) - r ^ 2) x.time ⊆ (P none).times,
      (P none).flow.kernel ⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩ x.time
          (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
          {y | (⟨⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩, y⟩ :
              (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -ε₀ ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2) →
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        ENNReal.ofReal (ε₀ * r) ≤ R x

variable (E) in
/-- **Bamler III, Theorem 15.45(b), intrinsic form** (subsequence-free; for Theorem 2.11).
The hypotheses of `Thm1545bStatement` without the radius `R`. Conclusion: `x ∈ R*`,
`x ∈ ℛ`, and the intrinsic curvature radius of the limit at `x` is at least `ε₀ r` in the
form of `Lem_tdrrm` (g) (TeX l.4752): for some `T* ∈ (0, (ε₀ r)²]` the open neighbourhood
`P°(x; ε₀ r, -(ε₀ r)², T*)` of the regular part lies in `R*`, is unscathed, and has
`|Rm| ≤ (ε₀ r)⁻²`. -/
def Thm1545bIntrinsicStatement : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ (_ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))),
    ∀ (x : (P none).flow.SpaceTime) (r : ℝ), 0 < r → (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∀ hwin : Icc ((x.time : ℝ) - r ^ 2) x.time ⊆ (P none).times,
      (P none).flow.kernel ⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩ x.time
          (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
          {y | (⟨⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩, y⟩ :
              (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -ε₀ ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2) →
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        ∃ h : x ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc (0 : ℝ) ((ε₀ * r) ^ 2),
          let 𝓢 := (P none).flow.regularPartSpacetime (hS.ordConnected_times none) (hIn none)
            (hS.regularPartsCompatible' none)
          Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar ⊆
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
            𝓢.IsExtendedOpenUnscathed ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar ∧
            𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar)
              ((ε₀ * r) ^ 2)⁻¹

/-! ## Children -/

variable (E) in
/-- **Child: a radius floor along a converging sequence gives `R*`** (Bamler III, Claim
`Cl_rrm_RRstar_conv` (a), TeX l.4764, proof l.4774–4777). In the setting of
`NashTransferEntropyConvergenceStatement`, if `x_k → x` within the correspondence, `x` below a
later limit time, and eventually `r_Rm(x_k) ≥ c > 0`, then `x ∈ R*`.

*Why true.* This is the printed claim (for an arbitrary subsequence, hence for the family
itself). By `Lem_conv_P_star` the `x_k` lie in a fixed `P*(p_k; A, -T)`; by
`Prop_NN_variation_bound` and the pole bound `𝒩_{p_k}(τ₀) ≥ -Y₀`, `𝒩_{x_k}(r'²) ≥ -C`, so
Bamler I's volume noncollapsing (`HKThmNLC`) gives `|B(x_k, r')| ≥ c' r'ⁿ` for
`r' < c`; with `|Rm| ≤ r'⁻²` on `P(x_k; r')` (two-sided, unscathed since the rows are smooth
on compact manifolds, and inside the row times for small `r'` because `x` is below a later
time and the time sets converge on compacts), these are the clauses of Definition 9.20
(`isSmoothAt_of_eventually_chart_bounds`); the terminal clause is vacuous below a later time. -/
def RowRadiusFloorSmoothStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)),
    ∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ c : ℝ, 0 < c → (∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (X (some k))) →
      X none ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'

variable (E) in
/-- **Child: the intrinsic neighbourhood of `Lem_tdrrm` (g) from a radius floor** (Bamler III,
`Lem_tdrrm` (g), TeX l.4752, from the proof of `Lem_tdrrm`). In the setting of
`NashTransferEntropyConvergenceStatement`, if `x_k → x ∈ ℛ` within the correspondence, `x`
below a later limit time, `[t(x) - c², t(x)] ⊆ I_∞`, and eventually `r_Rm(x_k) ≥ c > 0`, then
for some `T* ∈ (0, c²]` the open neighbourhood `P°(x; c, -c², T*)` of the regular part lies in
`R*`, is unscathed, and has `|Rm| ≤ c⁻²`.

*Why true.* For `r' < c` the rows satisfy `|Rm| ≤ r'⁻²` on the two-sided `P(x_k; r')`. By the
smooth convergence on `R*` (Bamler II, Theorem 9.31) the balls `B(x_k, r')` converge to
`B(x, r')` with the backward parabolic neighbourhoods down to `t(x) - r'²` (inside `I_∞` by the
window); points of these neighbourhoods are limits of row points with radius floor `c - r'`
(the radius is `1`-Lipschitz in space and `r_Rm²` is Lipschitz in time), so they lie in `R*`
by `Cl_rrm_RRstar_conv` (a), and the curvature bound passes to the limit. Taking the union over
`r' < c` gives `P°` on the backward side; forward, survival holds for a positive time `T*`
(chosen `≤ c²` and below the later limit time) by openness of `R*`, exactly as in the printed
proof of (g), where `T*` is the maximal survival time. -/
def RowRadiusFloorGeometryStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)),
    ∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ c : ℝ, 0 < c → Icc (((X none).time : ℝ) - c ^ 2) (X none).time ⊆ (P none).times →
      (∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (X (some k))) →
      ∀ h : X none ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc (0 : ℝ) (c ^ 2),
        let 𝓢 := (P none).flow.regularPartSpacetime (hS.ordConnected_times none) (hIn none)
          (hS.regularPartsCompatible' none)
        Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨X none, h⟩ (ENNReal.ofReal c) Tstar ⊆
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
          𝓢.IsExtendedOpenUnscathed ⟨X none, h⟩ (ENNReal.ofReal c) Tstar ∧
          𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd ⟨X none, h⟩ (ENNReal.ofReal c) Tstar)
            (c ^ 2)⁻¹

/-! ## Proofs -/

/-- **The common step** (Theorem 15.45(a) with Bamler I, Theorem 10.2). Given the constant `ε`
of Theorem 10.2, if `𝒩_x(r²) ≥ -ε/2` under the hypotheses of Theorem 15.45, then some sequence
`x_k → x` within the correspondence has `r_Rm(x_k) ≥ ε r` for large `k`. -/
theorem exists_seq_radius_floor_of_nash (ha : NashTransferEntropyConvergenceStatement.{u} E)
    {ε : ℝ}
    (hreg : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
          ∀ (x : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x →
            ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t)
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)))
    (x : (P none).flow.SpaceTime) {r : ℝ} (hr : 0 < r)
    (hbase : (x.time : ℝ) - r ^ 2 ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ x.time
        (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (hN : -(ε / 2) ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2))
    (hε : 0 < ε) :
    ∃ X : ∀ o, (P o).flow.SpaceTime, X none = x ∧
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W ∧
      ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ (ρ k).radius (X (some k)) := by
  obtain ⟨X, hX0, hXc, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun n => hS.fullyDefined (some n))
    (fun n => (hIn (some n)).nonempty) hS.hConcentrated x
  subst hX0
  refine ⟨X, rfl, hXc, ?_⟩
  have hlim := ha P C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hXc hnull
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2) := by
    linarith
  filter_upwards [NashSupportRow.eventually_Icc_subset hS ρ X hbase hXc,
    hlim.eventually (lt_mem_nhds hlt)] with k hk hk2
  exact hreg (ρ k).M (ρ k).timeInterval (ρ k).solution (ρ k).ordConnected (fun _ h => h)
    (ρ k).isRicciFlowOn (ρ k).kernel (ρ k).isKernel _ _ r hr hk hk2.le

/-- **Theorem 15.45(b), closed over its children**: Theorem 15.45(a)
(`NashTransferEntropyConvergenceStatement`) and Claim `Cl_rrm_RRstar_conv` (a)
(`RowRadiusFloorSmoothStatement`). With `ε` the constant of Bamler I, Theorem 10.2, and
`ε₀ = ε/2`: a sequence `x_k → x` has `𝒩_{x_k}(r²) > -ε` eventually, so `r_Rm(x_k) ≥ ε r`;
hence `x ∈ R*` and `r̃(x) = lim r_Rm(x_k) ≥ ε₀ r`. -/
theorem thm1545b_of_children (ha : NashTransferEntropyConvergenceStatement.{u} E)
    (hsm : RowRadiusFloorSmoothStatement.{u} E) : Thm1545bStatement.{u} E := by
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ R hR x r hr hlt hwin hnull hN
  obtain ⟨X, hX0, hXc, hev⟩ :=
    exists_seq_radius_floor_of_nash ha hreg hS hIn hτ₀ ρ x hr _ hnull hN hε
  subst hX0
  have hc : 0 < ε / 2 * r := by positivity
  have hev' : ∀ᶠ k in atTop, ENNReal.ofReal (ε / 2 * r) ≤ (ρ k).radius (X (some k)) :=
    hev.mono fun k hk => (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hk
  exact ⟨hsm P C W hS hIn τ₀ Y₀ hτ₀ ρ X hlt hXc _ hc hev', ge_of_tendsto (hR X hlt hXc) hev'⟩

/-- **Theorem 15.45(b), intrinsic form, closed over its children**: Theorem 15.45(a),
`Cl_rrm_RRstar_conv` (a) and `Lem_tdrrm` (g) from a radius floor
(`RowRadiusFloorGeometryStatement`); `x ∈ ℛ` from `R* ⊆ ℛ` below a later time (the export of
Lemma 9.23, `lemma923_chart_uniform_bounded`). -/
theorem thm1545b_intrinsic_of_children (ha : NashTransferEntropyConvergenceStatement.{u} E)
    (hsm : RowRadiusFloorSmoothStatement.{u} E) (hgeo : RowRadiusFloorGeometryStatement.{u} E) :
    Thm1545bIntrinsicStatement.{u} E := by
  obtain ⟨ε, hε, hε1, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ x r hr hlt hwin hnull hN
  obtain ⟨X, hX0, hXc, hev⟩ :=
    exists_seq_radius_floor_of_nash ha hreg hS hIn hτ₀ ρ x hr _ hnull hN hε
  subst hX0
  have hc : 0 < ε / 2 * r := by positivity
  have hev' : ∀ᶠ k in atTop, ENNReal.ofReal (ε / 2 * r) ≤ (ρ k).radius (X (some k)) :=
    hev.mono fun k hk => (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hk
  have hsmooth := hsm P C W hS hIn τ₀ Y₀ hτ₀ ρ X hlt hXc _ hc hev'
  have hRp := (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (X none) hsmooth hlt).1
  have hsq : (ε / 2 * r) ^ 2 ≤ r ^ 2 := by
    have h1 : ε / 2 * r ≤ r := by nlinarith
    exact pow_le_pow_left₀ hc.le h1 2
  have hwin' : Icc (((X none).time : ℝ) - (ε / 2 * r) ^ 2) ((X none).time : ℝ) ⊆
      (P none).times := fun y hy => hwin ⟨by linarith [hy.1], hy.2⟩
  exact ⟨hsmooth, hRp, hgeo P C W hS hIn τ₀ Y₀ hτ₀ ρ X hlt hXc _ hc hwin' hev' hRp⟩

end RicciFlow.Bamler.Structure
