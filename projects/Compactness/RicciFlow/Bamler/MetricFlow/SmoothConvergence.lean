/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-!
# Smooth convergence at a point (journal Definition 9.20)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4
(arXiv v2 `synthflow31-arxiv-2.tex`, subsection `subsec_smooth_convergence`): the setting of the
subsection and Definition 9.20 (`Def_smooth_convergence`). The journal wording of Definition 9.20
agrees with arXiv v2 (V-9, the project notes).

## The setting of Section 9.4 (`SmoothConvergence.Setting`)

A sequence of metric flow pairs `(X^i, (μ^i_t))`, `i ∈ ℕ ∪ {∞}`, is a family
`P : ∀ o : Option ℕ, MetricFlowPair (I o)` (`none` is `∞`); `X^i` is `(P o).flow`, a metric flow
over the actual times `(P o).times`, and `μ^i` is `(P o).conjugate`. The correspondence `𝔉` is
`C : MetricFlow.Correspondence (fun o => (P o).flow) A` over the ambient times `A`. The standing
assumptions are the fields of `Setting`: the pairs are fully defined over intervals `I o`, almost
always intrinsic for `i ∈ ℕ`, `H`-concentrated for all `i`, the intervals are left-open, `A = I^∞`,
the pairs converge within `C` on compact time-intervals (`ConvergesWithinOnCompacts P C J`, with
`J` the set of times of time-wise convergence), and if `t_max = max I^∞` exists, then `t_max ∈ J`
and every flow defined at `t_max` is intrinsic there.

## The regular parts as Ricci flow spacetimes

Definition 9.20 is stated on the regular parts `R^i` as Ricci flow spacetimes (journal
Theorem 9.12(a)). In the repository `R^i` is the spacetime `regularPartSpacetime` with the
restricted regular charts as atlas, given the compatibility of regular charts
(`RegularPartsCompatible P`, the content of Claim 9.12.1). This is a hypothesis of the
definition, not a choice of structure: a Ricci flow spacetime is determined by its time function
and atlas, and the compatibility proof is irrelevant. In the setting of Section 9.4 it holds:
`Setting.regularPartsCompatible'`. That is the conditional `Setting.regularPartsCompatible` (from
`transitionsTimeIndependent_of_isHConcentrated`, accepted by R-TI), whose hypothesis, the named
statement `LocalInitialRegularity`, is proved by `RicciFlow.Analysis.Heat.localInitialRegularity`
(IC-31).

The parabolic ball `P(x_i; r) = P(x_i; r, -r², r²)`, the slice ball `B(x_i, r)` and "unscathed" are
the existing spacetime notions `RicciFlowSpacetime.parabolicBall`, `sliceBall` and `IsUnscathed`
(journal Definitions 9.2 and 9.6). Two spacetime notions are new here:
- `RicciFlowSpacetime.RmBoundedOn 𝓢 S K`, **`sup_S |Rm| ≤ K`**: in every chart of the atlas,
  `|Rm_{g'_s}|(y) ≤ K` (DifferentialGeometry's `curvDerivNorm 0`) at every chart point `(y, s)`
  mapped into `S`. The curvature norm is invariant under the slice-wise isometric transitions, so
  this is the bound on the function `|Rm|` of the spacetime (invariance not formalized).
- `RicciFlowSpacetime.sliceVolume 𝓢 t S`, **the volume `|S|_{g_t}`** of a subset of the slice
  `𝓜_t`: the supremum, over finite families of open chart sets `U_j ⊆ M'_j` at time `t` whose
  images `φ_j(U_j × {t})` are pairwise disjoint and lie in `S`, of `Σ_j |U_j|_{g'_{j,t}}`. Chart
  slices are isometric to open pieces of `(𝓜_t, g_t)`, so for an open `S` (balls are open) this is
  the Riemannian volume of `S` (inner regularity; not formalized).

## Definition 9.20 (`SmoothConvergence.Witness`, `SmoothConvergence.IsSmoothAt`)

The convergence is smooth at `x_∞ ∈ X^∞` if there are `r > 0` and points `x_i ∈ X^i` with
`x_i → x_∞` within `𝔉` (`Correspondence.PointConvergesWithin`, journal Definition 6.10, with the
time-wise set `J` of the convergence, as in the footnote of Definition 9.20) such that:
- `regular`: for large `i`, `x_i ∈ R^i`;
- `unscathed`: for large `i`, `P(x_i; r) ⊆ R^i` is unscathed (`P(x_i; r)` is formed in the
  spacetime `R^i`, so it lies in `R^i` by construction);
- `curvature`: for large `i`, `sup_{P(x_i; r)} |Rm| ≤ r⁻²`;
- `volume`: `liminf_i |B(x_i, r)| > 0` (`regularBallVolume`, which is `0` at irregular points;
  only large `i` matter for the `liminf`);
- `terminal`: if `t(x_∞) = t_max = max I^∞`, the clauses of `TerminalClause`:
  - there are functions `v^i` that, for large `i`, are smooth on `P(x_i; r)` (`IsSmoothOnSet`:
    in every regular chart, locally the restriction of a smooth function of `(y, s)`, which is
    smoothness up to the boundary of `P(x_i; r)`, in particular up to a final time slice) with
    `dμ^i = v^i dg^i` on `P(x_i; r)` (`IsDensityOn`, in every regular chart and at every chart time;
    this is "`v^i` can be smoothly extended onto `P(x_i; r)` with `dμ^i = v^i dg^i`", since the
    density of `μ^i` on the regular part is determined almost everywhere);
  - for every `m ≥ 1`, `limsup_i sup_{B(x_i, r)} |∇^m v^i| < ∞`, encoded as a bound `C_m` valid
    for large `i` (`DerivBoundOn`: `|∇^m f|_{g'}` of every globally smooth chart function `f`
    agreeing with `v^i` near the point; covariant derivatives depend only on the germ, so this is
    `|∇^m v^i|`, and the quantification over representatives avoids the junk value `0` of
    `funDerivNorm` on non-smooth input);
  - there is no `r' ∈ (0, r)` and no sequence `x'_i ∈ B(x_i, r)` with `B(x'_i, r') ⊆ B(x_i, r)` for
    large `i` and `liminf_i μ^i_{t(x_i)}(B(x'_i, r')) = 0` (`regularBallMass`).

`smoothSet` is `R* ⊆ X^∞`, the set of points at which the convergence is smooth.

## Source corrections (V-9) and Definition 9.20

V-9 found no defect in Definition 9.20 itself: its terminal clause is what makes `(p, 0) ∉ R*` in
V-9's example `E` (a static torus whose terminal measure has an atom at `p`). The V-9 corrections
concern its consumers: Lemma 9.23's final assertion and Theorem 9.24 are false at `t_max`, and
Theorem 9.21(b), (d), (e), (f) need corrections. They are recorded with the local limit in
`SmoothConvergenceLocalLimit` and in the evidence `the project notes`.
-/

open Set Filter MeasureTheory Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **`sup_S |Rm| ≤ K`** on a subset `S` of a Ricci flow spacetime: in every chart of the atlas,
`|Rm_{g'_s}|(y) ≤ K` (`curvDerivNorm 0`) at every chart point `(y, s)` mapped into `S`. -/
def RmBoundedOn (S : Set 𝓜) (K : ℝ) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ p : φ.Carrier × φ.times, φ p ∈ S → curvDerivNorm 0 (φ.metric p.2) p.1 ≤ K

/-- The image `φ(U × {t})` of a set `U` of chart points at time `t` (empty if `t ∉ I'`). -/
def chartSliceImage (φ : SpacetimeChart I 𝓜 𝓢.time) (t : ℝ) (U : Set φ.Carrier) : Set 𝓜 :=
  {x | ∃ y ∈ U, ∃ ht : t ∈ φ.times, φ (y, ⟨t, ht⟩) = x}

/-- **The volume `|S|_{g_t}`** of a subset `S` of the slice `𝓜_t` (journal Definition 9.2 and
Definition 9.20): the supremum, over finite families of charts `φ_j` of the atlas defined at `t`
and open sets `U_j ⊆ M'_j` whose images `φ_j(U_j × {t})` are pairwise disjoint and lie in `S`, of
`Σ_j |U_j|_{g'_{j,t}}`. For open `S` this is the Riemannian volume of `S` in `(𝓜_t, g_t)`. -/
def sliceVolume (t : ℝ) (S : Set 𝓜) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (φ : Fin k → SpacetimeChart I 𝓜 𝓢.time) (_ : ∀ j, φ j ∈ 𝓢.atlas)
    (_ : ∀ j, t ∈ (φ j).times) (U : ∀ j, Set (φ j).Carrier) (_ : ∀ j, IsOpen (U j))
    (_ : ∀ j, 𝓢.chartSliceImage (φ j) t (U j) ⊆ S)
    (_ : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (U j))
      (𝓢.chartSliceImage (φ l) t (U l))),
    ∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (U j)

variable {𝓢}

/-- The curvature bound passes to subsets. -/
theorem RmBoundedOn.mono {S T : Set 𝓜} {K : ℝ} (h : 𝓢.RmBoundedOn T K) (hST : S ⊆ T) :
    𝓢.RmBoundedOn S K :=
  fun φ hφ p hp => h φ hφ p (hST hp)

/-- The volume is monotone in the set. -/
theorem sliceVolume_mono {t : ℝ} {S T : Set 𝓜} (hST : S ⊆ T) :
    𝓢.sliceVolume t S ≤ 𝓢.sliceVolume t T := by
  unfold sliceVolume
  refine iSup_mono fun k => iSup_mono fun φ => iSup_mono fun hφ => iSup_mono fun ht =>
    iSup_mono fun U => iSup_mono fun hU => ?_
  exact iSup_le fun hS => iSup_le fun hd =>
    le_iSup_of_le (fun j => (hS j).trans hST) (le_iSup_of_le hd le_rfl)

/-- **One chart piece bounds the volume from below**: the volume of an open set of chart points at
time `t` whose image lies in `S` is at most `|S|_{g_t}`. -/
theorem le_sliceVolume {t : ℝ} {S : Set 𝓜} {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (ht : t ∈ φ.times) {U : Set φ.Carrier} (hU : IsOpen U) (hUS : 𝓢.chartSliceImage φ t U ⊆ S) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U ≤ 𝓢.sliceVolume t S := by
  refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => φ) (le_iSup_of_le (fun _ => hφ)
    (le_iSup_of_le (fun _ => ht) (le_iSup_of_le (fun _ => U) (le_iSup_of_le (fun _ => hU)
      (le_iSup_of_le (fun _ => hUS) (le_iSup_of_le ?_ ?_)))))))
  · intro j l hjl
    exact absurd (Subsingleton.elim j l) hjl
  · simp

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow

variable {I : Set ℝ}

attribute [local instance] borelOf

/-- **Smoothness on a set of space-time points, up to its boundary**: in every regular chart `ψ`,
near every chart point mapped into `S`, the function `(y, s) ↦ v(ψ(y, s))` on the chart points
mapped into `S` is the restriction of a smooth function on an open subset of `M' × ℝ`. -/
def IsSmoothOnSet (F : MetricFlow.{u} I) (S : Set F.SpaceTime) (v : F.SpaceTime → ℝ) : Prop :=
  ∀ (ψ : F.RegularChart) (p : ψ.Carrier × ψ.times), ψ.toSpaceTime p ∈ S →
    ∃ w : ψ.Carrier × ℝ → ℝ, ∃ W ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w W ∧
      ∀ q : ψ.Carrier × ψ.times, (q.1, (q.2 : ℝ)) ∈ W → ψ.toSpaceTime q ∈ S →
        w (q.1, q.2) = v (ψ.toSpaceTime q)

/-- **`dμ = v dg` on a set `S` of space-time points**: `v ≥ 0` on `S` and, in every regular chart
`ψ` and at every chart time `s`, the pull-back `ψ_s^* μ_s` restricted to the chart points of `S`
is `v(ψ(·, s)) dg'_s` restricted to the same points. -/
def IsDensityOn (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (S : Set F.SpaceTime)
    (v : F.SpaceTime → ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ v x) ∧ ∀ (ψ : F.RegularChart) (s : ψ.times),
    (Measure.comap (ψ.slice s) (μ.probability ⟨s, ψ.times_subset s.2⟩).toMeasure).restrict
        {y | ψ.toSpaceTime (y, s) ∈ S} =
      ((riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun y => ENNReal.ofReal (v (ψ.toSpaceTime (y, s)))).restrict
        {y | ψ.toSpaceTime (y, s) ∈ S}

/-- **`sup_S |∇^m v| ≤ C`** for the spatial covariant derivatives: in every regular chart `ψ`, at
every chart point `(y, s)` mapped into `S`, every globally smooth `f : M' → ℝ` agreeing with
`v(ψ(·, s))` near `y` has `|∇^m f|_{g'_s}(y) ≤ C`. -/
def DerivBoundOn (F : MetricFlow.{u} I) (S : Set F.SpaceTime) (v : F.SpaceTime → ℝ) (m : ℕ)
    (C : ℝ) : Prop :=
  ∀ (ψ : F.RegularChart) (p : ψ.Carrier × ψ.times), ψ.toSpaceTime p ∈ S →
    ∀ f : ψ.Carrier → ℝ, ContMDiff (𝓡 ψ.dim) 𝓘(ℝ, ℝ) ∞ f →
      f =ᶠ[𝓝 p.1] (fun z => v (ψ.toSpaceTime (z, p.2))) →
      Bamler.StdParabolic.funDerivNorm (ψ.metric p.2) m f p.1 ≤ C

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)

/-- **The standing assumptions of Section 9.4**: the pairs are fully defined over intervals,
almost always intrinsic for `i ∈ ℕ`, `H`-concentrated for all `i ∈ ℕ ∪ {∞}`, the intervals are
left-open, the correspondence is over `I^∞`, the pairs converge within it on compact
time-intervals (time-wise on `J`), and if `t_max = max I^∞` exists, the convergence is time-wise
at `t_max` and every flow defined at `t_max` is intrinsic there. -/
structure Setting (H : ℝ≥0) : Prop where
  /-- The time domains are intervals. -/
  ordConnected : ∀ o, (I o).OrdConnected
  /-- The pairs are fully defined. -/
  fullyDefined : ∀ o, (P o).IsFullyDefinedOn (I o)
  /-- The flows `X^i`, `i ∈ ℕ`, are almost always intrinsic. -/
  almostAlwaysIntrinsic : ∀ n : ℕ, (P (some n)).flow.IsAlmostAlwaysIntrinsic
  /-- All flows are `H`-concentrated. -/
  hConcentrated : ∀ o, (P o).flow.IsHConcentrated H
  /-- The intervals are left-open. -/
  leftOpen : ∀ o, ∀ t ∈ I o, ∃ s ∈ I o, s < t
  /-- The correspondence is over `I^∞`. -/
  ambient : A = I none
  /-- Convergence within the correspondence on compact time-intervals, time-wise on `J`. -/
  converges : MetricFlowPair.ConvergesWithinOnCompacts P C J
  /-- At `t_max = max I^∞`: time-wise convergence and intrinsic flows. -/
  terminal : ∀ tm : ℝ, IsGreatest (I none) tm →
    tm ∈ J ∧ ∀ o (h : tm ∈ (P o).times), (P o).flow.IsIntrinsicAt ⟨tm, h⟩

/-- **Compatibility of the regular charts** of every flow (Claim 9.12.1 with Myers–Steenrod): the
hypothesis under which the regular part `R^i` is the Ricci flow spacetime
`regularPartSpacetime` of journal Theorem 9.12(a). -/
def RegularPartsCompatible : Prop :=
  ∀ o, ∀ φ ψ : (P o).flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart

variable {P C J}

/-- Fully defined pairs over intervals have interval time domains. -/
theorem Setting.ordConnected_times {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ) :
    (P o).times.OrdConnected := by
  rw [show (P o).times = I o from (P o).subset.antisymm (hS.fullyDefined o)]
  exact hS.ordConnected o

/-- A nonempty left-open interval is non-degenerate. -/
theorem Setting.nontrivial_times {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ)
    (hne : (P o).times.Nonempty) : (P o).times.Nontrivial := by
  have heq : (P o).times = I o := (P o).subset.antisymm (hS.fullyDefined o)
  obtain ⟨t, ht⟩ := hne
  rw [heq] at ht ⊢
  obtain ⟨s, hs, hst⟩ := hS.leftOpen o t ht
  exact ⟨s, hs, t, ht, hst.ne⟩

/-- **In the setting of Section 9.4 the regular charts are compatible**, given the named analytic
statement `LocalInitialRegularity` (local parabolic regularity up to the initial time; proved as
`RicciFlow.Analysis.Heat.localInitialRegularity`, so `Setting.regularPartsCompatible'` is the
unconditional form). The flows are `H`-concentrated, so
`transitionsTimeIndependent_of_isHConcentrated` applies (R-TI). -/
theorem Setting.regularPartsCompatible {H : ℝ≥0} (hS : Setting P C J H)
    (hreg : RicciFlow.Analysis.Heat.LocalInitialRegularity.{u}) : RegularPartsCompatible P :=
  fun o => RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated hreg (hS.hConcentrated o))

/-- **In the setting of Section 9.4 the regular charts are compatible** (review R-920 of IC-32,
advisory A1): `Setting.regularPartsCompatible` with its hypothesis `LocalInitialRegularity`
discharged by `RicciFlow.Analysis.Heat.localInitialRegularity`. -/
theorem Setting.regularPartsCompatible' {H : ℝ≥0} (hS : Setting P C J H) :
    RegularPartsCompatible P :=
  hS.regularPartsCompatible RicciFlow.Analysis.Heat.localInitialRegularity

variable (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
  (hcompat : RegularPartsCompatible P)

/-- **The regular part `R^o` as a Ricci flow spacetime** (journal Theorem 9.12(a)), with the
restricted regular charts as atlas. -/
abbrev regularSpacetime (o : Option ℕ) : RicciFlowSpacetime (P o).times (P o).flow.regularPart :=
  (P o).flow.regularPartSpacetime (hI o) (hIn o) (hcompat o)

open scoped Classical in
/-- The parabolic ball `P(x; r)` of `R^o`, as a set of space-time points (empty if `x ∉ R^o`). -/
def regularParabolicBall (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) :
    Set (P o).flow.SpaceTime :=
  if h : x ∈ (P o).flow.regularPart then
    Subtype.val '' (regularSpacetime hI hIn hcompat o).parabolicBall ⟨x, h⟩ r
  else ∅

open scoped Classical in
/-- The ball `B(x, r)` of the slice `R^o_{t(x)}`, as a set of space-time points (empty if
`x ∉ R^o`). -/
def regularSliceBall (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) :
    Set (P o).flow.SpaceTime :=
  if h : x ∈ (P o).flow.regularPart then
    Subtype.val '' (regularSpacetime hI hIn hcompat o).sliceBall ⟨x, h⟩ r
  else ∅

open scoped Classical in
/-- `|B(x, r)|_{g_{t(x)}}` in `R^o` (`0` if `x ∉ R^o`). -/
def regularBallVolume (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) : ℝ≥0∞ :=
  if h : x ∈ (P o).flow.regularPart then
    (regularSpacetime hI hIn hcompat o).sliceVolume (x.time : ℝ)
      ((regularSpacetime hI hIn hcompat o).sliceBall ⟨x, h⟩ r)
  else 0

/-- `μ^o_{t(x)}(B(x, r))`, the mass of the slice ball of `R^o`. -/
def regularBallMass (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) : ℝ≥0∞ :=
  ((P o).conjugate.probability x.time : Measure ((P o).flow.Slice x.time))
    {z | (⟨x.time, z⟩ : (P o).flow.SpaceTime) ∈ regularSliceBall hI hIn hcompat o x r}

/-- `P(x; r)` is unscathed in `R^o` (and `x ∈ R^o`). -/
def RegularUnscathed (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) : Prop :=
  ∃ h : x ∈ (P o).flow.regularPart,
    (regularSpacetime hI hIn hcompat o).IsUnscathed ⟨x, h⟩ r (r ^ 2) (r ^ 2)

/-- `sup_{P(x; r)} |Rm| ≤ r⁻²` in `R^o` (and `x ∈ R^o`). -/
def RegularCurvatureBound (o : Option ℕ) (x : (P o).flow.SpaceTime) (r : ℝ) : Prop :=
  ∃ h : x ∈ (P o).flow.regularPart,
    (regularSpacetime hI hIn hcompat o).RmBoundedOn
      ((regularSpacetime hI hIn hcompat o).parabolicBall ⟨x, h⟩ r) (r ^ 2)⁻¹

/-- The limit point `x_∞` together with the sequence `x_i`, as one family over `ℕ ∪ {∞}`. -/
def extend (xInf : (P none).flow.SpaceTime) (x : ∀ n : ℕ, (P (some n)).flow.SpaceTime) :
    ∀ o, (P o).flow.SpaceTime
  | none => xInf
  | some n => x n

/-- **The terminal clauses of Definition 9.20** (required when `t(x_∞) = max I^∞`), for the scale
`r` and the points `x_i`: densities `v^i` smooth on `P(x_i; r)` with `dμ^i = v^i dg^i` there, with
`limsup_i sup_{B(x_i, r)} |∇^m v^i| < ∞` for every `m ≥ 1`, and no sub-ball of `B(x_i, r)` of a
fixed radius whose `μ^i`-mass has `liminf` zero. -/
structure TerminalClause (r : ℝ) (x : ∀ n : ℕ, (P (some n)).flow.SpaceTime) : Prop where
  /-- The densities, their smoothness and the derivative bounds. -/
  density : ∃ w : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ,
    (∀ᶠ n in atTop, x n ∈ (P (some n)).flow.regularPart ∧
      (P (some n)).flow.IsSmoothOnSet (regularParabolicBall hI hIn hcompat (some n) (x n) r)
        (w n) ∧
      (P (some n)).flow.IsDensityOn (P (some n)).conjugate
        (regularParabolicBall hI hIn hcompat (some n) (x n) r) (w n)) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ Cm : ℝ, ∀ᶠ n in atTop,
      (P (some n)).flow.DerivBoundOn (regularSliceBall hI hIn hcompat (some n) (x n) r) (w n) m Cm
  /-- No sub-ball of fixed radius whose mass has `liminf` zero. -/
  noVanishing : ¬ ∃ r' ∈ Ioo 0 r, ∃ x' : ∀ n : ℕ, (P (some n)).flow.SpaceTime,
    (∀ᶠ n in atTop, x n ∈ (P (some n)).flow.regularPart ∧
      x' n ∈ regularSliceBall hI hIn hcompat (some n) (x n) r ∧
      regularSliceBall hI hIn hcompat (some n) (x' n) r' ⊆
        regularSliceBall hI hIn hcompat (some n) (x n) r) ∧
    liminf (fun n => regularBallMass hI hIn hcompat (some n) (x' n) r') atTop = 0

variable (C J)

/-- **Journal Definition 9.20, the witness data**: a scale `r > 0` and points `x_i` with
`x_i → x_∞` within `𝔉`, such that for large `i` the point `x_i` is regular, `P(x_i; r)` is
unscathed in `R^i` and `sup_{P(x_i; r)} |Rm| ≤ r⁻²`, `liminf_i |B(x_i, r)| > 0`, and the terminal
clauses hold if `t(x_∞) = max I^∞`. -/
structure Witness (xInf : (P none).flow.SpaceTime) where
  /-- The scale `r`. -/
  scale : ℝ
  /-- `r > 0`. -/
  scale_pos : 0 < scale
  /-- The points `x_i ∈ X^i`. -/
  point : ∀ n : ℕ, (P (some n)).flow.SpaceTime
  /-- `x_i → x_∞` within `𝔉` (journal Definition 6.10, time-wise set `J`). -/
  converges : C.PointConvergesWithin (fun o => (extend xInf point o).time)
    (fun o => (extend xInf point o).point) J
  /-- For large `i`, `x_i ∈ R^i`. -/
  regular : ∀ᶠ n in atTop, point n ∈ (P (some n)).flow.regularPart
  /-- For large `i`, `P(x_i; r) ⊆ R^i` is unscathed. -/
  unscathed : ∀ᶠ n in atTop, RegularUnscathed hI hIn hcompat (some n) (point n) scale
  /-- For large `i`, `sup_{P(x_i; r)} |Rm| ≤ r⁻²`. -/
  curvature : ∀ᶠ n in atTop, RegularCurvatureBound hI hIn hcompat (some n) (point n) scale
  /-- `liminf_i |B(x_i, r)| > 0`. -/
  volume : 0 < liminf (fun n => regularBallVolume hI hIn hcompat (some n) (point n) scale) atTop
  /-- The terminal clauses, if `t(x_∞) = max I^∞`. -/
  terminal : IsGreatest (I none) (xInf.time : ℝ) → TerminalClause hI hIn hcompat scale point

/-- **Journal Definition 9.20: the convergence is smooth at `x_∞`.** -/
def IsSmoothAt (xInf : (P none).flow.SpaceTime) : Prop :=
  Nonempty (Witness C J hI hIn hcompat xInf)

/-- **The set `R* ⊆ X^∞` of points at which the convergence is smooth** (after journal
Definition 9.20). -/
def smoothSet : Set (P none).flow.SpaceTime :=
  {xInf | IsSmoothAt C J hI hIn hcompat xInf}

variable {C J hI hIn hcompat}

/-- Membership in `R*` is Definition 9.20. -/
theorem mem_smoothSet {xInf : (P none).flow.SpaceTime} :
    xInf ∈ smoothSet C J hI hIn hcompat ↔ IsSmoothAt C J hI hIn hcompat xInf :=
  Iff.rfl

/-- **The witness points are eventually regular and their parabolic balls are eventually
nonempty**: by the `regular` clause, `x_i ∈ R^i` for large `i`, and then `x_i` lies in its own
parabolic ball `P(x_i; r)`. -/
theorem Witness.eventually_mem_regularParabolicBall {xInf : (P none).flow.SpaceTime}
    (w : Witness C J hI hIn hcompat xInf) :
    ∀ᶠ n in atTop,
      w.point n ∈ regularParabolicBall hI hIn hcompat (some n) (w.point n) w.scale := by
  filter_upwards [w.regular] with n hn
  rw [regularParabolicBall, dite_eq_left hn]
  exact ⟨⟨w.point n, hn⟩, (regularSpacetime hI hIn hcompat (some n)).sliceBall_subset_parabolicNbhd
    (sq_nonneg _) (sq_nonneg _)
    ((regularSpacetime hI hIn hcompat (some n)).mem_sliceBall_self w.scale_pos), rfl⟩

/-- **If the regular parts are eventually empty, `R* = ∅`.** For instance two-point flows have
empty regular part (`RegularPartTwoPoint`): Definition 9.20 is not satisfied vacuously. -/
theorem smoothSet_eq_empty_of_eventually_regularPart_eq_empty
    (h : ∀ᶠ n in atTop, (P (some n)).flow.regularPart = ∅) :
    smoothSet C J hI hIn hcompat = ∅ := by
  refine eq_empty_of_forall_notMem fun xInf ⟨w⟩ => ?_
  obtain ⟨n, hn, hreg⟩ := (h.and w.regular).exists
  rw [hn] at hreg
  exact hreg

end SmoothConvergence

end Bamler.MetricFlow

end
