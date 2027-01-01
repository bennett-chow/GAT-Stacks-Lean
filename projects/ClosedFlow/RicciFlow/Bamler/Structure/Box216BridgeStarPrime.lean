/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Closure
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar
import RicciFlow.Bamler.Structure.Thm1528NullSliceEveryProof

/-! # ConeALE box #1: the static identification for `T_∞ = ∞`, with Theorem 15.28(b) as input

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 2.16, l.7562–7566 ("We
may now apply Theorem 15.60 and obtain that `𝒳_{<0}` is static. Moreover, we obtain an
identification `𝒳_{<0} = X × (-T_∞, 0)` for a static model … and there is an open subset
`ℛ*_X ⊂ ℛ_X` …"), with Theorem 15.60 (`Thm_limit_from_static`, l.5453) and Theorem 15.28(b)
(`Thm_SS_dimension_bound_limit`, l.4996, "for all `t ∈ I_∞ ∖ {0}` (if `Δ ≥ 3`)").

`Box216BridgeStarStatement` (`Box216Closure.lean`) uses, in its step (iii), that
`ν_{x;s}(𝒮_s) = 0` at **every** `s < 0`. In the source this is Theorem 15.28(b) at `Δ ≥ 3`,
applied inside Theorem 15.60. The primed sibling `Box216BridgeStarStatement'` takes that input as
a named binder, Lane C's `Thm1528NullSliceEveryStatement` at a fixed `Δ ≥ 3` together with
Assumption 15.6 at the same `Δ` (`CanonicalSplittingRegularity n Δ`, the hypothesis of that
statement; `Cor_working_ass_holds`, l.5997, gives it at `Δ = 4`).

## Results

* `box216_singularSlice_null_of_nullEvery` (proved): from the binder, `𝒮_t` has measure zero
  (Definition 3.19) at every `t < 0` of the slab limit `R`. It is
  `thm1528SingularSlice_isMeasureZero` with the binder in place of the cover theorem.
* Children, frozen, following steps (i)–(v) of the docstring of `Box216BridgeStarStatement`:
  `Box216BridgeGlobalChartStatement` (i), `Box216BridgeStaticModelStatement` (ii)–(iii),
  `Box216BridgeRegularStarStatement` (iv), `Box216BridgeTransportStatement` (v).
* `box216BridgeStar'_of_children`: the primed statement over the four children.
* `box216BridgeStar_of_prime`: the unprimed statement from the primed one, the binder at every
  dimension `n`, and Assumption 15.6 at every `n` (both at one fixed `Δ ≥ 3`).
* `box216BridgeStar_of_children'`: the unprimed statement over the four children and
  Assumption 15.6 at one fixed `Δ ≥ 3`, with the binder discharged by Lane C's proved
  `thm1528NullSliceEvery`; no nullity hypothesis remains.

No `Box210*` nullity statement, `Thm214Nash` or bootstrap hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## The null singular slices, from Theorem 15.28(b) (proved) -/

section Null

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`𝒮_t` has measure zero for every `t < 0`, from Theorem 15.28(b) at `Δ ≥ 3`.** Source:
l.4996 with Lemma 15.16(b) (`Lem_tdrrm`, `Cl_rrm_conv_pt`(a), l.4782). Pass to the subsequence
`φ ∘ ψ` carrying a radius `r̃` (`thm1528RadiusSelection`); in the window `(t - 1, 0)` of a far
tail of `φ ∘ ψ`, `{r̃ = 0}_t` has measure zero (the binder) and contains `𝒮_t`
(`thm1528RadiusSingular_of_chartRealization`). The flow `R.flow` is the same for `φ` and
`φ ∘ ψ`. -/
theorem box216_singularSlice_null_of_nullEvery {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hnull : Thm1528NullSliceEveryStatement.{u} E n Δ)
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (t : R.times) (ht : (t : ℝ) < 0) :
    R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} := by
  obtain ⟨ψ, hψ, rad, hrad⟩ := thm1528RadiusSelection Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim ((t : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  have htw : (t : ℝ) ∈ Ioo ((t : ℝ) - 1) 0 := ⟨by linarith, ht⟩
  have h0 := hnull hn hΔ h3 Y Z hlim (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN t htw
  refine h0.mono ?_
  intro x hx
  exact ⟨htw, thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
    (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN _ hx htw⟩

end Null

/-! ## The frozen primed statement -/

/-- **The static identification for `T_∞ = ∞`, with Theorem 15.28(b) as a named input.**
Source: l.7562–7566. This is `Box216BridgeStarStatement` with two extra binders at one fixed
`Δ ≥ 3`: Assumption 15.6 (`CanonicalSplittingRegularity n Δ`) and Lane C's
`Thm1528NullSliceEveryStatement` for `E = ℝⁿ`. They are the paper's input at l.7562–7566: the
application of Theorem 15.60 there rests on `ν_{x;s}(𝒮_s) = 0` for every `s < 0`, which is
Theorem 15.28(b) at `Δ ≥ 3` (l.4996), under Assumption 15.6 (`Cor_working_ass_holds`, l.5997,
at `Δ = 4`). See `Box216BridgeStarStatement` for the content and the proof sketch. -/
def Box216BridgeStarStatement' : Prop :=
  ∀ {n : ℕ} [NeZero n] (Δ : ℕ), 3 ≤ Δ → CanonicalSplittingRegularity.{0} n Δ →
    Thm1528NullSliceEveryStatement.{0, 0} (EuclideanSpace ℝ (Fin n)) n Δ →
  ∀ {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) {Y : ℝ}
    (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → RowBridgeIdentification L R →
      L.regSpacetime.IsRicciFlat →
      (∀ a : ℝ, a < 0 → Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧
        Thm1560KernelIdentity R.flow a ∧
        ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧ Thm1560Completion R.flow c) →
      Nonempty (Box216Star L)

/-! ## Intermediate objects -/

/-- **One static Ricci-flat chart of `ℛ_{<0}`, through which every slice is a completion.**
`ℛ_{<0} = M_∞ × (-∞, 0)` with `g_t = g_∞` Ricci-flat, `dim M_∞ = n`, and every slice map
`c_t : (M_∞, d_{g_∞}) → 𝒳_t` distance preserving with dense range (`Thm1560Completion`). It is
`Thm1560StaticChart` and `Thm1560Completion` with the window `(a, 0)` replaced by `(-∞, 0)`. -/
def Box216GlobalStaticChart (n : ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (c : R.flow.RegularChart) : Prop :=
  c.dim = n ∧ c.times = Iio 0 ∧
    range c.toSpaceTime = {x | x ∈ R.flow.regularPart ∧ (x.time : ℝ) < 0} ∧
    (∃ g : SmoothRiemannianMetric (𝓡 c.dim) c.Carrier, (∀ s ∈ c.times, c.metric s = g) ∧
      ∀ p, metricRicciAt g p = 0) ∧
    Thm1560Completion R.flow c

/-- **The static identification of `R_{<0}` with `ℛ*_X`** (the structure `Box216Star` on the
side of the slab limit `R`, before the transport through the bridge isometry). A space `X`, a
static model `Sm` of `R_{<0}` (`thm1569Neg R`), an open dense `ι : ℛ*_X → X` with
`d|ℛ*_X = d_{g_X}`, (b) `ℛ_{<0} = ℛ*_X × (-∞, 0)` and, in every regular chart of `R.flow`, the
`X`-position of `c(p, s)` does not depend on the negative time `s` (the curves of constant
`X`-position are the integral curves of `∂_𝔱`). Assertion (c) of `Box216Star` follows from these
fields and the local isometry property of regular charts, so it is not a field. -/
structure Box216RowStar (n : ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ))) where
  /-- The space `X`. -/
  X : Type
  /-- Its distance `d`. -/
  [metric : MetricSpace X]
  /-- Its Borel σ-algebra. -/
  [measurable : MeasurableSpace X]
  /-- It is Borel. -/
  [borel : BorelSpace X]
  /-- The static model of `R_{<0}`; `φ_t = Sm.slice t`. -/
  Sm : StaticModel (thm1569Neg R).flow X
  /-- The manifold `ℛ*_X`. -/
  M : Type
  /-- Its topology. -/
  [topology : TopologicalSpace M]
  /-- Its charts, modelled on `ℝⁿ`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  /-- It is a smooth manifold. -/
  [smooth : IsManifold (𝓡 n) ∞ M]
  /-- It is Hausdorff. -/
  [t2 : T2Space M]
  /-- It is σ-compact. -/
  [sigmaCompact : SigmaCompactSpace M]
  /-- The metric `g_X` on `ℛ*_X`. -/
  g : SmoothRiemannianMetric (𝓡 n) M
  /-- The embedding `ℛ*_X → X`. -/
  ι : M → X
  /-- `ℛ*_X` is open. -/
  isOpenEmbedding : IsOpenEmbedding ι
  /-- `ℛ*_X` is dense. -/
  denseRange : DenseRange ι
  /-- `d|ℛ*_X` is the length metric of `g_X`. -/
  edist_eq : ∀ a b : M, edist (ι a) (ι b) = riemannianEDistOf g a b
  /-- (b): `ℛ_{<0} = ℛ*_X × (-∞, 0)`. -/
  regular_iff : ∀ (t : (thm1569Neg R).times) (y : (thm1569Neg R).flow.Slice t),
    (⟨t, y⟩ : (thm1569Neg R).flow.SpaceTime) ∈ (thm1569Neg R).flow.regularPart ↔
      Sm.slice t y ∈ range ι
  /-- (b): in every regular chart the `X`-position is constant along `∂_𝔱` at negative times. -/
  worldline : ∀ (c : R.flow.RegularChart) (p : c.Carrier) (s t : c.times) (hs : (s : ℝ) < 0)
    (ht : (t : ℝ) < 0),
    Sm.slice ⟨s, hs, c.times_subset s.2⟩ (c.slice s p) =
      Sm.slice ⟨t, ht, c.times_subset t.2⟩ (c.slice t p)

attribute [instance] Box216RowStar.metric Box216RowStar.measurable Box216RowStar.borel
  Box216RowStar.topology Box216RowStar.charted Box216RowStar.smooth Box216RowStar.t2
  Box216RowStar.sigmaCompact

/-! ## Children -/

/-- **Child (i): the window charts glue to one static chart of `ℛ_{<0}`.** Source: l.7562
("We may now apply Theorem 15.60 and obtain that `𝒳_{<0}` is static") with Thm 15.60(3),(4) on
every window `(a, 0)`.

*Why true.* (1) For `a < a' < 0` the static charts `c_a`, `c_{a'}` both cover
`ℛ_{(a',0)}`; `R.flow` is `H_n`-concentrated (`IsLimitRowSlabLimit`), so chart transitions are
`∂_𝔱`-preserving slice-wise isometries (Thm 9.12(a), Claim 9.12.1;
`IsHConcentrated.regularPartSpacetime`). Hence the worldlines `s ↦ c_a(p, s)` of different
windows agree on common times. (2) Put `M_∞ := c_{-1}.Carrier` with `g_∞ := ` the static metric
of `c_{-1}`, and for `s < 0` set `c(p, s) := c_a(c_{a,-1}^{-1}(c_{-1,-1}(p)), s)` with any
`a < min(s, -1)`; by (1) this is independent of `a`. It is a regular chart over `(-∞, 0)`: the
open-embedding, local-isometry, heat and conjugate-heat conditions are local in time and hold on
each `(a, 0)` through `c_a`, and every compact `[c, d] ⊂ (-∞, 0)` lies in a window. Its image is
`⋃_a ℛ_{(a,0)} = ℛ_{<0}`, its metric is `g_∞` (Ricci-flat by (3)), and the completion property is
that of the window containing `s`. (3) `dim M_∞ = n`: `ℛ ⊆ ℛ*` (`Cor_RRstar_RR`) and near points
of `ℛ*` the limit is a smooth limit of the `n`-dimensional rows (Theorem 9.31 of Bamler II), so
regular charts there have dimension `n` (invariance of domain); `ℛ_{-1}` is nonempty since it is
dense in `𝒳_{-1} ≠ ∅` (completion property).

*Refute pass.* The only quantitative content is (3); a chart of the wrong dimension cannot meet a
chart of dimension `n` openly, and `ℛ_{-1} ≠ ∅`. The window hypothesis is exactly what
`thm1560_of_rowBridge` returns at `Δ = 4`. -/
def Box216BridgeGlobalChartStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y : ℝ} (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      (∀ a : ℝ, a < 0 → Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧
        ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧ Thm1560Completion R.flow c) →
      ∃ c : R.flow.RegularChart, Box216GlobalStaticChart n R c

/-- **Child (ii)–(iii): the static model.** Source: l.7562–7564 ("an identification
`𝒳_{<0} = X × (-T_∞, 0)` for a static model `(X, d, (ν'_{x;t}))`"), with `eq_K_dt_invariant`
(Thm 15.60(2)) and Theorem 15.28(b) (l.4996).

*Why true.* (ii) Put `X := 𝒳_{-1}`. For `t < 0`, `c_{-1} ∘ c_t^{-1} : c_t(M_∞) → 𝒳_{-1}` is
distance preserving onto a dense set (completion property, `g_t = g_{-1} = g_∞`), and `𝒳_t` is
complete with `c_t(M_∞)` dense, so it extends uniquely to an isometry `φ_t : 𝒳_t → X`. By
construction `φ_t(c(p, t)) = c(p, -1)`, which is the displayed compatibility. (iii) In the chart,
`∂_{t₁} K + ∂_{t₀} K = 0` (`Thm1560KernelIdentity` on the windows) for the smooth kernel
`K(c(p, t₁); c(q, t₀))`, so `K` depends only on `t₁ - t₀`: `σ ↦ K(c(p, t₁ + σ); c(q, t₀ + σ))`
has derivative `0`. Since `ν_{x;s} = K(x; ·) dg_s` on `ℛ_s` (condition (5) of regular charts) and
`ν_{x;s}(𝒮_s) = 0` (the hypothesis, Definition 3.19), `(φ_s)_* ν_{x;s}` depends only on
`(φ_t x, t - s)` for `x ∈ ℛ_t`. For general `x ∈ 𝒳_t` approximate by `x_k ∈ ℛ_t` (dense) and use
`d_{W_1}(ν_{x_k;s}, ν_{x;s}) ≤ d_t(x_k, x)` (metric flows). Define `ν'_{y;τ}` as this measure
for `τ ≥ 0` (at `τ = 0` it is `δ_y`) and `δ_y` for `τ < 0`; the kernel equation holds.

*Refute pass.* On the static flat flow `ℝⁿ × (-∞, 0)` every hypothesis holds and the conclusion
is the Euclidean heat kernel; the null hypothesis is needed: without it `ν_{x;s}` could charge
`𝒮_s`, where the chart gives no time invariance. -/
def Box216BridgeStaticModelStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y : ℝ} (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      (∀ t : R.times, (t : ℝ) < 0 →
        R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) →
      (∀ a : ℝ, a < 0 → Thm1560KernelIdentity R.flow a) →
      ∀ c : R.flow.RegularChart, Box216GlobalStaticChart n R c →
      ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
        (Sm : StaticModel (thm1569Neg R).flow X),
        ∀ (s t : c.times) (hs : (s : ℝ) < 0) (ht : (t : ℝ) < 0) (p : c.Carrier),
          Sm.slice ⟨s, hs, c.times_subset s.2⟩ (c.slice s p) =
            Sm.slice ⟨t, ht, c.times_subset t.2⟩ (c.slice t p)

/-- **Child (iv): `ℛ*_X`.** Source: l.7564–7566 ("there is an open subset `ℛ*_X ⊂ ℛ_X` such
that Assertions (b), (c) hold if we replace `ℛ_X` with `ℛ*_X`. In addition, `ℛ*_X ⊂ X` is dense
and `d|ℛ*_X` is equal to the length metric of `(ℛ*_X, g_X|ℛ*_X)`").

*Why true.* Put `ℛ*_X := M_∞` (charted on `ℝⁿ` through `c.dim = n`), `g_X := g_∞`,
`ι := φ_{-1} ∘ c_{-1}`. `d(ι p, ι q) = d_{-1}(c_{-1} p, c_{-1} q) = d_{g_∞}(p, q)` (completion
property). Dense: `φ_{-1}` is onto and `c_{-1}` has dense range. Open embedding: `c` is an open
embedding into space-time and the natural topology induces the metric topology on slices, so
`c_{-1}` is an open embedding into `𝒳_{-1}`. (b): at `t < 0`, `(t, y) ∈ ℛ` iff
`y ∈ range c_t` (image of `c`) iff `φ_t y ∈ φ_t(range c_t) = range ι` (compatibility). For any
regular chart `c'`, the transition from `c'` to `c` is `∂_𝔱`-preserving (Claim 9.12.1, `R.flow`
is `H_n`-concentrated), so near each negative time `c'(p, s) = c(q, s)` for a fixed `q`, whose
`X`-position `φ_s c(q, s) = ι q` is constant; `c'.times ∩ (-∞, 0)` is an interval, so the
position is constant there.

*Refute pass.* Every field is forced by the global chart and the compatibility; the only
topological input (slice topology = metric topology on open sets of `ℛ`) holds for the natural
topology of metric flows. -/
def Box216BridgeRegularStarStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y : ℝ} (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ c : R.flow.RegularChart, Box216GlobalStaticChart n R c →
      ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (Sm : StaticModel (thm1569Neg R).flow X),
        (∀ (s t : c.times) (hs : (s : ℝ) < 0) (ht : (t : ℝ) < 0) (p : c.Carrier),
          Sm.slice ⟨s, hs, c.times_subset s.2⟩ (c.slice s p) =
            Sm.slice ⟨t, ht, c.times_subset t.2⟩ (c.slice t p)) →
        Nonempty (Box216RowStar n R)

/-- **Child (v): transport through the bridge isometry.** Source: Lem 19.1 and the
identification of `R_{<0}` with `L.limit` (l.7393 ff.), used implicitly at l.7562.

*Why true.* By `subset` and `neg_mem`, the times of `L.limit` and of `R_{<0}` agree as sets
(as in `rowBridgeSolitonTransport`). Set `Sm_L.slice t := (ι.iso.slice t)⁻¹ ≫ S.Sm.slice t` with
the same measures; the kernels are carried by `FlowIsometry.map_kernel`. A flow isometry and a
restriction to an open set of times with the same time set carry regular charts to regular charts
(`RegularChart.mapFlowIsometry`, `liftTimeRestrictionOfLeftAccumulation`), hence regular parts
to regular parts, which gives `regular_iff`. `worldline`: at `s < 0`, take a regular chart `c` of
`L.flow` at `γ s = c(p, s)` (its atlas chart lies in `L.regSpacetime.atlas`,
`IsHConcentrated.regularPartSpacetime_atlas`); pulled back to `R.flow`, the `X`-position of
`c(p, r)` is constant, so `γ r = c(p, r)` for `r` near `s` by injectivity of `Sm_L.slice r`.
`regular_metric`: `ψ := ι⁻¹ ∘ Sm_L.slice s ∘ φ_s` is well defined (`regular_iff`), and
`d_{φ.metric s} = d_s ∘ φ_s = d ∘ Sm_L.slice s ∘ φ_s = d_{g_X} ∘ ψ` near each point (local
isometry of the chart, `edist_eq`). The remaining fields are copied.

*Refute pass.* Nothing beyond the identification is used; the Ricci-flatness of `L` is not
needed (the chart metric is Ricci-flat on the side of `R`). -/
def Box216BridgeTransportStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ))), RowBridgeIdentification L R →
    Box216RowStar n R → Nonempty (Box216Star L)

/-! ## Assembly -/

/-- **`Box216BridgeStarStatement'` over the four children**, with the null singular slices
proved from the binder (`box216_singularSlice_null_of_nullEvery`). -/
theorem box216BridgeStar'_of_children (hG : Box216BridgeGlobalChartStatement)
    (hM : Box216BridgeStaticModelStatement) (hR : Box216BridgeRegularStarStatement)
    (hT : Box216BridgeTransportStatement) : Box216BridgeStarStatement' := by
  intro n _ Δ hΔ3 hcsr hnull Y₀ τ₀ L Y Z hlim φ R C hZ ι _ hwin
  have hnullR : ∀ t : R.times, (t : ℝ) < 0 →
      R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} :=
    fun t ht => box216_singularSlice_null_of_nullEvery hnull finrank_euclideanSpace_fin hcsr hΔ3
      hlim hZ t ht
  obtain ⟨c, hc⟩ := hG Z hlim φ R C hZ fun a ha => ⟨(hwin a ha).1, (hwin a ha).2.2⟩
  obtain ⟨X, _, _, _, Sm, hSm⟩ := hM Z hlim φ R C hZ hnullR (fun a ha => (hwin a ha).2.1) c hc
  obtain ⟨S⟩ := hR Z hlim φ R C hZ c hc X Sm hSm
  exact hT L R ι S

/-- **The unprimed `Box216BridgeStarStatement` from the primed one**, given the binder and
Assumption 15.6 at every dimension, at one fixed `Δ ≥ 3`. -/
theorem box216BridgeStar_of_prime (h' : Box216BridgeStarStatement') (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n Δ)
    (hnull : ∀ (n : ℕ) [NeZero n],
      Thm1528NullSliceEveryStatement.{0, 0} (EuclideanSpace ℝ (Fin n)) n Δ) :
    Box216BridgeStarStatement := by
  intro n _ Y₀ τ₀ L Y Z hlim φ R C hZ ι hRic hwin
  exact h' Δ hΔ (hcsr n) (hnull n) L Z hlim φ R C hZ ι hRic hwin

/-- **`Box216BridgeStarStatement` over the four children**, the binder and Assumption 15.6, at
one fixed `Δ ≥ 3`. -/
theorem box216BridgeStar_of_children (hG : Box216BridgeGlobalChartStatement)
    (hM : Box216BridgeStaticModelStatement) (hR : Box216BridgeRegularStarStatement)
    (hT : Box216BridgeTransportStatement) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n Δ)
    (hnull : ∀ (n : ℕ) [NeZero n],
      Thm1528NullSliceEveryStatement.{0, 0} (EuclideanSpace ℝ (Fin n)) n Δ) :
    Box216BridgeStarStatement :=
  box216BridgeStar_of_prime (box216BridgeStar'_of_children hG hM hR hT) Δ hΔ hcsr hnull

/-- **`Box216BridgeStarStatement` over the four children and Assumption 15.6 alone**, at one fixed
`Δ ≥ 3`: the binder is Lane C's proved Theorem 15.28(b) at every time (`thm1528NullSliceEvery`),
so no nullity hypothesis remains. -/
theorem box216BridgeStar_of_children' (hG : Box216BridgeGlobalChartStatement)
    (hM : Box216BridgeStaticModelStatement) (hR : Box216BridgeRegularStarStatement)
    (hT : Box216BridgeTransportStatement) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n Δ) :
    Box216BridgeStarStatement :=
  box216BridgeStar_of_children hG hM hR hT Δ hΔ hcsr fun _ _ => thm1528NullSliceEvery

end RicciFlow.Bamler.Structure
