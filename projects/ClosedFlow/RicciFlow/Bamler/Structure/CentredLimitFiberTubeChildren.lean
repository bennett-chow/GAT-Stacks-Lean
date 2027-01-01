/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationChartBetaProof

/-! # Children of child 7a-3, the tube chart with the complete fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142. Units and pointing as in `CentredLimitFiberSurvivalChildren.lean`: the centre
`(pᵢ, zᵢ)` sits at shifted time `-1/2`, and `x∞ = c₀(q₀, -1/2)`.

The frozen `CentredLimitFiberTubeStatement` (child 7a-3) is closed by
`centredLimitFiberTube_of_children`. The fiber `Σ⁰∞` is read on the slice manifold
`N = SliceManifold R.flow (-1/2) 4` (the `4`-dimensional part of `ℛ_{-1/2}`, with its proved
slice metric `g_N = SliceManifold.metric`): `u = y∞ ∘ val`, `Σ⁰∞` the component of `{u = 0}`
through the point `s₀` over `x∞`. The split follows the docstring of 7a-3.

(i) The uniform floor and completeness of `Σ⁰∞`:
* `SliceSplitIdentitiesStatement` (generic, open): the chart identities of 7a-2 hold on the
  slice manifold (the slice maps are local isometries);
* `CentredLimitSliceFiberFloorStatement` (rows, open): every point of `Σ⁰∞` is a within-`C`
  limit of row points of curvature radius `≥ 1/2` (7a-4 read on the slice manifold);
* `CentredLimitSliceComponentSurvivalStatement` (rows, open; Lane C's component form P2 is not
  committed, so this is our own stand-in, flagged): a uniform `ρ ∈ (0, 1/2)` with relatively
  compact `ρ`-balls about `Σ⁰∞` whose points survive on `(-1/2 - ρ², -1/2 + ρ²)`.

(ii) The tube:
* `ParallelLevelTubeStatement` (generic Riemannian, open): the normal tube `Σ⁰∞ × B²_ρ'` as an
  open set `U` of `N`, with a `1`-Lipschitz retraction onto its fiber `Σ⁰∞`;
* `RetractionProperLevelStatement` (generic metric, open): a closed set with a `1`-Lipschitz
  retraction and uniformly relatively compact `δ`-balls meets every closed ball compactly
  (Hopf–Rinow for the fiber);
* the flow box over `U` (`RegularChart.flowBox`): **proved** here,
  `exists_regularChart_of_sliceOpens_fiber`, generic, as `flowOutTranslationChart`.

The smoothness of `u` on `N` (`contMDiff_sliceManifold_of_charts`) and the zero `u(s₀) = 0`
(the tie at the centres) are proved here.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, a 15.80 Gen file, an all-`φ`/all-`Δ`
hypothesis, `CentredPastRadiusFloor*`, `*WindowCurvatureBound*`, `Enlarged*`, `CurvatureDecay*`,
7a-5 (`CentredLimitHalfRadiusChartStatement`) or single-point forward survival. The only frozen
siblings bound are 7a-2 (`CentredLimitTieIdentitiesStatement`); none binds 7a or its assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Proved generic steps -/

/-- **Smoothness on the slice manifold from the charts.** If `I` is a neighbourhood of `t` and
`g ∘ c(·, t)` is smooth for every regular chart `c` of dimension `n` with `t` an interior chart
time, then `g ∘ val` is smooth on `SliceManifold F t n`. -/
theorem contMDiff_sliceManifold_of_charts {I : Set ℝ} (F : MetricFlow.{u} I) {t : ℝ} {n : ℕ}
    (hIt : I ∈ 𝓝 t) (g : F.SpaceTime → ℝ)
    (hg : ∀ (c : F.RegularChart) (hc : t ∈ c.times), t ∈ interior c.times → c.dim = n →
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => g (c.toSpaceTime (q, ⟨t, hc⟩)))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun z : SliceManifold F t n => g ((z : F.regularPart) : F.SpaceTime)) := by
  rw [SliceManifold.contMDiff_iff_comp_toSliceManifold]
  intro φ ht hn
  have hint : t ∈ interior φ.times := by
    rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hIt]
    exact ht.2
  exact hg φ ht.1 hint hn

/-- **The flow box over a slice tube** (Bamler II Theorem 9.12; generic, as
`flowOutTranslationChart`). Let `F` be `H`-concentrated over an interval `I` with two points,
`(t - ε, t + ε) ⊆ I`, `ε > 0`, and `S` an open set of `SliceManifold F t n` each of whose points
lies at time `t` on a regular chart whose times contain `(t - ε, t + ε)`. A fiber
`{f = 0} ∩ S` that is preconnected and meets every closure of a ball about `s₀` (restricted slice
metric) compactly is carried by a regular chart `c` of dimension `n` over `(t - ε, t + ε)`
through `s₀`, with the same two properties at time `t`. -/
theorem exists_regularChart_of_sliceOpens_fiber {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hI : I.OrdConnected) (hIn : I.Nontrivial) {t ε : ℝ} {n k : ℕ}
    (hε : 0 < ε) (hJI : Ioo (t - ε) (t + ε) ⊆ I) (S : Opens (SliceManifold F t n)) (s₀ : S)
    (hS : ∀ x ∈ S, ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : t ∈ c'.times),
      Ioo (t - ε) (t + ε) ⊆ c'.times ∧
      c'.toSpaceTime (b, ⟨t, h₁⟩) = ((x : F.regularPart) : F.SpaceTime))
    (f : Fin k → F.SpaceTime → ℝ)
    (hpre : IsPreconnected
      {x : S | ∀ a, f a (((x : SliceManifold F t n) : F.regularPart) : F.SpaceTime) = 0})
    (hcpt : ∀ r : ℝ, IsCompact
      ({x : S | ∀ a, f a (((x : SliceManifold F t n) : F.regularPart) : F.SpaceTime) = 0} ∩
        closure (riemannianBallOf ((SliceManifold.metric F t n).restrictOpen S) s₀ r))) :
    ∃ (c : F.RegularChart) (q : c.Carrier) (hq : t ∈ c.times),
      c.dim = n ∧ Ioo (t - ε) (t + ε) ⊆ c.times ∧
      c.toSpaceTime (q, ⟨t, hq⟩) = (((s₀ : SliceManifold F t n) : F.regularPart) : F.SpaceTime) ∧
      IsPreconnected {q' | ∀ a, f a (c.toSpaceTime (q', ⟨t, hq⟩)) = 0} ∧
      ∀ r : ℝ, IsCompact ({q' | ∀ a, f a (c.toSpaceTime (q', ⟨t, hq⟩)) = 0} ∩
        closure (riemannianBallOf (c.metric t) q r)) := by
  have hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hJ : ∀ r ∈ Ioo (t - ε) (t + ε), Ioo (t - ε) (t + ε) ∈ 𝓝[I] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have hsurv : ∀ x ∈ S, Ioo (t - ε) (t + ε) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
    intro x hx r hr
    obtain ⟨c', b, h₁, hc'J, hb⟩ := hS x hx
    have hopen : ∀ s ∈ Ioo (t - ε) (t + ε), s ∈ c'.openTimes := fun s hs =>
      ⟨hc'J hs, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hc'J)⟩
    have hφ : c'.toRegularPartChart ∈ (F.regularPartSpacetime hI hIn hcompat).atlas := ⟨c', rfl⟩
    have h := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) (φ := c'.toRegularPartChart) hφ b
      (hopen _ ht) (hopen r hr)
    have hx' : c'.toRegularPartChart (b, ⟨t, hopen _ ht⟩) = (x : F.regularPart) :=
      Subtype.ext hb
    rw [hx'] at h
    exact h.mem_survivalTimes
  have hmet := SliceManifold.flowBoxMetric_self hI hIn hcompat S
  have hself := RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ
    hsurv ht
  have key : {q' : S | ∀ a, f a ((RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ
      hsurv).toSpaceTime (q', ⟨t, ht⟩)) = 0} =
      {x : S | ∀ a, f a (((x : SliceManifold F t n) : F.regularPart) : F.SpaceTime) = 0} :=
    Set.ext fun q' => forall_congr' fun a =>
      Iff.of_eq (congrArg (fun x => f a x = 0) (hself q'))
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv, s₀, ht, rfl,
    subset_rfl, hself s₀, ?_, fun r => ?_⟩
  · change IsPreconnected {q' : S | ∀ a, f a ((RegularChart.flowBox hI hIn hcompat S
      ordConnected_Ioo hJI hJ hsurv).toSpaceTime (q', ⟨t, ht⟩)) = 0}
    rw [key]
    exact hpre
  · change IsCompact ({q' : S | ∀ a, f a ((RegularChart.flowBox hI hIn hcompat S
      ordConnected_Ioo hJI hJ hsurv).toSpaceTime (q', ⟨t, ht⟩)) = 0} ∩
      closure (riemannianBallOf (SliceManifold.flowBoxMetric hI hIn hcompat S t) s₀ r))
    rw [key, hmet]
    exact hcpt r


/-! ## The children -/

/-- **Child 7a-3(i-a): the chart identities on the slice manifold** (generic; Bamler III
arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7131 read at the slice, `eq_y_infty_identities`;
journal Theorem 9.12(a)). Let `I` be a neighbourhood of `t`, and `f : Fin k → F.SpaceTime → ℝ`
such that on every regular chart `c` of dimension `n` with `t` an interior chart time,
`f ∘ c(·, t)` is smooth with `g'_t`-orthonormal gradients and vanishing Hessian. Then `f ∘ val`
has orthonormal gradients and vanishing Hessian for the slice metric `SliceManifold.metric F t n`.

*Route.* Every slice point is `ι_φ(a)` for its chosen chart `φ = regularChartAt z`, with
`t ∈ φ.openTimes` (hence interior, `I ∈ 𝓝 t`) and `dim φ = n`. The slice map `ι_φ` is a local
diffeomorphism (`isLocalDiffeomorph_toSliceManifold`) and a local isometry
(`localPullMetric_sliceMetric`), with `(f ∘ val) ∘ ι_φ = f ∘ φ(·, t)`. Gradients and Hessians
are natural under local isometries (the gradient through `mfderiv` and `inner_metric_eq`; the
Hessian through the Levi-Civita naturality of `TensorNabla/Naturality`). Size: 200–350.

*Refute verdict.* Not vacuous (static flat `ℝ⁴`, linear `f`). Junk: the identities are only
asserted at genuine slice points for the genuine slice metric; the chart hypothesis is at
interior chart times only, which is all that slice points provide (`I ∈ 𝓝 t`). Quantifier
order: chart hypothesis universal over charts, conclusion pointwise. If `k > n` both sides are
contradictory on nonempty slices and the slice manifold is then empty, so it stays true. -/
def SliceSplitIdentitiesStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial) (t : ℝ)
    (n k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))], I ∈ 𝓝 t →
    ∀ f : Fin k → F.SpaceTime → ℝ,
    (∀ (c : F.RegularChart) (hc : t ∈ c.times), t ∈ interior c.times → c.dim = n →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q, (c.metric t).inner q
          (gradientFun (c.metric t) (fun q' => f a (c.toSpaceTime (q', ⟨t, hc⟩))) q)
          (gradientFun (c.metric t) (fun q' => f b (c.toSpaceTime (q', ⟨t, hc⟩))) q) =
            if a = b then 1 else 0) ∧
        ∀ a q, hessTensorAt (c.metric t) (fun q' => f a (c.toSpaceTime (q', ⟨t, hc⟩))) q = 0) →
    (∀ (c : F.RegularChart) (hc : t ∈ c.times), t ∈ interior c.times → c.dim = n →
      ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => f a (c.toSpaceTime (q, ⟨t, hc⟩)))) →
    haveI := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
    (∀ a b z, (SliceManifold.metric F t n).inner z
      (gradientFun (SliceManifold.metric F t n)
        (fun z' : SliceManifold F t n => f a ((z' : F.regularPart) : F.SpaceTime)) z)
      (gradientFun (SliceManifold.metric F t n)
        (fun z' : SliceManifold F t n => f b ((z' : F.regularPart) : F.SpaceTime)) z) =
          if a = b then 1 else 0) ∧
    ∀ a z, hessTensorAt (SliceManifold.metric F t n)
      (fun z' : SliceManifold F t n => f a ((z' : F.regularPart) : F.SpaceTime)) z = 0

/-- **Child 7a-3(i-b): the fiber floor on the slice manifold** (Bamler III arXiv:2009.03243v2
`RF-30-arxiv-2.tex` line 7141 and the first half of line 7142). With the binders of 7a-3 and the
point `s₀` of `N = SliceManifold R.flow (-1/2) 4` over `x∞`, every point `x'` of the component
`Σ⁰∞` through `s₀` of `{y∞ ∘ val = 0}` is, along a further subsequence `κ''`, a within-`C` limit
of row points `x'ᵢ` with `r_Rm(x'ᵢ, zᵢ) ≥ 1/2`.

*Route.* This is 7a-4 read on the slice manifold instead of one chart. `Σ⁰∞` is a component of
a regular level (orthonormal gradients, child (i-a)), so `RegularLevelSmoothPathStatement`
(generic, `CentredLimitFiberLiftChildren.lean`) joins `s₀` to `x'` by a smooth path `γ` in the
level. The compact `γ([0, 1])` is covered by finitely many slice-chart images with
`-1/2 ∈ openTimes`; their union `S'` is open in `N` and each of its points lies on a chart over
the common window `(-1/2 - ε, -1/2 + ε)` (minimum over the cover). The flow box over `S'`
(`exists_regularChart_of_sliceOpens_fiber`'s construction) is a chart `c` of dimension `4` with
`-1/2` interior, through `x∞`, with `γ([0, 1])` in its fiber component through `s₀`; 7a-4
(`CentredLimitFiberFloorLimitStatement`, bindable) at `c` gives the claim. Size: 250–380.

*Refute verdict.* Not vacuous (flat rows: `Σ⁰∞ = ℝ² × {0}`, the row points are the fiber points,
radius `∞`). Junk: rows are read at time `zᵢ`; `y∞` only at slice points, which are chart points
with `-1/2` interior, where the tie pins it. The restriction to the component through `s₀` is
necessary (other components carry no floor). Quantifier order: `κ''`, `xs` depend on `x'`. -/
def CentredLimitSliceFiberFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ s₀ : SliceManifold R.flow (-1 / 2) 4,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) 4 |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ n, (X (φ (κ (κ' (κ'' n))))).data.M,
        (∀ n, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' n))))).data.S (xs n) (z (φ (κ (κ' (κ'' n))))).time) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          ((x' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child 7a-3(i-c): uniform survival of the floored component** (Bamler III arXiv:2009.03243v2
`RF-30-arxiv-2.tex` line 7142, "hence a uniform `ρ`"; Bamler II `SYNConvParabNbhd`, Theorem
9.58). With the binders of 7a-3, `s₀` over `x∞`, and the fiber floor of child (i-b) at every
point of `Σ⁰∞`: there is `ρ ∈ (0, 1/2)` such that every `ρ`-ball of `N` about a point of `Σ⁰∞` is
relatively compact, and every point of `N` within `ρ` of `Σ⁰∞` lies at time `-1/2` on a regular
chart whose times contain `(-1/2 - ρ², -1/2 + ρ²)`.

**Flag.** This is the component form of forward survival. Lane C's component statement P2
(`CentredLimitComponentForwardSurvivalStatement`) is not in this checkout; this child is our
stand-in and should be reconciled with P2 when it lands. It is stated for the component `Σ⁰∞`
through `x∞` only (whose centre chart `c₀` is over `(-3/2, 0)`), never for a single point with a
radius bound alone (Lane C: no route). 7a-5 is not used.

*Route.* The floor gives the rows' radius `≥ 1/2` along `Σ⁰∞`; Theorem 9.58 gives, for
`A < 1/2`, backward unscathed `P(x'; A, -A²)` with relatively compact `B(x', A)` at each point,
and the component argument (the points of `Σ⁰∞` whose `A`-ball survives forward to `-1/2 + A²`
form an open and closed subset containing `s₀`) the forward half. Take `ρ < A` and charts from
`unscathedChartRealizationK` over `P(x'; A, -A², A²)`, which contain the `ρ`-ball. Size: 300–400
over P2; next split if needed: (a) the backward half and relative compactness; (b) the forward
component argument.

*Refute verdict.* Not vacuous (flat rows; every ball survives on `(-∞, 0)`). Junk: `ρ < 1/2`
keeps the window inside `(-3/4, -1/4) ⊂ (-∞, 0)`; balls and distances are for the genuine slice
metric of `N`. Quantifier order: one `ρ` for all of `Σ⁰∞` (the uniformity the tube needs); the
hypothesis is pointwise on `Σ⁰∞`. -/
def CentredLimitSliceComponentSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ s₀ : SliceManifold R.flow (-1 / 2) 4,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    (∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) 4 |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ n, (X (φ (κ (κ' (κ'' n))))).data.M,
        (∀ n, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' n))))).data.S (xs n) (z (φ (κ (κ' (κ'' n))))).time) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          ((x' : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      (∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) 4 |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
        IsCompact (closure (riemannianBallOf (SliceManifold.metric R.flow (-1 / 2) 4) x' ρ))) ∧
      ∀ z' : SliceManifold R.flow (-1 / 2) 4, (∃ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) 4 |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
        riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) 4) x' z' < ENNReal.ofReal ρ) →
      ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-1 / 2 - ρ ^ 2) (-1 / 2 + ρ ^ 2) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child 7a-3(ii-a): the normal tube of a parallel level** (generic Riemannian; Bamler III
arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142, "the normal exponential map
`Σ⁰∞ × B²_ρ → ℛ_{-1/2}`"). On a Riemannian `d`-manifold, let `f : Fin k → M → ℝ` be smooth with
orthonormal gradients and vanishing Hessians, `x₀` a zero, `Σ` the component of `{f = 0}`
through `x₀`, and `ρ > 0` with every `ρ`-ball about `Σ` relatively compact. Then there are an
open `U ∋ x₀` within `ρ` of `Σ`, whose fiber `{f = 0} ∩ U` is preconnected, a `1`-Lipschitz
retraction `π : U → U` onto that fiber (intrinsic distance of `U`), and `δ > 0` with every
`δ`-ball of `U` about a fiber point relatively compact in `U`.

*Route.* The `∇f_a` are parallel, commuting and Killing; their joint flow `Φ_v` exists for
`|v| < ρ` from `Σ` (flow lines are geodesics of length `|v|` in the relatively compact `ρ`-ball).
`E(x, v) = Φ_v(x)` on `Σ × B^k_ρ'`, `ρ' < ρ`, is a local isometry from the Riemannian product,
injective (`f(E(x, v)) = v`, and the flow back by `-v` is unique), hence an isometry onto an open
`U`; `{f = 0} ∩ U = Σ`, connected. `π = E ∘ (pr₁, 0) ∘ E⁻¹` is `1`-Lipschitz for the product
(= intrinsic, `B^k_ρ'` convex) distance. `Σ` is closed (a component of a closed set) with
uniformly relatively compact `ρ`-balls, hence complete, so `δ = ρ'/2`-balls of `U` about `Σ` are
relatively compact. Size: 300–400 (flows of parallel fields ~150, the product isometry ~150).

*Refute verdict.* Not vacuous (`M = ℝ⁴`, `f` two coordinates, `U` a slab). `k = 0`: `Σ` is the
component of `x₀`, open and closed, `U = Σ`, `π = id`. `k > d`: no point has orthonormal
gradients, so the hypotheses with `x₀` are contradictory. Quantifier order: `U`, `π`, `δ` after
`ρ`; the distance clause is intrinsic to `U`. Junk: `π` is asserted only on `U`. -/
def ParallelLevelTubeStatement : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (f : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (f a) x = 0) →
    ∀ x₀ : M, (∀ a, f a x₀ = 0) → ∀ ρ : ℝ, 0 < ρ →
    (∀ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      IsCompact (closure (riemannianBallOf g x ρ))) →
    ∃ (U : Opens M) (_ : x₀ ∈ U),
      (∀ z ∈ U, ∃ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
        riemannianEDistOf g x z < ENNReal.ofReal ρ) ∧
      IsPreconnected {z : U | ∀ a, f a (z : M) = 0} ∧
      ∃ π : U → U, (∀ z a, f a (π z : M) = 0) ∧ (∀ z : U, (∀ a, f a (z : M) = 0) → π z = z) ∧
        (∀ z z', riemannianEDistOf (g.restrictOpen U) (π z) (π z') ≤
          riemannianEDistOf (g.restrictOpen U) z z') ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : U, (∀ a, f a (z : M) = 0) →
          IsCompact (closure (riemannianBallOf (g.restrictOpen U) z δ))

/-- **Child 7a-3(ii-b): a retract with uniformly compact balls is proper** (generic; Hopf–Rinow
for the fiber, Bamler III arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142, "complete"). On a
Riemannian manifold `M`, let `F` be closed with a `1`-Lipschitz retraction `π : M → F` (intrinsic
distance) and `δ > 0` with every `δ`-ball about a point of `F` relatively compact. Then `F` meets
the closure of every ball about a point of `F` in a compact set.

*Route.* `K_r = F ∩ {d(x₀, ·) ≤ r}` is closed (`d(x₀, ·)` is continuous). Induction in steps
`δ/3`: for `x ∈ K_{r+δ/3}` take a curve from `x₀` of length `< d(x₀, x) + δ/3` and a point `w`
on it with `d(x₀, w) = r` (intermediate values), so `d(w, x) < 2δ/3`; `π w ∈ K_r` and
`d(π w, x) ≤ d(w, x)`. Cover the compact `K_r` by finitely many `δ/3`-balls about `yᵢ ∈ K_r`;
then `K_{r+δ/3} ⊆ ⋃ closure B(yᵢ, δ)`, compact; and `closure B(x₀, r) ⊆ {d ≤ r}`.
Size: 200–350 (the curve point selection ~120, the induction ~100).

*Refute verdict.* Not vacuous (`M = ℝ⁴`, `F` a plane, `π` the orthogonal projection). `r ≤ 0`:
the ball is empty. Points at infinite distance are never in the closures. Junk: none; the
Lipschitz bound is for the intrinsic (length) distance of `M`, which the curve argument needs.
Quantifier order: `δ` uniform over `F`, then `x₀ ∈ F` and all `r`. -/
def RetractionProperLevelStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M) (F : Set M),
    IsClosed F → ∀ π : M → M, (∀ z, π z ∈ F) → (∀ z ∈ F, π z = z) →
    (∀ z z', riemannianEDistOf g (π z) (π z') ≤ riemannianEDistOf g z z') →
    ∀ δ : ℝ, 0 < δ → (∀ z ∈ F, IsCompact (closure (riemannianBallOf g z δ))) →
    ∀ x₀ ∈ F, ∀ r : ℝ, IsCompact (F ∩ closure (riemannianBallOf g x₀ r))

/-! ## The assembly -/

/-- **Child 7a-3 (`CentredLimitFiberTubeStatement`) over its children.** The point `s₀` of the
slice manifold over `x∞` is the slice of `c₀`; `y∞(s₀) = 0` is the tie at the centres along
`κ ∘ κ'` (`centredSplitCoord_self`). `u = y∞ ∘ val` is smooth on `N`
(`contMDiff_sliceManifold_of_charts`, the tie) with the identities of child (i-a) (fed by 7a-2).
Child (i-b) gives the floor along `Σ⁰∞`, child (i-c) the uniform `ρ`; child (ii-a) the tube `U`
with its retraction, child (ii-b) the compactness on `U`. The flow box over `U` with times
`(-1/2 - ρ², -1/2 + ρ²)` (`exists_regularChart_of_sliceOpens_fiber`, for the `H`-concentrated
limit) is the chart. -/
theorem centredLimitFiberTube_of_children
    (hid : CentredLimitTieIdentitiesStatement.{u} E)
    (hslice : SliceSplitIdentitiesStatement.{u})
    (hfl : CentredLimitSliceFiberFloorStatement.{u} E)
    (hsv : CentredLimitSliceComponentSurvivalStatement.{u} E)
    (htube : ParallelLevelTubeStatement.{u})
    (hprop : RetractionProperLevelStatement.{u}) :
    CentredLimitFiberTubeStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT
  obtain ⟨hI, hIn, -⟩ := iic_zero_window_facts hlim.2.1
  have hIt : R.times ∈ 𝓝 (-1 / 2 : ℝ) := by
    rw [hlim.2.1]
    exact Iic_mem_nhds (by norm_num)
  have hint₀ : (-1 / 2 : ℝ) ∈ interior c₀.times :=
    interior_mono hc₀t (by rw [interior_Ioo]; constructor <;> norm_num)
  have hop₀ : (-1 / 2 : ℝ) ∈ c₀.openTimes :=
    ⟨hq₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint₀)⟩
  let s₀ : SliceManifold R.flow (-1 / 2) 4 := c₀.toSliceManifold hop₀ hc₀d q₀
  have hs₀ : ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) =
      c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) := rfl
  have hzero : ∀ a, yfun a ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = 0 := by
    intro a
    rw [hs₀]
    obtain ⟨-, htc⟩ := hT c₀ hq₀ hint₀ hc₀d
    refine tendsto_nhds_unique (htc q₀ _ (hconv.comp hκ') a) ?_
    simp only [Function.comp_apply, centredSplitCoord_self]
    exact tendsto_const_nhds
  have hsm : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z' : SliceManifold R.flow (-1 / 2) 4 =>
      yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) := fun a =>
    contMDiff_sliceManifold_of_charts R.flow hIt (yfun a) fun c hc hint hcd =>
      (hT c hc hint hcd).1 a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  have := SliceManifold.sigmaCompactSpace (F := R.flow) (t := (-1 / 2 : ℝ)) (n := 4) hI hIn
  obtain ⟨hON, hHess⟩ := hslice R.flow hI hIn (-1 / 2) 4 2 hIt yfun
    (fun c hc hint hcd => hid hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd)
    (fun c hc hint hcd => (hT c hc hint hcd).1)
  have hfloor := hfl hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' yfun hT s₀ hs₀
  obtain ⟨ρ, hρ, hρ2, hcb, hsurv⟩ := hsv hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT s₀ hs₀ hfloor
  obtain ⟨U, hx₀, hnb, hpre, π, hπ0, hπfix, hπlip, δ', hδ', hball⟩ :=
    htube 4 2 (SliceManifold R.flow (-1 / 2) 4) (SliceManifold.metric R.flow (-1 / 2) 4)
      (fun a z' => yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) hsm hON hHess s₀
      hzero ρ hρ hcb
  have hclosed : IsClosed {z' : U | ∀ a, yfun a
      (((z' : SliceManifold R.flow (-1 / 2) 4) : R.flow.regularPart) : R.flow.SpaceTime) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a =>
      isClosed_eq ((hsm a).continuous.comp continuous_subtype_val) continuous_const
  have hcpt := hprop 4 U ((SliceManifold.metric R.flow (-1 / 2) 4).restrictOpen U) _ hclosed π
    hπ0 hπfix hπlip δ' hδ' hball ⟨s₀, hx₀⟩ hzero
  have hJI : Ioo (-1 / 2 - ρ ^ 2) (-1 / 2 + ρ ^ 2) ⊆ R.times := by
    rw [hlim.2.1]
    intro r hr
    have : ρ ^ 2 < 1 / 4 := by nlinarith
    exact show r ≤ 0 by linarith [hr.2]
  obtain ⟨c, q, hq, hcd, hct, hcx, hcpre, hccpt⟩ := exists_regularChart_of_sliceOpens_fiber R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hI hIn (pow_pos hρ 2) hJI U ⟨s₀, hx₀⟩
    (fun x hx => hsurv x (hnb x hx)) yfun hpre hcpt
  have hρ0 := pow_pos hρ 2
  refine ⟨c, q, hq, hcd, interior_mono hct ?_, hcx.trans hs₀, hcpre, hccpt⟩
  rw [interior_Ioo]
  constructor <;> linarith

end RicciFlow.Bamler.Structure
