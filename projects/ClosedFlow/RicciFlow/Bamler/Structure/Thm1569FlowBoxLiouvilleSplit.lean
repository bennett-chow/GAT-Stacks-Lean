/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowLineSliceVolumeSplit
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit

/-! # CT-3 (b) Liouville for chart flow boxes of `∂_𝔱 - ∇f`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). This file closes (b) `Thm1569FlowBoxLiouvilleStatement'`
(`Thm1569FlowLineSliceVolumeSplit.lean`) over two named children:

* **(b-i) Borel image** `Thm1569FlowBoxImageBorelStatement'` (PROVED here,
  `thm1569FlowBoxImageBorel'`): `Φ` is injective on `V` (uniqueness of flow lines,
  `thm1569FlowsTo_eq`, and injectivity of `c.toSpaceTime`), so `Φ(D)` is Borel for Borel `D ⊆ V`
  (the σ-compact Lusin–Souslin theorem
  `measurableEmbedding_of_continuous_of_injective_of_sigmaCompact` on the open, hence σ-compact,
  subset `V` of the second countable manifold `M'_c`).
* **(b-ii) volume** `Thm1569FlowBoxVolumeStatement'` (open): `|D|_{g_{t₂}} ≤ |Φ(D)|_{g_t}` for
  Borel `D ⊆ V` (metric ODE `Φ^* g_t = (t/t₂) g_{t₂}` and change of variables).

The glue is `thm1569FlowBoxLiouville'_of_children`; `thm1569FlowBoxLiouville'_of_volume`
discharges (b-i).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (b-i) Borel image -/

/-- **A continuous injective map on an open subset of a σ-compact manifold has Borel images**:
for `V ⊆ M` open and `Φ` continuous and injective on `V`, `Φ(D)` is Borel for every Borel
`D ⊆ V`. The manifold is second countable (`ChartedSpace.secondCountable_of_sigmaCompact`) and
locally compact, so the open set `V` is σ-compact, and the restriction of `Φ` to `V` is a
measurable embedding (`measurableEmbedding_of_continuous_of_injective_of_sigmaCompact`). -/
theorem measurableSet_image_of_isOpen_of_continuousOn_injOn {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SigmaCompactSpace M] {N : Type*} [TopologicalSpace N] [T2Space N] {V : Set M}
    {Φ : M → N} (hV : IsOpen V) (hΦ : ContinuousOn Φ V) (hinj : InjOn Φ V) {D : Set M}
    (hDV : D ⊆ V) (hD : MeasurableSet[borel M] D) : MeasurableSet[borel N] (Φ '' D) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M
  have _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  have _ : LocallyCompactSpace V := hV.locallyCompactSpace
  have hemb : MeasurableEmbedding (V.domRestrict Φ) :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      (continuousOn_iff_continuous_domRestrict.1 hΦ) hinj.injective
  have himg : Φ '' D = V.domRestrict Φ '' (((↑) : V → M) ⁻¹' D) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hDV hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg]
  exact hemb.measurableSet_image.2 (measurable_subtype_coe hD)

variable (E) in
/-- **(b-i) Borel image of a chart flow box** (TeX l.5722–5724). In the setting of (b), the flow
map `Φ : M'_c → M'_{c'}` of a chart flow box carries Borel subsets of `V` to Borel sets.

*Why true.* Two points of `V` with the same image flow to the same point at time `t`, so by
uniqueness of flow lines (`thm1569FlowsTo_eq`) they agree at time `t₂`, and `c.toSpaceTime` is
injective; then `measurableSet_image_of_isOpen_of_continuousOn_injOn`. Proved below. -/
def Thm1569FlowBoxImageBorelStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (t t₂ : ℝ), t ≤ t₂ → t₂ < 0 →
          ∀ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
            (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier),
            IsOpen V → ContinuousOn Φ V →
            (∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
              (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))) →
            ∀ D : Set c.Carrier, D ⊆ V → MeasurableSet[borel c.Carrier] D →
              MeasurableSet[borel c'.Carrier] (Φ '' D)

/-- **The flow map of a chart flow box is injective** (uniqueness of flow lines,
`thm1569FlowsTo_eq`, and injectivity of `c.toSpaceTime`). -/
theorem thm1569FlowBox_injOn {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hT : R.times = Iic 0)
    {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) {t t₂ : ℝ} (htt : t ≤ t₂)
    {c : R.flow.RegularChart} {h₂ : t₂ ∈ c.openTimes} {c' : R.flow.RegularChart}
    {h₁ : t ∈ c'.openTimes} {V : Set c.Carrier} {Φ : c.Carrier → c'.Carrier}
    (hflow : ∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
      (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))) :
    InjOn Φ V := by
  intro p hp q hq hpq
  have he : c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩) = c'.toSpaceTime (Φ q, ⟨t, h₁.1⟩) := by
    rw [hpq]
  have h := (thm1569FlowsTo_eq hT hx₀ htt (hflow p hp) (hflow q hq) (Or.inr he)).1
  exact congrArg Prod.fst (c.isOpenEmbedding_toSpaceTime.injective h)

/-- **(b-i) is proved.** -/
theorem thm1569FlowBoxImageBorel' {n Δ : ℕ} : Thm1569FlowBoxImageBorelStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ _ t t₂ htt _ c h₂ c' h₁ V Φ hV hΦ hflow D hDV
    hD
  exact measurableSet_image_of_isOpen_of_continuousOn_injOn (m := c.dim) hV hΦ
    (thm1569FlowBox_injOn hZ.2.1 hx₀ htt (h₂ := h₂) (h₁ := h₁) hflow) hDV hD

/-! ## (b-ii) volume -/

variable (E) in
/-- **(b-ii) the flow of `∂_𝔱 - ∇f` does not decrease volume backwards in time** (TeX
l.5722–5724 with (15.70), TeX l.5585). In the setting of (b), for every Borel `D ⊆ V`,
`|D|_{c^* g_{t₂}} ≤ |Φ(D)|_{c'^* g_t}`.

*Why true.* In charts `Φ` is the time-`t` map of the smooth time-dependent field `-∇f`
(`exists_smooth_timeDependent_localFlow_fd`), a diffeomorphism of `V` onto its image (injective
by (b-i)'s argument). With `∂_𝔱 g = -2 Ric` and (15.70) `Ric + ∇²f = g/(2τ)`, `τ_s = -s`, the
pull-backs `h_s = Φ_s^* g_s` solve `∂_s h_s = -2 Φ_s^*(Ric + ∇²f) = h_s / s`, so
`h_t = (t/t₂) h_{t₂}`; the chart dimension is `n` (`thm1569_regularChart_dim_eq`), so the
Jacobian of `Φ` from `g_{t₂}` to `g_t` is `(t/t₂)^{n/2} ≥ 1` as `t ≤ t₂ < 0`, and the change of
variables formula gives the bound. Est. 200–300 lines; split further into (b-ii-1) the metric
identity `Φ^* g_t = (t/t₂) g_{t₂}` on `V` and (b-ii-2) the change of variables for an injective
smooth map with `Φ^* h ≥ g` between Riemannian manifolds of equal dimension. -/
def Thm1569FlowBoxVolumeStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (t t₂ : ℝ), t ≤ t₂ → t₂ < 0 →
          ∀ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
            (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier),
            IsOpen V → ContinuousOn Φ V →
            (∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
              (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))) →
            ∀ D : Set c.Carrier, D ⊆ V → MeasurableSet[borel c.Carrier] D →
              riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t₂) D ≤
                riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t) (Φ '' D)

/-! ## (b-ii) split: open map, local expansion, change of variables -/

/-- The common setting of the (b-ii) children: the hypotheses of (b) up to the flow box. -/
def Thm1569FlowBoxSetting' (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n Δ : ℕ)
    (P : ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (_x₀ : R.flow.SpaceTime) (t t₂ : ℝ)
      (c : R.flow.RegularChart) (_h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
      (_h₁ : t ∈ c'.openTimes) (_V : Set c.Carrier) (_Φ : c.Carrier → c'.Carrier), Prop) :
    Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (t t₂ : ℝ), t ≤ t₂ → t₂ < 0 →
          ∀ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes) (c' : R.flow.RegularChart)
            (h₁ : t ∈ c'.openTimes) (V : Set c.Carrier) (Φ : c.Carrier → c'.Carrier),
            IsOpen V → ContinuousOn Φ V →
            (∀ p ∈ V, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t t₂
              (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) (c'.toSpaceTime (Φ p, ⟨t, h₁.1⟩))) →
            P R x₀ t t₂ c h₂ c' h₁ V Φ

variable (E) in
/-- **(b-ii-1) the flow map of a chart flow box is open** (TeX l.5722–5724). In the setting of
(b), `Φ` maps open subsets of `V` to open subsets of `M'_{c'}`.

*Why true.* Near `Φ p` (`p ∈ V`) the points of `ℛ_t` flow forward along `∂_𝔱 - ∇f` to time `t₂`
(survivors open, `thm1569_isOpen_survivors`, run forward; joint continuity of the flow map,
`thm1569_flowMap_continuousAt`), landing in `c(U, t₂)` when close enough to `Φ p`
(`U ⊆ V` open, `p ∈ U`); by uniqueness of flow lines (`thm1569FlowsTo_eq`) such a point is
`c'(Φ q, t)` with `q ∈ U`, so `Φ(U)` contains a neighbourhood of `Φ p`. Est. 80–120 lines. -/
def Thm1569FlowBoxOpenMapStatement' (n Δ : ℕ) : Prop :=
  Thm1569FlowBoxSetting'.{u} E n Δ fun _ _ _ _ _ _ _ _ V Φ =>
    ∀ U ⊆ V, IsOpen U → IsOpen (Φ '' U)

variable (E) in
/-- **(b-ii-2) the flow map of a chart flow box expands distances locally** (TeX l.5722–5724
with (15.70), TeX l.5585). In the setting of (b), every `p ∈ V` has a neighbourhood `U ⊆ V`
with `d_{g_{t₂}}(a, b) ≤ d_{g_t}(Φ a, Φ b)` for `a, b ∈ U` (Riemannian distances of the charts).

*Why true.* In charts `Φ` is the time-`t` map of the smooth time-dependent field `-∇f`
(`exists_smooth_timeDependent_localFlow_fd`). With `∂_𝔱 g = -2 Ric` and (15.70)
`Ric + ∇²f = g/(2τ)`, `τ_s = -s`, the pull-backs `h_s = Φ_s^* g_s` solve
`∂_s h_s = -2 Φ_s^*(Ric + ∇²f) = h_s / s`, so `Φ^* g_t = (t/t₂) g_{t₂} ≥ g_{t₂}` as
`t ≤ t₂ < 0`. For `a, b` near `p`, almost minimizing `g_t`-curves from `Φ a` to `Φ b` stay in a
small ball around `Φ p` inside `Φ(V)` (open by (b-ii-1)); their pull-backs by `Φ⁻¹` are no longer
for `g_{t₂}`. Est. 150–200 lines (metric ODE ~100, curve pull-back ~60). -/
def Thm1569FlowBoxExpansionStatement' (n Δ : ℕ) : Prop :=
  Thm1569FlowBoxSetting'.{u} E n Δ fun _ _ t t₂ c _ c' _ V Φ =>
    ∀ p ∈ V, ∃ U ∈ 𝓝 p, U ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (I := 𝓡 c.dim) (c.metric t₂) a b ≤
        riemannianEDistOf (I := 𝓡 c'.dim) (c'.metric t) (Φ a) (Φ b)

/-- **(b-ii-3) generic: a locally distance-expanding open embedding does not decrease volume.**
Let `M`, `N` be smooth manifolds without boundary of the same dimension `m` (`m₁ = m₂`), Hausdorff
and σ-compact, with Riemannian metrics `g`, `h`; let `V ⊆ M` be open and `Φ : M → N` continuous
and injective on `V`, mapping open subsets of `V` to open sets, with every `p ∈ V` having a
neighbourhood `U ⊆ V` on which `d_g(a, b) ≤ d_h(Φ a, Φ b)`. Then `|D|_g ≤ |Φ(D)|_h` for every
Borel `D ⊆ V`.

*Why true.* `Φ` is a homeomorphism of `V` onto the open set `Φ(V)`, and `Φ⁻¹ : Φ(V) → V` is
locally `1`-Lipschitz for the ambient distances. For compact `K ⊆ D`, cover `Φ(K)` by finitely
many such neighbourhoods and apply the nonexpanding image bound
(`riemannianVolumeMeasure_image_le_of_locally_nonexpanding`, after restricting to the open
submanifold `Φ(V)`, whose metric distance agrees locally with that of `N`) to `Φ⁻¹`:
`|K|_g ≤ |Φ(K)|_h ≤ |Φ(D)|_h`; then inner regularity of `|·|_g` on the Borel set `D`. The equal
dimension is needed: `ℝ ↪ ℝ²`, `x ↦ (x, 0)` is isometric and `|Φ(D)| = 0`. Est. 120–180 lines. -/
def RiemannianVolumeLeImageOfLocallyExpandingStatement : Prop :=
  ∀ (m₁ m₂ : ℕ), m₁ = m₂ →
  ∀ (M N : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m₁)) M]
    [IsManifold (𝓡 m₁) ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m₂)) N] [IsManifold (𝓡 m₂) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 m₁) M)
    (h : SmoothRiemannianMetric (𝓡 m₂) N) (V : Set M) (Φ : M → N),
    IsOpen V → ContinuousOn Φ V → InjOn Φ V → (∀ U ⊆ V, IsOpen U → IsOpen (Φ '' U)) →
    (∀ p ∈ V, ∃ U ∈ 𝓝 p, U ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (I := 𝓡 m₁) g a b ≤ riemannianEDistOf (I := 𝓡 m₂) h (Φ a) (Φ b)) →
    ∀ D ⊆ V, MeasurableSet[borel M] D →
      riemannianVolumeMeasure (𝓡 m₁) M g D ≤ riemannianVolumeMeasure (𝓡 m₂) N h (Φ '' D)

/-- **(b-ii) volume over (b-ii-1) open map, (b-ii-2) expansion and (b-ii-3) change of
variables.** Both charts have dimension `n = dim E` at negative regular times
(`thm1569_regularChart_dim_eq`, at a point of `D` and its image); `Φ` is injective on `V`
(`thm1569FlowBox_injOn`). -/
theorem thm1569FlowBoxVolume'_of_children {n Δ : ℕ}
    (hOpen : Thm1569FlowBoxOpenMapStatement'.{u} E n Δ)
    (hExp : Thm1569FlowBoxExpansionStatement'.{u} E n Δ)
    (hCoV : RiemannianVolumeLeImageOfLocallyExpandingStatement.{u}) :
    Thm1569FlowBoxVolumeStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
    c' h₁ V Φ hV hΦ hflow D hDV hD
  rcases D.eq_empty_or_nonempty with hDe | ⟨p, hp⟩
  · rw [hDe, measure_empty]
    exact zero_le
  have hd : c.dim = c'.dim := by
    rw [thm1569_regularChart_dim_eq hlim hZ hW c (p, ⟨t₂, h₂.1⟩) (c.isRegularPoint _ h₂.2) ht₂,
      thm1569_regularChart_dim_eq hlim hZ hW c' (Φ p, ⟨t, h₁.1⟩) (c'.isRegularPoint _ h₁.2)
        (lt_of_le_of_lt htt ht₂)]
  exact hCoV c.dim c'.dim hd c.Carrier c'.Carrier (c.metric t₂) (c'.metric t) V Φ hV hΦ
    (thm1569FlowBox_injOn hZ.2.1 hx₀ htt (h₂ := h₂) (h₁ := h₁) hflow)
    (hOpen hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
      c' h₁ V Φ hV hΦ hflow)
    (hExp hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
      c' h₁ V Φ hV hΦ hflow) D hDV hD

/-! ## The glue -/

/-- **(b) Liouville over (b-i) Borel image and (b-ii) volume.** -/
theorem thm1569FlowBoxLiouville'_of_children {n Δ : ℕ}
    (hBor : Thm1569FlowBoxImageBorelStatement'.{u} E n Δ)
    (hVol : Thm1569FlowBoxVolumeStatement'.{u} E n Δ) :
    Thm1569FlowBoxLiouvilleStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
    c' h₁ V Φ hV hΦ hflow D hDV hD
  exact ⟨hBor hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
      c' h₁ V Φ hV hΦ hflow D hDV hD,
    hVol hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcompat t t₂ htt ht₂ c h₂
      c' h₁ V Φ hV hΦ hflow D hDV hD⟩

/-- **(b) Liouville over (b-ii) volume alone** ((b-i) proved). -/
theorem thm1569FlowBoxLiouville'_of_volume {n Δ : ℕ}
    (hVol : Thm1569FlowBoxVolumeStatement'.{u} E n Δ) :
    Thm1569FlowBoxLiouvilleStatement'.{u} E n Δ :=
  thm1569FlowBoxLiouville'_of_children thm1569FlowBoxImageBorel' hVol

/-- **(b) Liouville over the three (b-ii) children** ((b-i) proved). -/
theorem thm1569FlowBoxLiouville'_of_volumeChildren {n Δ : ℕ}
    (hOpen : Thm1569FlowBoxOpenMapStatement'.{u} E n Δ)
    (hExp : Thm1569FlowBoxExpansionStatement'.{u} E n Δ)
    (hCoV : RiemannianVolumeLeImageOfLocallyExpandingStatement.{u}) :
    Thm1569FlowBoxLiouvilleStatement'.{u} E n Δ :=
  thm1569FlowBoxLiouville'_of_volume (thm1569FlowBoxVolume'_of_children hOpen hExp hCoV)

/-- **CT-2/3 over CT-F, (a) FlowBox and (b-ii) volume.** -/
theorem thm1569CutoffSectionVolume'_of_flowBoxVolume {n Δ : ℕ}
    (hF : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hFB : Thm1569FlowBoxChartStatement'.{u} E n Δ)
    (hVol : Thm1569FlowBoxVolumeStatement'.{u} E n Δ) :
    Thm1569CutoffSectionVolumeStatement'.{u} E n Δ :=
  thm1569CutoffSectionVolume'_of_flowBoxChildren hF hFB (thm1569FlowBoxLiouville'_of_volume hVol)

end RicciFlow.Bamler.Structure
