/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureSliceAnchorAlong2
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCaptureStatic
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceChartFloorProof

/-! # 3b-1′′, 3b′′ and the forward slab over glued maps tied to the convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7183–7298; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`.

**Add-only re-freeze.** 3b-1′ `WeakBckwdsDevCaptureSliceAnchorStatement` and 3b′
`WeakBckwdsDevForwardSlabCaptureStatement'` (with `Dg : LimitRowSpacetimeMapsAlong'`) are
**superseded on-route** by `WeakBckwdsDevCaptureSliceAnchorStatement''` and
`WeakBckwdsDevForwardSlabCaptureStatement''` (with `Dg : LimitRowSpacetimeMapsAlong''`); the
statements are otherwise verbatim. The old files are unchanged.

* `weakBckwdsDevCaptureSliceAnchor''_of_children`: 3b-1′′ over the floor child
  `WeakBckwdsDevSliceChartFloorStatement` and the capture′′ `LimitRowFloorSliceCaptureStatement''`.
* `weakBckwdsDevForwardSlabCapture''_of_static`: 3b′′ over 3b-1′′ and the static child
  `WeakBckwdsDevCaptureStaticLimitStatement`, through the proved persistence and tube of
  `WeakBckwdsDevForwardSlabCaptureStatic.lean` (the tube reads only the `Along'` part).
* `weakBckwdsDevSlab_nonempty_mapsAlong''`: the adapter. The forward-slab consumer's glued maps
  come from the proved `limitRowSpacetimeWholeSequence'`, which yields
  `LimitRowSpacetimeMapsAlong''`; the consumer no longer forgets `point_tendsto`.
* `weakBckwdsDevForwardSlab_of_sliceChildren''`: (3A) `WeakBckwdsDevForwardSlabStatement` over
  child 2, (AP2), 3b′′ and child 4, as `weakBckwdsDevForwardSlab_of_sliceChildren`.
* `weakBckwdsDevForwardSlab_of_staticAlong2`: (3A) with every open input named (child 2,
  (AP2), child 4, the static child, the curvature floor child and the two capture children).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder of any statement
here; neither `ℛ = ℛ*` nor an endpoint radius floor is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 3b-1′′ -/

variable (E) in
/-- **3b-1′′**: `WeakBckwdsDevCaptureSliceAnchorStatement` verbatim with
`Dg : LimitRowSpacetimeMapsAlong''`. Supersedes 3b-1′ on-route.

*Refute verdict.* Not vacuous: static flat rows, `L` the flat slice limit, `R` the static flat
limit, `Dg` the identity coordinates (`point_tendsto` holds), `Q` a compact flat slab over
`closure V` and `[-2, -1]`. No trivial witness: `closure V ∋ x₀`. Times:
`tᵢ - Tᵢ ∈ [-2, -1]`. Off-axis: `closure V` is compact in the open sector. -/
def WeakBckwdsDevCaptureSliceAnchorStatement'' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hs₀ : -L.age ∈ c₀.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c₀.toSpaceTime (q₀, ⟨-L.age, hs₀⟩)) →
    ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V, ∃ y' ∈ Q,
        (y'.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

/-- **3b-1′′ over the floor child and the capture′′**, the proof of
`weakBckwdsDevCaptureSliceAnchor_of_children` with the capture′′. Conditional on both. -/
theorem weakBckwdsDevCaptureSliceAnchor''_of_children
    (hfl : WeakBckwdsDevSliceChartFloorStatement.{u} E)
    (hcap : LimitRowFloorSliceCaptureStatement''.{u} E) :
    WeakBckwdsDevCaptureSliceAnchorStatement''.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L _ _ _ ξ hξ θ₀ _ _ _ _ _ _ V _ _ _ hcl hsub hD φ R
    C hlim M hlt hS hI hIn hcompat Dg κ hκ _ _ _ _
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨ρ, hρ, hev⟩ := hfl n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  have hφ : StrictMono φ := hlim.1
  have hage : Tendsto (fun k => (X (L.subsequence (ξ (φ k)))).time -
      t (L.subsequence (ξ (φ k)))) atTop (𝓝 L.age) :=
    L.age_converges.comp (hξ.comp hφ).tendsto_atTop
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := hcap Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim
    M hlt hS hI hIn hcompat Dg L.age ρ hρ _ hage (fun k => ht _)
  refine ⟨Q, hQc, hQs, hQt, ?_⟩
  filter_upwards [hκ.tendsto_atTop.eventually (hφ.tendsto_atTop.eventually hev),
    hκ.tendsto_atTop.eventually hQev] with k h1 h2 w hw
  obtain ⟨y', hy'Q, hy't, hy'm⟩ := h2 _ (h1 w hw)
  exact ⟨y', hy'Q, by rw [hy't]; ring, hy'm⟩

/-! ## 3b′′ -/

variable (E) in
/-- **3b′′**: `WeakBckwdsDevForwardSlabCaptureStatement'` verbatim with
`Dg : LimitRowSpacetimeMapsAlong''`. Supersedes 3b′ on-route.

*Refute verdict.* As for 3b′: not vacuous (static flat rows, `Dg` the identity coordinates,
`Kₘ` a compact flat slab over `closure V` and `[-2, t₂]`); `N = 0` fails since `closure V ∋ x₀`;
`t₂ < 0`, so the slice `0` is never read. -/
def WeakBckwdsDevForwardSlabCaptureStatement'' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hs₀ : -L.age ∈ c₀.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c₀.toSpaceTime (q₀, ⟨-L.age, hs₀⟩)) →
    ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (N : ℕ) (c : Fin N → R.flow.RegularChart) (a b : Fin N → ℝ)
      (K : Fin N → Set R.flow.SpaceTime),
      (∀ m, Icc (a m) (b m) ⊆ interior (c m).times) ∧ (∀ m, b m < 0) ∧
      (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat) ∧
      (∀ m, ∀ y' ∈ K m, ∃ (q' : (c m).Carrier) (s : ℝ) (hs : s ∈ (c m).times),
        s ∈ Icc (a m) (b m) ∧ y' = (c m).toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V,
        ∀ s ∈ Icc (t (L.subsequence (ξ (φ (κ k)))))
          ((X (L.subsequence (ξ (φ (κ k))))).time + t₂),
        ∃ m, ∃ y' ∈ K m, (y'.time : ℝ) = s - (X (L.subsequence (ξ (φ (κ k))))).time ∧
          Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

/-- **3b′′ over 3b-1′′ and the static child**, the proof of
`weakBckwdsDevForwardSlabCapture'_of_staticPersistence` with the tube read on the `Along'` part
of `Dg`. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture''_of_static
    (hsl : WeakBckwdsDevCaptureSliceAnchorStatement''.{u} E)
    (hst : WeakBckwdsDevCaptureStaticLimitStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement''.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv t₂ ht₂
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := hsl n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ
    θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg
    κ hκ c₀ q₀ hs₀ hconv
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hev⟩ :=
    weakBckwdsDevCaptureTube_of_staticPersistence
      (weakBckwdsDevCaptureStaticPersistence_of_staticLimit hst) n hdim h2n Y X D ε y U ψ h t L
      ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs hQt
      t₂ ht₂
  refine ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, ?_⟩
  filter_upwards [hQev, hκ.tendsto_atTop.eventually hev] with k hk1 hk2 w hw s hs
  obtain ⟨y₁, hy₁Q, hy₁t, hy₁m⟩ := hk1 w hw
  obtain ⟨m, y', hy'K, hy't, hy'm⟩ := hk2 y₁ hy₁Q (s - (X (L.subsequence (ξ (φ (κ k))))).time)
    ⟨by rw [hy₁t]; linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨m, y', hy'K, hy't, hy'm.trans hy₁m⟩

/-! ## The adapter: the consumer's glued maps carry `point_tendsto` -/

/-- **The glued maps along the whole sequence, tied to the convergence.** The proved
`limitRowSpacetimeWholeSequence'` over Lane C's proved `limitRowGlueMapsCoreTendsto'` and
`limitRowGlueFloorsWorldline` (through `limitRowSpacetimeGlueAlongTendsto_of_core`) yields
`LimitRowSpacetimeMapsAlong''` along `id`; this is the construction of the forward-slab consumer
`weakBckwdsDevForwardSlab_pastCoreSlice`, without `nonempty_toPrime`. -/
theorem limitRowSlab_nonempty_mapsAlong'' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hlim : IsLimitRowSlabLimit Z φ R C) {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < -3)
    (hS : Setting (limitRowWindow Z φ R M (-3)) (limitRowWindowCorrespondence Z φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M (-3) o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M (-3) o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-3))) :
    Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M (-3) hI hIn hcompat id) := by
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  exact limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hlim (-3) M hlt hS hI hIn
    hcompat fun σ hσ' => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y Z htol φ R C hlim (-3) M hlt hS hI hIn hcompat σ
        hσ'
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩

/-! ## The past slab from the slice anchor -/

/-- **The past slab along a further subsequence**, over child 2, (AP2), (3b′′), the proved
slice density (AP1) and Lane C's proved 9a-2: `weakBckwdsDevForwardSlab_pastCoreSlice` with the
glued maps kept as `LimitRowSpacetimeMapsAlong''` (`limitRowSlab_nonempty_mapsAlong''`). -/
theorem weakBckwdsDevForwardSlab_pastCoreSlice''
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (h3b' : WeakBckwdsDevForwardSlabCaptureStatement''.{u} E)
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n) {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitConeLimitGen n (n - 2) 1 X y t)
    {Rd : ℝ} {x' : ∀ i, (X i).data.M}
    (hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {θ₀ : L.Link} {x₀ : L.Limit} {z : ℕ → L.Limit}
    (hsec : x₀ ∈ L.sector θ₀) (hz : Tendsto z atTop (𝓝 x₀))
    (hch : ∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) (z j) = x' (L.subsequence (ξ j)))
    (hcurv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η)
    {V : Set L.Limit} (hVo : IsOpen V) (hVc : IsPreconnected V) (hx₀ : x₀ ∈ V)
    (hcl : IsCompact (closure V)) (hsub : closure V ⊆ L.sector θ₀)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, ∀ w ∈ closure V,
      ∀ s ∈ Icc (t (L.subsequence (ξ (φ k)))) ((X (L.subsequence (ξ (φ k)))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ k)))) s (L.chart (ξ (φ k)) w) ≤ η := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ, hφ, Rf, C, hlim⟩ :=
    limitRowSubseqSlabLimit Y (weakBckwdsDevSlabRows h L hξ hD) htol id strictMono_id
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-3)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  -- the slice density (AP1, proved) and the slice anchor (AP2)
  obtain ⟨δ, hδ, hden⟩ := weakBckwdsDevAnchorPaper_sliceDensity h ht L hξ hz hch
  obtain ⟨κ, hκ, c₀, q₀, hs₀, hconv⟩ := hAP2 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ
    hcurv δ hδ hden hD (id ∘ φ) Rf C hlim
  -- the capture (3b′′)
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hcov⟩ :=
    h3b' n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc
      hx₀ hcl hsub hD (id ∘ φ) Rf C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv t₂ ht₂
  -- flatness (child 2) and Lane C's 9a-2 on each piece
  have hsm : ∀ m, ∀ᶠ k in atTop, ∀ y' ∈ K m,
      Real.sqrt (normSq0S ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)))
        (Dg.map k y') 4
        ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.rm04
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)) (Dg.map k y')))
        ≤ η := fun m =>
    limitRowFlatImageCurvatureSmall Y (weakBckwdsDevSlabRows h L hξ hD) htol (id ∘ φ) Rf C hlim
      (-3) M hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' (c m) (a m) (b m) (hint m)
      (fun s hs q' => h2 n hdim h2n Y _ _ _ _ _ _ (h.comp (L.strictMono.comp hξ).tendsto_atTop)
        hD (id ∘ φ) Rf C hlim (c m) s (hint m hs) (by linarith [hs.2, hb0 m]) q')
      (K m) (hK m) (hKstar m) (hKchart m) η hη
  have hall := Filter.eventually_all.2 hsm
  refine ⟨fun k => (id ∘ φ) (κ k), (strictMono_id.comp hφ).comp hκ, ?_⟩
  filter_upwards [hcov, hκ.tendsto_atTop.eventually hall] with k hk hk2 w hw s hs'
  obtain ⟨m, y', hy'K, hy't, hy'map⟩ := hk w hw s hs'
  have hb := hk2 m y' hy'K
  have e : (weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) (κ k))).T + (y'.time : ℝ) = s := by
    rw [hy't]
    change (X (L.subsequence (ξ ((id ∘ φ) (κ k))))).time + _ = _
    ring
  rw [e] at hb
  change Real.sqrt (normSq0S ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.metric s)
    (Dg.map (κ k) y') 4
    ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.rm04 s (Dg.map (κ k) y'))) ≤ η at hb
  rw [hy'map] at hb
  exact hb

/-! ## The closure -/

/-- **`WeakBckwdsDevForwardSlabStatement` (3A) over child 2, (AP2), (3b′′) and child 4**, with
the proved slice density (AP1); no (AP3) and no anchor at a time in `(-1, 0)`. The past slab
for every admissible `V'` by the sub-subsequence principle over
`weakBckwdsDevForwardSlab_pastCoreSlice''`; the final window by child 4. -/
theorem weakBckwdsDevForwardSlab_of_sliceChildren''
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (h3b' : WeakBckwdsDevForwardSlabCaptureStatement''.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub
  have hpast : ∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' →
      IsCompact (closure V') → closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
    intro V' hV'o hV'c hx₀' hcl' hsub' t₂ ht₂ η hη
    have hdom : ∀ᶠ j in atTop, closure V' ⊆ L.domain (ξ j) :=
      hξ.tendsto_atTop.eventually (L.exhausts _ hcl')
    have hrm : ∀ᶠ j in atTop, ∀ w ∈ closure V',
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
      refine eventually_of_forall_strictMono_subseq fun κ₀ hκ₀ => ?_
      have hσ0 : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
        (L.strictMono.comp (hξ.comp hκ₀)).tendsto_atTop
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp (hσ0.eventually (h.window_tendsto.eventually_gt_atTop 1))
      have hshift : StrictMono fun k => κ₀ (k + N₀) := fun a b hab => hκ₀ (by omega)
      have hshiftT : Tendsto (fun k => κ₀ (k + N₀)) atTop atTop := hshift.tendsto_atTop
      obtain ⟨φ, hφ, hev⟩ := weakBckwdsDevForwardSlab_pastCoreSlice'' h2 hAP2 h3b' hdim h2n h ht
        L hdist (hξ.comp hshift) hsec (hz.comp hshiftT) (hshiftT.eventually hch)
        (fun η hη => hshiftT.eventually (hcurv η hη)) hV'o hV'c hx₀' hcl' hsub'
        (fun k => hN₀ (k + N₀) (by omega)) ht₂ hη
      exact ⟨fun k => φ k + N₀, fun a b hab => Nat.add_lt_add_right (hφ hab) N₀, hev⟩
    filter_upwards [hdom, hrm] with j hj1 hj2 w hw
    exact ⟨hj1 hw, hj2 w hw⟩
  intro η hη
  obtain ⟨τ, hτ, hfin⟩ := h4 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec
    hz hch hcurv V hVo hVc hx₀ hcl hsub hpast η hη
  have hp := hpast V hVo hVc hx₀ hcl hsub (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ η hη
  filter_upwards [hp, hfin] with j hj1 hj2 w hw
  refine ⟨(hj1 w hw).1, fun s hs => ?_⟩
  by_cases hsτ : s ≤ (X (L.subsequence (ξ j))).time + -τ
  · exact (hj1 w hw).2 s ⟨hs.1, hsτ⟩
  · exact hj2 w hw s ⟨by linarith [not_le.mp hsτ], hs.2⟩

/-- **(3A) over the `Along''` route, with every open input named.** The forward slab
`WeakBckwdsDevForwardSlabStatement` over child 2, (AP2), child 4, the static child, the
curvature floor child (`WeakBckwdsDevSliceChartFloorProof.lean`; its potential sibling is proved)
and the two varying-age capture children (`WeakBckwdsDevCaptureSliceAnchorAlong2.lean`).
Conditional on these seven. -/
theorem weakBckwdsDevForwardSlab_of_staticAlong2
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E)
    (hst : WeakBckwdsDevCaptureStaticLimitStatement.{u} E)
    (hcv : WeakBckwdsDevSliceChartCurvFloorStatement.{u} E)
    (hclose : LimitRowFloorPointsCloseVaryingStatement.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureVaryingStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E :=
  weakBckwdsDevForwardSlab_of_sliceChildren'' h2 hAP2
    (weakBckwdsDevForwardSlabCapture''_of_static
      (weakBckwdsDevCaptureSliceAnchor''_of_children
        (weakBckwdsDevSliceChartFloor_of_curvFloor hcv)
        (limitRowFloorSliceCapture''_of_children hclose hslice)) hst) h4

end RicciFlow.Bamler.Structure
