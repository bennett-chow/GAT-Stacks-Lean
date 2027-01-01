/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorPaperChildren

/-! # The capture (3b′) anchored at the slices, and the forward slab without (AP3)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7183–7298, in particular Claim `Cl_x_pp_no_expansion` (lines 7240–7242) and lines 7292–7296;
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

**OFF-ROUTE.** The frozen anchor (3a) `WeakBckwdsDevForwardSlabAnchorStatement` and the frozen
capture (3b) `WeakBckwdsDevForwardSlabCaptureStatement` (`WeakBckwdsDevForwardSlabChildren.lean`)
are off-route for the forward slab (3A): both anchor at a time `s₀ ∈ (-1, 0)`, which the paper
never produces (its anchor is the slice time `t* ∈ [-2, -1]`), and reaching `s₀` needs (AP3)
`WeakBckwdsDevAnchorPaperForwardStatement`. They are kept, unedited, for their existing
consumers; the route for (3A) is `weakBckwdsDevForwardSlab_of_sliceChildren` below.

**The capture (3b′).** `WeakBckwdsDevForwardSlabCaptureStatement'` is the frozen (3b) with the
anchor hypothesis replaced by the output of (AP2) `WeakBckwdsDevAnchorPaperSliceLimitStatement`:
the points `x'ᵢ` at the relative slice times `tᵢ - Tᵢ` converge within `C` to a regular point at
the slice age `-L.age ∈ [-2, -1]`. The conclusion is that of (3b) verbatim.

**The closure.** `weakBckwdsDevForwardSlab_of_sliceChildren` proves (3A) over child 2, (AP2),
(3b′) and child 4, with the proved slice density (AP1) `weakBckwdsDevAnchorPaper_sliceDensity`,
Lane C's proved `limitRowFlatImageCurvatureSmall` (9a-2) and the proved glued maps. No (AP3).
The consumer never needs a time in `(-1, 0)`: the anchor is only passed on to the capture.

**What survives of the (3b) sub-tree.** The assembly `weakBckwdsDevForwardSlabCapture_of_children`
splits (3b) into the slice identification 3b-1 (`WeakBckwdsDevCaptureSliceStatement`, which reads
the anchor) and the forward tube 3b-2 (`WeakBckwdsDevCaptureTubeStatement`, anchor-free). The
same split applies to (3b′) with a slice-anchored 3b-1; 3b-2 and its reductions
(`WeakBckwdsDevCaptureTubeForwardChart*`, `WeakBckwdsDevSurvivalFloorExit`) are unchanged by the
re-anchoring. That split is **not** taken here: 3b-2 is the forward persistence of compact
subsets of `ℛ*` at times in `[-2, -1]` up to `t₂ ∈ (-1, 0)`, and its existing reduction ends in
the endpoint radius floor `WeakBckwdsDevSurvivalFloorExitStatement` (the analogue of
`CodimTwoWorldlineEndpointRadiusFloorStatementGen`) together with
`Thm1560KernelIdentityStatement`. (3b′) is left open as one child.

**Why (3b′) needs forward persistence.** Its conclusion gives points of `ℛ*` at every relative
time `σ ∈ [tᵢ - Tᵢ, t₂]` whose glued images are the row points `chart w`; for `σ > -1` these are
regular limit points strictly after the anchor slice. Producing them needs either the forward
persistence of the anchor's neighbourhood in `ℛ*` (3b-2; the paper's line 7292–7293, "the flow
of `∂_𝔱` on `ℛ` is a Riemannian isometry", from the static splitting
`ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋` of line 7199) or curvature control of the rows forward of the slice,
which is (3A) itself. Re-anchoring at the slices removes (AP3) but not this.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` input is a binder; neither `ℛ = ℛ*` nor
`ℛ* ⊆ ℛ` is assumed.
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

/-! ## The slice-anchored capture -/

variable (E) in
/-- **Child (3b′): the forward chart images are captured by the glued maps, from a slice
anchor** (Bamler III, lines 7240–7242 and 7292–7295; Bamler II Theorem 9.31 (a)–(c)). In the
context of (3A), with windows `D > 1` along `L.subsequence ∘ ξ`, an `𝔽`-limit `(φ, R, C)` of
the limit rows along `L.subsequence ∘ ξ`, the window `(-3, 0)` with its `Setting`, glued maps
`Dg` along the whole sequence, and the **slice anchor** of (AP2) along `κ` (the points `x'ᵢ` at
the relative slice times `tᵢ - Tᵢ` converge within `C` to `c₀(q₀, -L.age)`): for every
`t₂ ∈ (-1, 0)` there are finitely many regular charts `cₘ`, closed intervals `[aₘ, bₘ]` interior
to their times with `bₘ < 0`, and compact sets `Kₘ ⊆ ℛ*` of chart points of `cₘ` at times in
`[aₘ, bₘ]`, such that eventually in `k` every row point `chart w`, `w ∈ closure V`, at every row
time `s ∈ [tᵢ, Tᵢ + t₂]` is `Dg.map (κ k) y'` for some `y' ∈ Kₘ` at the shifted time `s - Tᵢ`
(`i = L.subsequence (ξ (φ (κ k)))`).

*Why true (route).* (i) At the slice: the chart identity at `zⱼ → x₀`, the slice anchor and
`metric_converges` near the slices embed `closure V` isometrically in `ℛ_{-L.age}` as a compact
set at positive distance from the axis (paper, lines 7292–7295 with `U* ∋ x''∞`); the slice
identification is 3b-1 with the anchor at the slice, where it is read. (ii) Forward: the limit
is static on `ℛ` with `ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋` (line 7199), so the `∂_𝔱`-tube of that compact
set over `[-L.age, t₂]` is compact in `ℛ ⊆ ℛ*` (`limitRowRegularStar`); this is 3b-2
(`WeakBckwdsDevCaptureTubeStatement`), the forward persistence, open. (iii) Exact preimages as in
3b-2.

*Refute verdict.* Not vacuous: static flat rows (flat tori of growing size), `x'ᵢ` the
basepoints, `L` the flat slice limit, `R` the static flat limit; then every hypothesis holds and
`Kₘ` a compact flat slab over `closure V` and `[-2, t₂]` is a witness. No trivial witness:
`closure V ∋ x₀` and `[tᵢ, Tᵢ + t₂]` are nonempty, so `N = 0` fails. Times: `tᵢ - Tᵢ ∈ [-2, -1]`
lies in the window `(-3, 0)`; `t₂ < 0`, so the singleton slice at `0` is never read. **Singular
points later in time:** the conclusion is false for a general metric flow in which a regular
worldline from the slice runs into a singular point before `t₂` (a neckpinch-type limit); the
row hypotheses (`εᵢ`-static at scale `1` on slabs of length `→ ∞`) make the limit static, and in
a static limit `𝒮 = 𝒮_{-1} × ℝ₋` (no singular point appears later), which is what the route uses
in (ii). That step is open in Lean; see the module docstring. -/
def WeakBckwdsDevForwardSlabCaptureStatement' : Prop :=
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
      (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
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

/-! ## The past slab from the slice anchor -/

/-- **The past slab along a further subsequence**, over child 2, (AP2), (3b′), the proved
slice density (AP1) and Lane C's proved 9a-2: `weakBckwdsDevForwardSlab_pastCore'` with the
slice anchor of (AP2) passed directly to (3b′). -/
theorem weakBckwdsDevForwardSlab_pastCoreSlice
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (h3b' : WeakBckwdsDevForwardSlabCaptureStatement'.{u} E)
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
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := LimitRowSpacetimeMapsAlong''.nonempty_toPrime
    (limitRowSpacetimeWholeSequence' (E := E) Y (weakBckwdsDevSlabRows h L hξ hD) htol
      (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat fun σ hσ' => by
        obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (weakBckwdsDevSlabRows h L hξ hD) htol
          (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat σ hσ'
        exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
          hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩)
  -- the slice density (AP1, proved) and the slice anchor (AP2)
  obtain ⟨δ, hδ, hden⟩ := weakBckwdsDevAnchorPaper_sliceDensity h ht L hξ hz hch
  obtain ⟨κ, hκ, c₀, q₀, hs₀, hconv⟩ := hAP2 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ
    hcurv δ hδ hden hD (id ∘ φ) Rf C hlim
  -- the capture (3b′)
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
      (-3) M hlt hS hI hIn hcompat Dg (c m) (a m) (b m) (hint m)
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

/-- **`WeakBckwdsDevForwardSlabStatement` (3A) over child 2, (AP2), (3b′) and child 4**, with
the proved slice density (AP1); no (AP3) and no anchor at a time in `(-1, 0)`. The past slab
for every admissible `V'` by the sub-subsequence principle over
`weakBckwdsDevForwardSlab_pastCoreSlice`; the final window by child 4. -/
theorem weakBckwdsDevForwardSlab_of_sliceChildren
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (h3b' : WeakBckwdsDevForwardSlabCaptureStatement'.{u} E)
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
      obtain ⟨φ, hφ, hev⟩ := weakBckwdsDevForwardSlab_pastCoreSlice h2 hAP2 h3b' hdim h2n h ht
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

end RicciFlow.Bamler.Structure
