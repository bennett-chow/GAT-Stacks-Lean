/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAlong2
import RicciFlow.Bamler.Structure.WeakBckwdsDevSurvivalFloorExitPosQ
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlong2VaryingProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceChartCurvFloorProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorPaperSliceLimitProof

/-! # The forward slab (3A) over the `Along''` capture and the positive-`q` persistence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7183–7298 (especially l.7240–7242 and l.7291–7294); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

**Proved outright here.**

* `limitRowFloorSliceCapture''`: the capture′′, from its two proved varying-age children.
* `weakBckwdsDevCaptureSliceAnchor''`: 3b-1′′, from the proved slice chart floor and the
  capture′′.

**Reconciliation of the positive-`q` route with `Along''`.** The positive-`q` 3b-1″
(`WeakBckwdsDevCaptureSliceAnchorPosQStatement`) quantifies over `LimitRowSpacetimeMapsAlong'`.
The band clause on `Q` does *not* follow from 3b-1′′ as stated: the `Q` built by
`limitRowFloorSliceCapture''_of_children` covers the limits of *all* floor points of the slice,
including points near the axis `q∞ = 0`. So `Q` is shrunk to the points that are limits of
captured chart images of `closure V`. Frozen here (add-only):

* **3b-1‴** `WeakBckwdsDevCaptureSliceAnchorPosQStatement''`:
  `WeakBckwdsDevCaptureSliceAnchorPosQStatement` verbatim with
  `Dg : LimitRowSpacetimeMapsAlong''`.
* **band child** `WeakBckwdsDevCaptureHitBandStatement`: a point of `ℛ*` at which captured
  chart images of `closure V` accumulate at arbitrarily late indices has a neighbourhood whose
  points of `ℛ*` lie in the radial band of the strict cone bounds on `closure V`.

**Proved here over named children.**

* `weakBckwdsDevCaptureSliceAnchorPosQ''_of_band`: 3b-1‴ from the proved 3b-1′′ and the band
  child, by removing from `Q` finitely many open sets that are eventually never hit.
* `weakBckwdsDevForwardSlabCapture''_of_posQ`: 3b′′ over 3b-1‴ and 3b′-S′, the proof of
  `weakBckwdsDevForwardSlabCapture'_of_posQ`.
* `weakBckwdsDevForwardSlab_of_posQAlong2`: (3A) over child 2, child 4, the kernel identity,
  b1, b2 and the band child; (AP2) is the proved `weakBckwdsDevAnchorPaperSliceLimit`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder of any statement
here; neither `ℛ = ℛ*`, `SurvivalFloorExit`, the static-limit child nor an endpoint radius floor
is assumed.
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
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The capture′′ and 3b-1′′, proved -/

/-- **The capture′′, proved**: `limitRowFloorSliceCapture''_of_children` over the proved
`limitRowFloorPointsCloseVarying` and `limitRowSpacetimeMapsSliceCaptureVarying`. -/
theorem limitRowFloorSliceCapture'' : LimitRowFloorSliceCaptureStatement''.{u} E :=
  limitRowFloorSliceCapture''_of_children limitRowFloorPointsCloseVarying
    limitRowSpacetimeMapsSliceCaptureVarying

/-- **3b-1′′, proved**: `weakBckwdsDevCaptureSliceAnchor''_of_children` over the proved
`weakBckwdsDevSliceChartFloor` and `limitRowFloorSliceCapture''`. -/
theorem weakBckwdsDevCaptureSliceAnchor'' : WeakBckwdsDevCaptureSliceAnchorStatement''.{u} E :=
  weakBckwdsDevCaptureSliceAnchor''_of_children weakBckwdsDevSliceChartFloor
    limitRowFloorSliceCapture''

/-! ## The positive-`q` 3b-1 over `Along''` -/

variable (E) in
/-- **3b-1‴: 3b-1″ over glued maps tied to the convergence.**
`WeakBckwdsDevCaptureSliceAnchorPosQStatement` verbatim, with
`Dg : LimitRowSpacetimeMapsAlong''` in place of `LimitRowSpacetimeMapsAlong'`. Supersedes 3b-1″
on-route.

*Refute verdict.* As for 3b-1″: not vacuous (static flat rows, `Dg` the identity coordinates,
which satisfy `point_tendsto`; `Q` a compact flat slab over `closure V`, where
`q_L = r² ≥ q_min > 0`). It is weaker than 3b-1″ composed with the forgetful map, since
`Along''` maps are `Along'` maps. -/
def WeakBckwdsDevCaptureSliceAnchorPosQStatement'' : Prop :=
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
  ∀ q₀ G : ℝ, (∀ w ∈ closure V, q₀ < L.radialPotential w ∧ L.potential w < G) →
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀' : c₀.Carrier)
      (hs₀ : -L.age ∈ c₀.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c₀.toSpaceTime (q₀', ⟨-L.age, hs₀⟩)) →
    ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      (∀ y' ∈ Q, WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) y' q₀ G) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V, ∃ y' ∈ Q,
        (y'.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

variable (E) in
/-- **Band child: the radial band near accumulation points of captured chart images**
(Bamler III, l.5748, `eq_def_q_i_codim_2`, l.7292–7294; Bamler II Theorem 9.31(a),(c)). Let
`q₀ < q_L` and `f_L < G` on the compact `closure V ⊆ L.sector θ₀`. Let `y₀ ∈ ℛ*` at a time in
`[-2, -1]` be such that every neighbourhood of `y₀` contains, for infinitely many `k`, a point
`y'' ∈ ℛ*` at the slice time `tᵢ - Tᵢ` with `Dg.map (κ k) y'' = L.chart w`, `w ∈ closure V`.
Then some neighbourhood `O` of `y₀` has every point of `ℛ*` at times in `[-2, -1]` in the radial
band `(q₀, G)`.

*Why true.* By compactness of `closure V` the cone bounds have a margin:
`q_L ≥ q₀ + 2δ`, `f_L ≤ G - 2δ` on `closure V`. The row radial functions and potentials at the
slices `tᵢ` converge to `q_L`, `f_L` uniformly on `closure V` (`potential_converges`,
`coordinate_converges`, `Wᵢ → W_L`, `Tᵢ - tᵢ → L.age`), so at the captured points `y''` the row
values along `Dg.map` are within `δ/2` of the bounds. On a compact neighbourhood of `y₀` in `ℛ*`
the glued maps converge smoothly (Theorem 9.31(a)) and the row radial functions and potentials
converge locally uniformly along them to the continuous limit functions `q∞`, `f∞` on `ℛ`. Hence
`q∞(y₀) ≥ q₀ + δ`, `f∞(y₀) ≤ G - δ`, these persist with margin `δ/2` on a neighbourhood `O`, and
at `y'' ∈ O ∩ ℛ*` the family `(Dg.map k y'', y''.time)`, taken along the subsequence of hit
indices only, converges to `y''` within `C` (`point_tendsto`) and witnesses the band. Along the
whole sequence the band can fail: static flat rows with `C` rotating `x₁ ↔ x_{n-1}` on odd rows
have the band only on even rows.

*Refute verdict.* Survives. Not vacuous: static flat rows, `Dg` the identity coordinates; the
captured points accumulate exactly on the flat slab over `closure V` at time `-L.age`, where
`q = r² > q₀` with margin. Without compactness of `closure V` the margin could vanish, and
without the accumulation hypothesis it fails at points near the axis; both are binders. Junk
values of `Dg.map` off `ℛ*` are excluded: the hits are taken in `ℛ*`. The band conclusion is
asked only at points of `ℛ*` at times in `[-2, -1]`. -/
def WeakBckwdsDevCaptureHitBandStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ θ₀ : L.Link,
  ∀ V : Set L.Limit, IsCompact (closure V) → closure V ⊆ L.sector θ₀ →
  ∀ q₀ G : ℝ, (∀ w ∈ closure V, q₀ < L.radialPotential w ∧ L.potential w < G) →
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
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ y₀ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat,
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
      (∀ O ∈ 𝓝 y₀, ∃ᶠ k in atTop, ∃ y'' ∈ O,
        y'' ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
        ∃ w ∈ closure V, (y''.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y'' = L.chart (ξ (φ (κ k))) w) →
      ∃ O ∈ 𝓝 y₀, ∀ y'' ∈ O,
        y'' ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
        (y''.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
        WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) y'' q₀ G

/-- **3b-1‴ over 3b-1′′ and the band child.** Take the `Q` of 3b-1′′. Each `y₀ ∈ Q` has an open
neighbourhood that is either eventually never hit by a captured chart image in `ℛ*`, or (the
band child) has all its points of `ℛ*` at times in `[-2, -1]` in the band. Finitely many cover
`Q`; removing the never-hit ones leaves a compact `Q' ⊆ Q` in the band which still captures
eventually. Conditional on the band child. -/
theorem weakBckwdsDevCaptureSliceAnchorPosQ''_of_band
    (hband : WeakBckwdsDevCaptureHitBandStatement.{u} E) :
    WeakBckwdsDevCaptureSliceAnchorPosQStatement''.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub qm G hqG hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv
  classical
  obtain ⟨Q, hQc, hQs, hQt, hQev⟩ := weakBckwdsDevCaptureSliceAnchor'' n hdim h2n Y X D ε y U ψ
    h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hD φ R C hlim M
    hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv
  set S := limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat
  set Hit : R.flow.SpaceTime → ℕ → Prop := fun y'' k => y'' ∈ S ∧
    ∃ w ∈ closure V, (y''.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
      (X (L.subsequence (ξ (φ (κ k))))).time ∧
    Dg.map (κ k) y'' = L.chart (ξ (φ (κ k))) w
  set Band : Set R.flow.SpaceTime → Prop := fun O => ∀ y'' ∈ O, y'' ∈ S →
    (y''.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) y'' qm G
  have hloc : ∀ y₀ : Q, ∃ O : Set R.flow.SpaceTime, IsOpen O ∧ (y₀ : R.flow.SpaceTime) ∈ O ∧
      (Band O ∨ ∀ᶠ k in atTop, ∀ y'' ∈ O, ¬ Hit y'' k) := by
    rintro ⟨y₀, hy₀⟩
    by_cases hacc : ∀ O ∈ 𝓝 y₀, ∃ᶠ k in atTop, ∃ y'' ∈ O, Hit y'' k
    · obtain ⟨O, hO, hOb⟩ := hband n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub qm G
        hqG hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ y₀ (hQs hy₀) (hQt y₀ hy₀) hacc
      obtain ⟨O', hO'O, hO'o, hy₀O'⟩ := mem_nhds_iff.1 hO
      exact ⟨O', hO'o, hy₀O', Or.inl fun y'' hy'' => hOb y'' (hO'O hy'')⟩
    · obtain ⟨O, hO, hOn⟩ := not_forall₂.1 hacc
      obtain ⟨O', hO'O, hO'o, hy₀O'⟩ := mem_nhds_iff.1 hO
      refine ⟨O', hO'o, hy₀O', Or.inr ?_⟩
      rw [Filter.not_frequently] at hOn
      filter_upwards [hOn] with k hk y'' hy'' hH
      exact hk ⟨y'', hO'O hy'', hH⟩
  choose O hOo hyO hOor using hloc
  obtain ⟨T, hT⟩ := hQc.elim_finite_subcover O hOo (fun y₀ hy₀ =>
    mem_iUnion.2 ⟨⟨y₀, hy₀⟩, hyO ⟨y₀, hy₀⟩⟩)
  set Bad : Set R.flow.SpaceTime := ⋃ i ∈ T, ⋃ (_ : ¬ Band (O i)), O i
  have hBado : IsOpen Bad := isOpen_biUnion fun i _ => isOpen_iUnion fun _ => hOo i
  refine ⟨Q \ Bad, hQc.diff hBado, fun y' hy' => hQs hy'.1, fun y' hy' => hQt y' hy'.1,
    fun y' hy' => ?_, ?_⟩
  · obtain ⟨i, hiT, hyi⟩ := mem_iUnion₂.1 (hT hy'.1)
    by_cases hbi : Band (O i)
    · exact hbi y' hyi (hQs hy'.1) (hQt y' hy'.1)
    · exact absurd (mem_iUnion₂.2 ⟨i, hiT, mem_iUnion.2 ⟨hbi, hyi⟩⟩) hy'.2
  · have hev : ∀ i ∈ T, ∀ᶠ k in atTop, ¬ Band (O i) → ∀ y'' ∈ O i, ¬ Hit y'' k := by
      intro i _
      by_cases hbi : Band (O i)
      · exact Eventually.of_forall fun _ hn => absurd hbi hn
      · filter_upwards [(hOor i).resolve_left hbi] with k hk _
        exact hk
    filter_upwards [hQev, (Filter.eventually_all_finset T).2 hev] with k hk1 hk2 w hw
    obtain ⟨y', hy'Q, hy't, hy'm⟩ := hk1 w hw
    refine ⟨y', ⟨hy'Q, fun hyB => ?_⟩, hy't, hy'm⟩
    obtain ⟨i, hiT, hyi⟩ := mem_iUnion₂.1 hyB
    obtain ⟨hbi, hyi⟩ := mem_iUnion.1 hyi
    exact hk2 i hiT hbi y' hyi ⟨hQs hy'Q, w, hw, hy't, hy'm⟩

/-! ## 3b′′ over the positive-`q` route -/

/-- **3b′′ over 3b-1‴ and 3b′-S′**, the proof of `weakBckwdsDevForwardSlabCapture'_of_posQ`
with the tube read on the `Along'` part of `Dg`. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture''_of_posQ
    (hsl : WeakBckwdsDevCaptureSliceAnchorPosQStatement''.{u} E)
    (hp : WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement''.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨qm, G, hqm, hqG⟩ := L.exists_radialPotential_floor_of_compact θ₀ hcl hsub
  obtain ⟨Q, hQc, hQs, hQt, hQb, hQev⟩ := hsl n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ
    hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub qm G hqG hD φ R C hlim M hlt hS hI hIn
    hcompat Dg κ hκ c₀ q₀ hs₀ hconv
  have hcov : WeakBckwdsDevTubeCovers (map := Dg.map)
      (limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat) t₂ Q := by
    refine weakBckwdsDevTubeCovers_of_isCompact hQc ?_
    intro y₀ hy₀
    obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq, hstar⟩ := hp n hdim h2n Y X D ε y U ψ h t L ξ hξ hD
      φ R C hlim M hlt hS hI hIn hcompat y₀ (hQs hy₀) (hQt y₀ hy₀) qm G hqm (hQb y₀ hy₀) t₂ ht₂
    set a : ℝ := max t₁ (-5 / 2) with ha
    have hya : a < y₀.time := max_lt ht₁ (by linarith [(hQt y₀ hy₀).1])
    have hyt₂ : (y₀.time : ℝ) < t₂ := by linarith [(hQt y₀ hy₀).2, ht₂.1]
    have hat₂ : a ≤ t₂ := by linarith
    have hint' : Icc a t₂ ⊆ interior c.times :=
      (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
    have hstar' : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc a t₂ →
        c.toSpaceTime (q', ⟨s, hs⟩) ∈
          limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat :=
      fun q' s hs hsI => hstar q' s hs ⟨(le_max_left _ _).trans hsI.1, hsI.2⟩
    have : LocallyCompactSpace c.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds q
    obtain ⟨Lc, hLc, hLchart, hev⟩ := limitRowWorldlineChartCaptureUniform htol hlim hlt hS
      Dg.toLimitRowSpacetimeMapsAlong' c hat₂ hint' hstar' K₀ hK₀c
    set W : Set R.flow.SpaceTime :=
      c.toSpaceTime '' (interior K₀ ×ˢ {τ : c.times | (τ : ℝ) ∈ Ioo a t₂}) with hW
    have hWo : IsOpen W := c.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod (isOpen_Ioo.preimage continuous_subtype_val))
    have hyW : y₀ ∈ W :=
      ⟨(q, ⟨y₀.time, hy⟩), ⟨mem_interior_iff_mem_nhds.2 hK₀n, hya, hyt₂⟩, hyeq.symm⟩
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hyW), [⟨c, a, t₂, Lc⟩], ?_, ?_⟩
    · intro p hp'
      rw [List.mem_singleton] at hp'
      subst hp'
      refine ⟨hint', ht₂.2, hLc, ?_, hLchart⟩
      intro y' hy'
      obtain ⟨q', s, hs, hsI, rfl⟩ := hLchart y' hy'
      exact hstar' q' s hs hsI
    · filter_upwards [hev] with k hk
      rintro _ ⟨⟨q', τ⟩, ⟨hq', hτ⟩, rfl⟩ σ hσ
      have hτσ : (τ : ℝ) ≤ σ := hσ.1
      obtain ⟨y', hy', hy't, hy'm⟩ := hk q' (interior_subset hq') τ τ.2 ⟨hτ.1.le, hτ.2.le⟩ σ
        ⟨by linarith [hτ.1], hσ.2⟩
      exact ⟨_, List.mem_singleton_self _, y', hy', hy't, hy'm⟩
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hev⟩ :=
    exists_fin_of_weakBckwdsDevTubeCovers hcov
  refine ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, ?_⟩
  filter_upwards [hQev, hκ.tendsto_atTop.eventually hev] with k hk1 hk2 w hw s hs
  obtain ⟨y₁, hy₁Q, hy₁t, hy₁m⟩ := hk1 w hw
  obtain ⟨m, y', hy'K, hy't, hy'm⟩ := hk2 y₁ hy₁Q (s - (X (L.subsequence (ξ (φ (κ k))))).time)
    ⟨by rw [hy₁t]; linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨m, y', hy'K, hy't, hy'm.trans hy₁m⟩

/-! ## The closure -/

/-- **(3A) over the positive-`q` `Along''` route.** The forward slab
`WeakBckwdsDevForwardSlabStatement` over child 2 (`WeakBckwdsDevFlatLimitChartsStatement`),
child 4 (`WeakBckwdsDevForwardSlabFinalWindowStatement`), the kernel identity
`Thm1560KernelIdentityStatement`, b1 (`WeakBckwdsDevSliceRadiusFloorPosQStatement`), b2
(`WeakBckwdsDevRadialBandInvariantStatement`) and the band child
(`WeakBckwdsDevCaptureHitBandStatement`). (AP2) is the proved
`weakBckwdsDevAnchorPaperSliceLimit`; 3b-1′′ is the proved `weakBckwdsDevCaptureSliceAnchor''`.
Conditional on these six. -/
theorem weakBckwdsDevForwardSlab_of_posQAlong2
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hb1 : WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E)
    (hb2 : WeakBckwdsDevRadialBandInvariantStatement.{u} E)
    (hband : WeakBckwdsDevCaptureHitBandStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E :=
  weakBckwdsDevForwardSlab_of_sliceChildren'' h2 weakBckwdsDevAnchorPaperSliceLimit
    (weakBckwdsDevForwardSlabCapture''_of_posQ (weakBckwdsDevCaptureSliceAnchorPosQ''_of_band hband)
      (weakBckwdsDevCaptureStaticPersistence'_of_children hK hb1 hb2)) h4

end RicciFlow.Bamler.Structure
