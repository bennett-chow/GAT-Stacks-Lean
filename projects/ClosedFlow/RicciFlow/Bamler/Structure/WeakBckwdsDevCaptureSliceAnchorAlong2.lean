/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureSliceAnchorProof
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # 3b-1 over glued maps tied to the convergence (`LimitRowSpacetimeMapsAlong''`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7240–7242 and 7292–7294; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30 and
`Thm_smooth_convergence` (Theorem 9.31 (a), (c)).

**Add-only re-freeze.** The capture child `LimitRowFloorSliceCaptureStatement` and 3b-1′
`WeakBckwdsDevCaptureSliceAnchorStatement` quantify over glued maps
`Dg : LimitRowSpacetimeMapsAlong'`, which carry no clause tying `Dg.map` to `C`. They are
**superseded on-route** by the primed-twice versions (here and in
`WeakBckwdsDevForwardSlabAlong2.lean`), with
`Dg : LimitRowSpacetimeMapsAlong''` (field `point_tendsto`, Theorem 9.31(c)). The old statements
and files are unchanged. The producer of such maps along the whole sequence is the proved
`limitRowSpacetimeWholeSequence'` (`LimitRowSpacetimeWholeSequencePrimeProved.lean`), which the
forward-slab consumer already calls.

* `limitRowFloorSliceCapture''_of_children` proves `LimitRowFloorSliceCaptureStatement''` from
  `point_tendsto`, Lane C's proved varying-age `limitRowRegularScaleSubconverge'` and
  `limitRowRegularScaleLimitCompact'`, the proved `ℛ ⊆ ℛ*` (`limitRowRegularStar`) and two open
  children, the varying-age forms of the proved `limitRowFloorPointsClose'` and
  `limitRowSpacetimeMapsSliceCapture`:
  `LimitRowFloorPointsCloseVaryingStatement` and
  `LimitRowSpacetimeMapsSliceCaptureVaryingStatement`.
* 3b-1′′ `WeakBckwdsDevCaptureSliceAnchorStatement''`, 3b′′, the adapter and the forward-slab
  closure over the capture′′ are in `WeakBckwdsDevForwardSlabAlong2.lean`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder of any statement
here; neither `ℛ = ℛ*`, a null singular set nor an endpoint radius floor is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The varying-age children -/

variable (E) in
/-- **Child (floor points with a common limit are close, varying ages).** Along an `𝔽`-limit of
limit rows, row points `x'` and `x` of the rows `φ ∘ κ`, at the relative times `s' k` (eventually
`-s k`) and `-s k`, `s k → a > 0`, with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at `x k` at age `s k`, both
converging within `C` to the same `p`: then `d_{T - s k}(x' k, x k) → 0`.

*Why true.* The argument of the proved fixed-age `limitRowFloorPointsClose'`
(`rowSliceGoodPointsCloseStatementGen'_floorRoute`): a common good time below the slice with the
two row kernels `W₁`-close, `W₁` monotonicity, and `Cor_P_sub_Pvar`(b) on the floor cylinder of
`x k`; every constant depends only on `ρ` and on bounds for `s k`, which converge.

*Refute verdict.* Not vacuous: static flat rows, `x' = x`. Off-axis: the floor `r_Rm ≥ ρ` at
`x k` is the only geometric input. Ages: `s k → a > 0`, so the cylinders of radius `ρ` below
`T - s k` lie in the slabs eventually (`shiftStart → -∞`). -/
def LimitRowFloorPointsCloseVaryingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ (s' : ℕ → ℝ) (x' x : ∀ k, (Z (φ (κ k))).M) (p : R.flow.SpaceTime),
        (∀ᶠ k in atTop, s' k = -s k) →
        (∀ k, (Z (φ (κ k))).RegularScaleFloor' (s k) ρ (x k)) →
        LimitRowAlongPointsConverge C κ s' x' p →
        LimitRowAlongPointsConverge C κ (fun k => -s k) x p →
        ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
          riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - s k))
            (x' k) (x k) < ENNReal.ofReal r

variable (E) in
/-- **Child (glued maps capture nearby row points at varying times).** For glued maps `D` along
`κ`, a regular chart `c`, `q₀` and `t₀` interior to the chart times with `c(q₀, t₀) ∈ ℛ*`, times
`τ k → t₀` and row points `x k` with `d_{T + τ k}(D.map_{κ' k} c(q₀, t₀), x k) → 0`: for every
neighbourhood `V` of `q₀`, eventually `x k = D.map_{κ' k} c(q', τ k)` for some `q' ∈ V`.

*Why true.* The proved fixed-time `limitRowSpacetimeMapsSliceCapture` (ball capture through the
slice maps, `chartBallCapture'`) at the times `τ k`, with the coordinate metrics of
`y ↦ D.map c(y, τ)` bounded below uniformly for `τ` near `t₀` (`D.joint_metric` on a compact
space-time chart box in `ℛ*`), and the centre moved from `D.map c(q₀, t₀)` to
`D.map c(q₀, τ k)` at row distance `→ 0` (`D.time_vector`: `ψ_k^* ∂_t → ∂_t`, so the worldline
`τ ↦ D.map c(q₀, τ)` has spatial speed `→ 0`).

*Refute verdict.* Not vacuous: static flat rows, `D` the identity coordinates, `q' = x k`.
Twisting `D.map` by time-dependent row isometries is excluded by `time_vector` unless the twist
is asymptotically constant in time, which the capture absorbs. Times: `t₀ ∈ interior c.times`,
so `τ k ∈ c.times` eventually; `ℛ*` is only read at `c(q₀, t₀)`. -/
def LimitRowSpacetimeMapsSliceCaptureVaryingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ)
    (c : R.flow.RegularChart) (q₀ : c.Carrier) (t₀ : ℝ) (ht₀ : t₀ ∈ interior c.times),
    c.toSpaceTime (q₀, ⟨t₀, interior_subset ht₀⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 t₀) →
    ∀ x : ∀ k, (Z (φ (κ (κ' k)))).M,
      (∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
        riemannianEDistOf ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + τ k))
          (D.map (κ' k) (c.toSpaceTime (q₀, ⟨t₀, interior_subset ht₀⟩))) (x k) <
          ENNReal.ofReal r) →
      ∀ V ∈ 𝓝 q₀, ∀ᶠ k in atTop, ∃ q' ∈ V, ∃ hτ : τ k ∈ c.times,
        x k = D.map (κ' k) (c.toSpaceTime (q', ⟨τ k, hτ⟩))

/-! ## The capture over `LimitRowSpacetimeMapsAlong''` -/

variable (E) in
/-- **The floor slice capture over glued maps tied to the convergence**: the statement of
`LimitRowFloorSliceCaptureStatement` (`WeakBckwdsDevCaptureSliceAnchorProof.lean`) verbatim, with
`Dg : LimitRowSpacetimeMapsAlong''` in place of `LimitRowSpacetimeMapsAlong'`. Supersedes it
on-route.

*Refute verdict.* Not vacuous: static flat rows, `Dg` the identity coordinates (which satisfy
`point_tendsto`), `Q` a closed ball times `[-2, -1]`. Off-axis floor points: `r_Rm ≥ ρ` keeps them
and their limits away from the singular set; the limits lie in one compact subset of `ℛ_{-a}`.
Ages in `[1, 2]`: `-sₖ ∈ [-2, -1] ⊆ (-3, 0)`, window times; the slice `0` is never read. -/
def LimitRowFloorSliceCaptureStatement'' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ, (∀ k, (Z (φ (k + M))).shiftStart < -3) →
      Setting (limitRowWindow Z φ R M (-3)) (limitRowWindowCorrespondence Z φ R C M (-3))
        (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-3) o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M (-3) o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-3)))
        (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-3) hI hIn hcompat id),
      ∀ (a ρ : ℝ), 0 < ρ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
        (∀ k, s k ∈ Icc (1 : ℝ) 2) →
        ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
          Q ⊆ limitRowStar Z φ R C M (-3) hI hIn hcompat ∧
          (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
          ∀ᶠ k in atTop, ∀ x : (Z (φ k)).M, (Z (φ k)).RegularScaleFloor' (s k) ρ x →
            ∃ y' ∈ Q, (y'.time : ℝ) = -s k ∧ Dg.map k y' = x

/-- **A chart piece about a point of `ℛ_{-a}`.** About a slice point `z` at time `-a`,
`a ∈ [1, 2]`: an open `W ∋ z` and a compact `Q ⊆ ℛ*` at times in `[-2, -1]` such that every point
`p ∈ W` at time `-a` is `c(q₀, -a)` for a regular chart `c` with `-a` interior to its times, and
the chart points `c(q', τ)`, `q'` near `q₀`, `τ ∈ [-2, -1]` near `-a`, lie in `Q`. -/
theorem limitRowFloorSlice_piece [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M (-3)) (limitRowWindowCorrespondence Z φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M (-3) o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M (-3) o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-3))) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 2) (z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)) :
    ∃ W Q : Set R.flow.SpaceTime, IsOpen W ∧
      sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z ∈ W ∧ IsCompact Q ∧
      Q ⊆ limitRowStar Z φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      ∀ p ∈ W, (p.time : ℝ) = -a → ∃ (c : R.flow.RegularChart) (q₀ : c.Carrier)
        (ht₀ : -a ∈ interior c.times), p = c.toSpaceTime (q₀, ⟨-a, interior_subset ht₀⟩) ∧
        ∃ V ∈ 𝓝 q₀, ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ V, ∀ (τ : ℝ) (hτ : τ ∈ c.times),
          τ ∈ Icc (-2 : ℝ) (-1) → |τ - -a| < δ → c.toSpaceTime (q', ⟨τ, hτ⟩) ∈ Q := by
  obtain ⟨c, ⟨ht, hn⟩, q, rfl⟩ := MetricFlow.SliceManifold.exists_eq_toSliceManifold z
  have hRn : R.times ∈ 𝓝 (-a) := by
    rw [hZ.2.1]
    exact Iic_mem_nhds (by linarith [ha.1])
  have h1 : c.times ∈ 𝓝[R.times] (-a) := ht.2
  rw [nhdsWithin_eq_nhds.2 hRn] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (interior_mem_nhds.2 h1)
  set J : Set ℝ := Icc (-2 : ℝ) (-1) ∩ Icc (-a - ε / 2) (-a + ε / 2) with hJ
  have hJint : ∀ τ ∈ J, τ ∈ interior c.times := fun τ hτ => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.2.1, hτ.2.2])
  have hJc : IsCompact ((↑) ⁻¹' J : Set c.times) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun τ hτ => interior_subset (hJint τ hτ)]
    exact isCompact_Icc.inter isCompact_Icc
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds q
  have hεa : -a ∈ interior c.times := hball (mem_ball_self hε)
  refine ⟨c.toSpaceTime '' (interior K₀ ×ˢ {τ : c.times | (τ : ℝ) ∈ Ioo (-a - ε / 2)
      (-a + ε / 2)}), c.toSpaceTime '' (K₀ ×ˢ ((↑) ⁻¹' J : Set c.times)),
    c.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod (isOpen_Ioo.preimage continuous_subtype_val)),
    ⟨(q, ⟨-a, ht.1⟩), ⟨mem_interior_iff_mem_nhds.2 hK₀n,
      ⟨by linarith, by linarith⟩⟩, rfl⟩,
    (hK₀c.prod hJc).image c.isOpenEmbedding_toSpaceTime.continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨q', τ⟩, ⟨-, hτ⟩, rfl⟩
    have hτi := hJint τ hτ
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (q', τ)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hτi)))
      (show (τ : ℝ) ∈ Ioo (-3 : ℝ) 0 from ⟨by linarith [hτ.1.1], by linarith [hτ.1.2]⟩)
  · rintro _ ⟨⟨q', τ⟩, ⟨-, hτ⟩, rfl⟩
    exact hτ.1
  · rintro _ ⟨⟨q₀, τ₀⟩, ⟨hq₀, -⟩, rfl⟩ hpt
    refine ⟨c, q₀, hεa, ?_, interior K₀, isOpen_interior.mem_nhds hq₀, ε / 2, half_pos hε,
      fun q' hq' τ hτ hτI hτa => ?_⟩
    · congr 2
      exact Subtype.ext hpt
    · rw [abs_lt] at hτa
      exact ⟨(q', ⟨τ, hτ⟩), ⟨interior_subset hq', hτI, by linarith [hτa.1],
        by linarith [hτa.2]⟩, rfl⟩

/-- **The capture′′ over its two varying-age children.** Lane C's compact `K ⊆ ℛ_{-a}` of floor
limits is covered by finitely many chart pieces (`limitRowFloorSlice_piece`); `Q` is the union
of their compact sets. If the capture failed along a subsequence, the bad floor points
subconverge within `C` to `p ∈ K` in a piece `c(·, -a)`; `point_tendsto` gives
`Dg.map p → p` at the times `-sₖ`, the closeness child makes `d(Dg.map p, xₖ) → 0`, and the
varying slice capture gives `xₖ = Dg.map c(q', -sₖ)` with `c(q', -sₖ) ∈ Q`. -/
theorem limitRowFloorSliceCapture''_of_children
    (hclose : LimitRowFloorPointsCloseVaryingStatement.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureVaryingStatement.{u} E) :
    LimitRowFloorSliceCaptureStatement''.{u} E := by
  intro _ Y Z htol φ R C hZ M hlt hS hI hIn hcompat Dg a ρ hρ s hs hsI
  have ha : a ∈ Icc (1 : ℝ) 2 := isClosed_Icc.mem_of_tendsto hs (Eventually.of_forall hsI)
  have ha0 : 0 < a := by linarith [ha.1]
  have hιc : Continuous (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E)) :=
    continuous_subtype_val.comp MetricFlow.SliceManifold.continuous_val
  obtain ⟨K, hK, hKcap⟩ := limitRowRegularScaleLimitCompact' (E := E) Y Z htol φ R C hZ a ha0
    ρ hρ
  choose W Q hWo hWz hQc hQs hQt hWp using
    fun z => limitRowFloorSlice_piece htol hZ hS hI hIn hcompat ha z
  obtain ⟨T, hT⟩ := (hK.image hιc).elim_finite_subcover (fun z : K => W z) (fun z => hWo z)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hWz z⟩)
  refine ⟨⋃ i ∈ T, Q i, T.isCompact_biUnion fun i _ => hQc i, iUnion₂_subset fun i _ => hQs i,
    fun y' hy' => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hy'
    exact hQt i y' hi
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨κ', hκ', hbad⟩ := Filter.extraction_of_frequently_atTop hne
  have hbad' : ∀ k, ∃ x : (Z (φ (κ' k))).M, (Z (φ (κ' k))).RegularScaleFloor' (s (κ' k)) ρ x ∧
      ∀ y' ∈ ⋃ i ∈ T, Q i, (y'.time : ℝ) = -s (κ' k) → Dg.map (κ' k) y' ≠ x := by
    intro k
    have h := hbad k
    push Not at h
    exact h
  choose x hxf hxb using hbad'
  obtain ⟨κ'', hκ'', p, hp⟩ := limitRowRegularScaleSubconverge' (E := E) Y Z htol φ R C hZ a ha0
    ρ hρ κ' hκ' (fun k => s (κ' k)) (hs.comp hκ'.tendsto_atTop) x hxf
  have hκ2 : StrictMono (κ' ∘ κ'') := hκ'.comp hκ''
  have hs2 : Tendsto (fun k => s (κ' (κ'' k))) atTop (𝓝 a) := hs.comp hκ2.tendsto_atTop
  obtain ⟨z, hzK, hzp⟩ := hKcap (κ' ∘ κ'') hκ2 (fun k => s (κ' (κ'' k))) hs2
    (fun k => x (κ'' k)) (fun k => hxf (κ'' k)) p hp
  obtain ⟨i, hiT, hpi⟩ := mem_iUnion₂.1 (hT ⟨z, hzK, hzp⟩)
  have hpt : (p.time : ℝ) = -a := by
    rw [← hzp]
    exact MetricFlow.SliceManifold.time_val z
  have hpstar : p ∈ limitRowStar Z φ R C M (-3) hI hIn hcompat := by
    have hreg : p ∈ R.flow.regularPart := by
      rw [← hzp]
      exact (z : R.flow.regularPart).2
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat hreg
      (by rw [hpt]; exact ⟨by linarith [ha.2], by linarith⟩)
  obtain ⟨c, q₀, ht₀, hpc, V, hV, δ, hδ, hVQ⟩ := hWp i p hpi hpt
  -- `point_tendsto` at the times `-sₖ`, cut at the slab start
  set s' : ℕ → ℝ := fun k => max (Z (φ k)).shiftStart (-s k) with hs'def
  have hsev : ∀ᶠ k in atTop, s' k = -s k := by
    filter_upwards [eventually_ge_atTop M] with k hk
    have h := hlt (k - M)
    rw [Nat.sub_add_cancel hk] at h
    exact max_eq_right (by linarith [(hsI k).2])
  have hs'tend : Tendsto s' atTop (𝓝 (p.time : ℝ)) := by
    rw [hpt]
    exact (hs.neg).congr' (hsev.mono fun k hk => hk.symm)
  have hs'mem : ∀ k, s' k ∈ Ico (Z (φ (id k))).shiftStart 0 := fun k =>
    ⟨le_max_left _ _, max_lt (LimitRow.shiftStart_lt _) (by linarith [(hsI k).1])⟩
  have hy := (Dg.point_tendsto p hpstar s' hs'tend hs'mem).comp' hκ2
  have hd := hclose Y Z htol φ R C hZ a ha0 ρ hρ (κ' ∘ κ'') hκ2 (fun k => s (κ' (κ'' k))) hs2
    (fun k => s' (κ' (κ'' k))) (fun k => Dg.map (κ' (κ'' k)) p) (fun k => x (κ'' k)) p
    (hκ2.tendsto_atTop.eventually hsev) (fun k => hxf (κ'' k)) hy hp
  have hd' : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (id ((κ' ∘ κ'') k)))).S.base.metric
          ((Z (φ (id ((κ' ∘ κ'') k)))).T + -s (κ' (κ'' k))))
        (Dg.map ((κ' ∘ κ'') k) (c.toSpaceTime (q₀, ⟨-a, interior_subset ht₀⟩)))
        (x (κ'' k)) < ENNReal.ofReal r := by
    intro r hr
    filter_upwards [hd r hr] with k hk
    rw [← sub_eq_add_neg, ← hpc]
    exact hk
  have hcap := hslice Y Z φ R C M (-3) hI hIn hcompat id Dg.toLimitRowSpacetimeMapsAlong' c q₀
    (-a) ht₀ (hpc ▸ hpstar) (κ' ∘ κ'') hκ2 (fun k => -s (κ' (κ'' k))) hs2.neg
    (fun k => x (κ'' k)) hd' V hV
  have hnear : ∀ᶠ k in atTop, |-s (κ' (κ'' k)) - -a| < δ := by
    have h := (hs2.neg.sub_const (-a)).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually (gt_mem_nhds hδ)
  obtain ⟨k, ⟨q', hq'V, hτ, hxk⟩, hk⟩ := (hcap.and hnear).exists
  have hτI : -s (κ' (κ'' k)) ∈ Icc (-2 : ℝ) (-1) :=
    ⟨by linarith [(hsI (κ' (κ'' k))).2], by linarith [(hsI (κ' (κ'' k))).1]⟩
  exact hxb (κ'' k) _ (mem_iUnion₂.2 ⟨i, hiT, hVQ q' hq'V _ hτ hτI hk⟩) rfl hxk.symm

end RicciFlow.Bamler.Structure
