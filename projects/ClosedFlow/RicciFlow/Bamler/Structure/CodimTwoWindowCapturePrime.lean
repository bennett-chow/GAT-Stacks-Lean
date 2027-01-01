/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWindowCaptureClean
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGluePointTendsto

/-! # The capture over glued maps tied to the convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5815–5816; Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, Definition 9.30 and `Thm_smooth_convergence` (Theorem 9.31(c)).

`CodimTwoWindowCaptureStatementGen'` and `LimitRowWindowFloorCaptureStatement''` are the clean
statements `CodimTwoWindowCaptureStatementGen` and `LimitRowWindowFloorCaptureStatement'`
(`CodimTwoWindowCaptureClean.lean`) with the glued maps `D` ranging over
`LimitRowSpacetimeMapsAlong''` (maps tied to the convergence by `point_tendsto`).

* `codimTwoWindowCapture'_of_children`: the capture over Lane C's subconvergence and the
  floor capture, as `codimTwoWindowCapture_of_children`.
* `limitRowWindowFloorCapture''_of_children`: the floor capture, without fixed-time nullity.
  A within-`C` floor limit `p` lies in the slice manifold at `-a` (Lane C's compact capture
  `LimitRowRegularScaleLimitCompactStatement'`, compact `K`), hence in `ℛ*`
  (`LimitRowRegularStarStatement`, `ℛ ⊆ ℛ*`); `D.map_k p → p` within `C` (`point_tendsto`);
  the floor at `x_k` makes `d(D.map_k p, x_k) → 0` (child `LimitRowFloorPointsCloseStatement'`,
  the limit-row form of `rowSliceGoodPointsCloseStatementGen'_floorRoute`); and the slice maps
  of `D` capture every sequence converging to `D.map_k p` in the row distance by preimages
  converging to `p` in the slice manifold (child `LimitRowSpacetimeMapsSliceCaptureStatement`).
  `Q` is the image of a compact neighbourhood `K'` of `K` in the slice manifold.

The file is imported by no module; in particular `RowSliceGenRegularConvergenceGlue` (the
supplier of `point_tendsto`) does not import it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements over `LimitRowSpacetimeMapsAlong''` -/

variable (E) in
/-- **The capture over glued maps tied to the convergence**: `CodimTwoWindowCaptureStatementGen`
with `D : LimitRowSpacetimeMapsAlong''`. -/
def CodimTwoWindowCaptureStatementGen' (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong'' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∃ θ : ℕ → N → R.flow.SpaceTime, ∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)

variable (E) in
/-- **The floor capture over glued maps tied to the convergence**:
`LimitRowWindowFloorCaptureStatement'` with `D : LimitRowSpacetimeMapsAlong''`. -/
def LimitRowWindowFloorCaptureStatement'' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < w) →
      Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat κ,
      ∀ a : ℝ, 0 < a → w < -a → ∀ ρ : ℝ, 0 < ρ →
        ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
          Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat ∧ (∀ z ∈ Q, (z.time : ℝ) = -a) ∧
          ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ x : ∀ k, (Z (φ (κ (κ' k)))).M,
            (∀ k, (Z (φ (κ (κ' k)))).RegularScaleFloor' a ρ (x k)) →
            ∀ p : R.flow.SpaceTime,
              LimitRowAlongPointsConverge C (fun k => κ (κ' k)) (fun _ => -a) x p →
              ∀ᶠ k in atTop, ∃ θ ∈ Q, x k = D.map (κ' k) θ

/-! ## The children -/

variable (E) in
/-- **Child (good row points with a common limit are close, limit rows).** Along an `𝔽`-limit
of limit rows, let `x'` be row points along `κ` at relative times `s k`, eventually `-a`, and
`x` row points along `κ ∘ σ` at the relative time `-a` with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` there,
both converging within `C` to the same `p`. Then `d_{T - a}(x'_{σ k}, x_k) → 0`.

Why true: the limit-row form of `rowSliceGoodPointsCloseStatementGen'_floorRoute`
(`RowSliceGoodPointsFloorRoute.lean`), whose proof uses only the kernel convergence of both
sequences and the floor at `x`: (C1) a common good time `τ ∈ [-a - 3θ/4, -a - θ/2]` with the two
row kernels `W₁`-close, (C2) `W₁` monotonicity down to `-a - θ`, (C3) `Cor_P_sub_Pvar`(b) with
`|Ric| ≤ 4 n² ρ⁻²` on the floor cylinder (`kernelSlab_edist_lt_of_floor`). The slabs of the rows
start below `-a - 1` for large `k` (`shiftStart → -∞`), and the times of `x'` agree with `-a`
from some index on; convergence within `C` is a tail property. -/
def LimitRowFloorPointsCloseStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ (s : ℕ → ℝ) (x' : ∀ k, (Z (φ (κ k))).M) (x : ∀ k, (Z (φ (κ (σ k)))).M)
        (p : R.flow.SpaceTime),
        (∀ᶠ k in atTop, s k = -a) →
        (∀ k, (Z (φ (κ (σ k)))).RegularScaleFloor' a ρ (x k)) →
        LimitRowAlongPointsConverge C κ s x' p →
        LimitRowAlongPointsConverge C (fun k => κ (σ k)) (fun _ => -a) x p →
        ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
          riemannianEDistOf ((Z (φ (κ (σ k)))).S.base.metric ((Z (φ (κ (σ k)))).T - a))
            (x' (σ k)) (x k) < ENNReal.ofReal r

variable (E) in
/-- **Child (the slice maps of glued maps capture nearby row points).** For glued maps `D`
along `κ`, a point `z` of the slice manifold at time `t` (dimension `dim E`) with `z ∈ ℛ*`, and
row points `x_k` of `φ ∘ κ ∘ κ'` with `d_{T + t}(D.map_{κ' k} z, x_k) → 0`: for every
neighbourhood `V` of `z` in the slice manifold, eventually `x_k = D.map_{κ' k} z'` for some
`z' ∈ V` in `U_{κ' k}`.

Why true (Theorem 9.31(c) direction "row distance → preimages"): take a regular chart `c` at
`z` (dimension `dim E` by `D.dim_eq`) and a compact coordinate ball `B ⊆ V` about `z` in `ℛ*`.
Eventually `B ⊆ U_{κ' k}` (`D.exhausts`), the slice map `F_k = D.map_{κ' k}(c(·, t))` is smooth
and injective on `B` (`D.slice_smooth`, `D.injOn`) and `F_k^* g_k(T + t) → g^∞_t` uniformly on
`B` (`D.slice_metric`), so `F_k` is a local diffeomorphism (equal dimensions) with
`F_k^* g_k ≥ g^∞/4` on `B`. A `g_k`-path from `F_k z` to `x_k` of length `< d_k → 0` lifts
through `F_k` while it stays in `B`, with lifted length `≤ 2 d_k`; the lifting set is open
(open map) and closed (compactness of `B`), so for `2 d_k` below the `g^∞`-radius of `B` the
lift ends at `z'_k ∈ B` with `F_k z'_k = x_k`. -/
def LimitRowSpacetimeMapsSliceCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) (t : ℝ)
    (z : MetricFlow.SliceManifold R.flow t (Module.finrank ℝ E)),
    sliceManifoldInclusion' R.flow t (Module.finrank ℝ E) z ∈
      limitRowStar Z φ R C M w hI hIn hcompat →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ x : ∀ k, (Z (φ (κ (κ' k)))).M,
      (∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
        riemannianEDistOf ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + t))
          (D.map (κ' k) (sliceManifoldInclusion' R.flow t (Module.finrank ℝ E) z)) (x k) <
          ENNReal.ofReal r) →
      ∀ V ∈ 𝓝 z, ∀ᶠ k in atTop, ∃ z' ∈ V,
        sliceManifoldInclusion' R.flow t (Module.finrank ℝ E) z' ∈ D.domain (κ' k) ∧
          x k = D.map (κ' k) (sliceManifoldInclusion' R.flow t (Module.finrank ℝ E) z')

/-! ## `ℛ ⊆ ℛ*` at window times -/

/-- **Regular points of `R` at window times lie in `ℛ*`**, over `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`) and `limitRowWindowPoint_mem_regularPart`. -/
theorem mem_limitRowStar_of_regularStar [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {w : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) {p : R.flow.SpaceTime}
    (hp : p ∈ R.flow.regularPart) (hpw : (p.time : ℝ) ∈ Ioo w 0) :
    p ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
  ⟨hpw, hstar Y Z htol φ R C hZ w M hS hI hIn hcompat
    (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M w p.time.2 hpw p.point hp)⟩

/-! ## The floor capture over its children -/

/-- **The floor capture over glued maps tied to the convergence**, over Lane C's compact capture,
`ℛ ⊆ ℛ*`, the closeness of floor points with a common limit, and the slice capture. Fixed-time
nullity is not used. -/
theorem limitRowWindowFloorCapture''_of_children
    (hLC : LimitRowRegularScaleLimitCompactStatement'.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hclose : LimitRowFloorPointsCloseStatement'.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureStatement.{u} E) :
    LimitRowWindowFloorCaptureStatement''.{u} E := by
  intro _ Y Z htol φ R C hZ w M hlt hS hI hIn hcompat κ hκ D a ha hwa ρ hρ
  have hιc : Continuous (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E)) :=
    continuous_subtype_val.comp MetricFlow.SliceManifold.continuous_val
  have hιt : ∀ z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E),
      ((sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hιs : ∀ z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E),
      sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z ∈
        limitRowStar Z φ R C M w hI hIn hcompat := fun z =>
    mem_limitRowStar_of_regularStar hstar htol hZ hS hI hIn hcompat
      (z : R.flow.regularPart).2 (by rw [hιt z]; exact ⟨hwa, by linarith⟩)
  obtain ⟨K, hK, hKcap⟩ := hLC Y Z htol φ R C hZ a ha ρ hρ
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  refine ⟨sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) '' K', hK'c.image hιc,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact hιs z
  · rintro _ ⟨z, -, rfl⟩
    exact hιt z
  intro κ' hκ' x hx p hp
  obtain ⟨z, hzK, hzp⟩ := hKcap (fun k => κ (κ' k)) (hκ.comp hκ') (fun _ => a)
    tendsto_const_nhds x hx p hp
  have hpstar : p ∈ limitRowStar Z φ R C M w hI hIn hcompat := by
    rw [← hzp]
    exact hιs z
  have hpt : (p.time : ℝ) = -a := by
    rw [← hzp]
    exact hιt z
  -- the relative times along `κ`, equal to `-a` once the slabs start below `w`
  let s : ℕ → ℝ := fun k => max (Z (φ (κ k))).shiftStart (-a)
  have hsev : ∀ᶠ k in atTop, s k = -a := by
    filter_upwards [hκ.tendsto_atTop.eventually_ge_atTop M] with k hk
    have h := hlt (κ k - M)
    rw [Nat.sub_add_cancel hk] at h
    exact max_eq_right (by linarith)
  have hstend : Tendsto s atTop (𝓝 (p.time : ℝ)) := by
    rw [hpt]
    exact tendsto_const_nhds.congr' (hsev.mono fun k hk => hk.symm)
  have hsmem : ∀ k, s k ∈ Ico (Z (φ (κ k))).shiftStart 0 := fun k =>
    ⟨le_max_left _ _, max_lt (LimitRow.shiftStart_lt _) (by linarith)⟩
  have hy := D.point_tendsto p hpstar s hstend hsmem
  have hd := hclose Y Z htol φ R C hZ a ha ρ hρ κ hκ κ' hκ' s (fun k => D.map k p) x p hsev
    hx hy hp
  have hd' : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + -a))
        (D.map (κ' k) (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z)) (x k) <
        ENNReal.ofReal r := by
    intro r hr
    filter_upwards [hd r hr] with k hk
    rw [← sub_eq_add_neg, hzp]
    exact hk
  have hcap := hslice Y Z φ R C M w hI hIn hcompat κ D.toLimitRowSpacetimeMapsAlong' (-a) z
    (hιs z) κ' hκ' x hd' (interior K') (isOpen_interior.mem_nhds (hKK' hzK))
  filter_upwards [hcap] with k hk
  obtain ⟨z', hz', -, he⟩ := hk
  exact ⟨_, ⟨z', interior_subset hz', rfl⟩, he⟩

/-! ## The capture over its children -/

/-- **The capture over glued maps tied to the convergence**, over Lane C's subconvergence and
the floor capture `LimitRowWindowFloorCaptureStatement''` (as
`codimTwoWindowCapture_of_children`). -/
theorem codimTwoWindowCapture'_of_children {n : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hCap : LimitRowWindowFloorCaptureStatement''.{u} E) :
    CodimTwoWindowCaptureStatementGen'.{u} E n := by
  intro _ _ Y X _ _ htol _ _ _ _ φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha N _ _ _ _ _ g
    L' D hwa
  have hZl : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have htolZ : Tendsto (fun i => ((X i).toLimitRow).tolerance) atTop (𝓝 0) := htol
  have ha0 : 0 < a := by linarith [ha.1]
  have hmain : ∀ K : Set N, IsCompact K → ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
      (∀ z ∈ Q, (z.time : ℝ) = -a) ∧
      ∀ᶠ j in atTop, Q ⊆ D.domain j ∧ ∀ x ∈ K, ∃ θ ∈ Q, L'.chart j x = D.map j θ := by
    intro K hK
    obtain ⟨r, hr, hrK⟩ := L'.radius_lower K hK
    obtain ⟨η, hη, c, hc, hcK⟩ := L'.density_lower K hK
    set ρ := min r (|-Real.log c - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * a)| + 1)⁻¹ with hρdef
    have hρ : 0 < ρ := lt_min hr (inv_pos.mpr (by positivity))
    obtain ⟨Q, hQc, hQs, hQt, hQcap⟩ := hCap Y (fun i => (X i).toLimitRow) htolZ φ R C hZl w M
      hlt hS hI hIn hcompat κ hκ D a ha0 hwa ρ hρ
    refine ⟨Q, hQc, hQs, hQt, (D.exhausts Q hQc hQs).and ?_⟩
    by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨κ', hκ'm, hκ'⟩ := Filter.extraction_of_frequently_atTop
      (hne.and_eventually (hrK.and hcK))
    have hbad : ∀ k, ∃ x ∈ K, ¬ ∃ θ ∈ Q, L'.chart (κ' k) x = D.map (κ' k) θ := by
      intro k
      by_contra h
      push Not at h
      exact (hκ' k).1 fun x hx => by
        obtain ⟨θ, hθ, he⟩ := h x hx
        exact ⟨θ, hθ, he⟩
    choose x hxK hxbad using hbad
    have hfloor : ∀ k, ((X (φ (κ (κ' k)))).toLimitRow).RegularScaleFloor' a ρ
        (L'.chart (κ' k) (x k)) := fun k =>
      limitRow_regularScaleFloor'_of_floors _ hr hc _ ((hκ' k).2.1 _ (hxK k))
        ((hκ' k).2.2 0 ⟨by linarith, hη.le⟩ _ (hxK k))
    obtain ⟨κ'', hκ''m, p, hp⟩ := hSub Y (fun i => (X i).toLimitRow) htolZ φ R C hZl a ha0 ρ hρ
      (fun k => κ (κ' k)) (hκ.comp hκ'm) (fun _ => a) tendsto_const_nhds
      (fun k => L'.chart (κ' k) (x k)) hfloor
    have hev := hQcap (fun k => κ' (κ'' k)) (hκ'm.comp hκ''m)
      (fun k => L'.chart (κ' (κ'' k)) (x (κ'' k))) (fun k => hfloor (κ'' k)) p hp
    obtain ⟨k, hk⟩ := hev.exists
    exact hxbad (κ'' k) hk
  classical
  by_cases hne : Nonempty R.flow.SpaceTime
  · let θ : ℕ → N → R.flow.SpaceTime := fun j x =>
      if h : ∃ θ, θ ∈ D.domain j ∧ (θ.time : ℝ) = -a ∧ D.map j θ = L'.chart j x then h.choose
      else hne.some
    refine ⟨θ, fun K hK => ?_⟩
    obtain ⟨Q, hQc, hQs, hQt, hev⟩ := hmain K hK
    refine ⟨Q, hQc, hQs, hQt, hev.mono fun j hj x hx => ?_⟩
    obtain ⟨θ', hθ'Q, hθ'⟩ := hj.2 x hx
    have hex : ∃ θ, θ ∈ D.domain j ∧ (θ.time : ℝ) = -a ∧ D.map j θ = L'.chart j x :=
      ⟨θ', hj.1 hθ'Q, hQt θ' hθ'Q, hθ'.symm⟩
    have hθ : θ j x = hex.choose := dite_eq_left hex
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    have heq : hex.choose = θ' :=
      D.injOn j _ h1 _ (hj.1 hθ'Q) (by rw [h2, hQt θ' hθ'Q]) (by rw [h3, hθ'])
    rw [hθ, heq]
    exact ⟨hθ'Q, hj.1 hθ'Q, hθ'⟩
  · have hN : IsEmpty N := ⟨fun x => by
      obtain ⟨Q, -, -, -, hev⟩ := hmain {x} isCompact_singleton
      obtain ⟨j, hj⟩ := hev.exists
      obtain ⟨θ, -, -⟩ := hj.2 x rfl
      exact hne ⟨θ⟩⟩
    refine ⟨fun _ x => (hN.false x).elim, fun K _ => ⟨∅, isCompact_empty, empty_subset _,
      fun _ h => h.elim, Filter.Eventually.of_forall fun _ x _ => (hN.false x).elim⟩⟩


/-- **The capture over glued maps tied to the convergence**, over Lane C's subconvergence and
compact capture, `ℛ ⊆ ℛ*`, and the two children. -/
theorem codimTwoWindowCapture'_of_floorChildren {n : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hLC : LimitRowRegularScaleLimitCompactStatement'.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hclose : LimitRowFloorPointsCloseStatement'.{u} E)
    (hslice : LimitRowSpacetimeMapsSliceCaptureStatement.{u} E) :
    CodimTwoWindowCaptureStatementGen'.{u} E n :=
  codimTwoWindowCapture'_of_children hSub
    (limitRowWindowFloorCapture''_of_children hLC hstar hclose hslice)

end RicciFlow.Bamler.Structure
