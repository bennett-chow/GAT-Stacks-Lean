/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowShiftRadialMassProof
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # The two shift leaves of RowSplitLarge over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5803–5834), `Lem_tdrrm` (line 4747), `Cl_rrm_RRstar_conv` (a) (line 4764);
Bamler II, Theorem 9.31.

* `codimTwoTdrrmRowShiftRadiusFloor_of_children` proves the frozen
  `CodimTwoTdrrmRowShiftRadiusFloorStatementGen` over
  - `CodimTwoTdrrmRowShiftWorldlineRegularStatementGen` (the chart worldline converges, at each
    time of `[-s, -a]`, within `C` to a regular point: the static limit, `Lem_tdrrm`, and
    `ψᵢ^* ∂_t → ∂_t`), and
  - `CodimTwoBadRowRegularLimitRadiusFloorStatementGen` (`Cl_rrm_RRstar_conv` (a): row points
    converging within `C` to a regular point have a positive curvature-radius floor).
  The parent proof is the `√`-time modulus of `r_Rm` (`curvatureRadius_le_add_sqrt_time`) and
  compactness of `[-s, -a]`.
* `codimTwoTdrrmRowShiftRadialLocalLower_of_children` proves the frozen
  `CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen` over
  - `CodimTwoTdrrmRowShiftRadialSliceLowerStatementGen` (the bound `q^{(r)}ᵢ ≥ q∞(z) - ε` on a
    `g_{t'}`-ball about `x'ᵢ` at the single time `t' = Tᵢ - s`), and
  - `CodimTwoTdrrmRowShiftRadialBackwardStatementGen` (backward stability: on a short backward
    window, small `g_t`-balls about `x'ᵢ` lie in a given `g_{t'}`-ball and `q^{(r)}ᵢ` drops by
    at most `ε`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The radius floor: children -/

variable (E) in
/-- **Child (the chart worldline converges to regular points).** In the situation of
`CodimTwoTdrrmRowShiftRadiusFloorStatementGen`, for every `z`, `s ≥ a` and `t₀ ∈ [-s, -a]`, the
row points `x'ᵢ = ψᵢ(z)` read at the relative times `τᵢ` (eventually `t₀`) converge within `C`
to a regular point `p` of the limit.

Why true. The rows are almost static (`Cl_eps_static`, `CodimTwoAlmostStaticStatementGen`), so
the limit is static; by `Lem_tdrrm` the trajectory `γ` of `∂_t` through `(z, -a)` is defined on
`[-s, -a]` inside `ℛ`. By Theorem 9.31 (`ψᵢ^* ∂_t → ∂_t`) the row worldline
`t ↦ (x'ᵢ, Tᵢ + t)`, which is the trajectory of `∂_t` in the row, converges on `[-s, -a]` to `γ`,
starting from `x'ᵢ → (z, -a)` within `C` (`hpt`); take `p = γ(t₀)`. The times `τᵢ` absorb the
early rows whose slabs start after `t₀`; convergence within `C` is a tail property. -/
def CodimTwoTdrrmRowShiftWorldlineRegularStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ z, ∀ s : ℝ, a ≤ s → ∀ t₀ ∈ Icc (-s) (-a),
        ∃ p : R.flow.SpaceTime, p ∈ R.flow.regularPart ∧ ∃ τ : ℕ → ℝ,
          (∀ᶠ i in atTop, τ i = t₀) ∧
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ τ
            (fun i => L.chart i z) p

variable (E) in
/-- **Child (`Cl_rrm_RRstar_conv` (a) on bad rows).** Along an `𝔽`-limit of bad rows, row points
`xᵢ` read at relative times `τᵢ` (eventually `t₀ < 0`) converging within `C` to a regular point
`p` have a positive curvature-radius floor at `Tᵢ + t₀` on late rows.

Why true. `ℛ ⊆ ℛ*` (`limitRowRegularStar`); near a point of `ℛ*` the convergence is smooth
(Theorem 9.31), so for a compact neighbourhood `K ⊆ ℛ*` of `p` the rows have
`r_Rm ≥ r(K) > 0` on the images of `K` (`radius_lower`), and `xᵢ` lies in these images on late
rows (Theorem 9.31(c), Bamler III l.4772–4779). -/
def CodimTwoBadRowRegularLimitRadiusFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ t₀ : ℝ, t₀ < 0 → ∀ τ : ℕ → ℝ, (∀ᶠ i in atTop, τ i = t₀) →
      ∀ (x : ∀ i, (X (φ (σ i))).M) (p : R.flow.SpaceTime), p ∈ R.flow.regularPart →
      LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ τ x p →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop,
        ENNReal.ofReal r ≤ curvatureRadius (X (φ (σ i))).S (x i) ((X (φ (σ i))).T + t₀)

/-! ## The `√`-time modulus of the curvature radius on a bad row -/

/-- **A floor persists for a short time.** On a bad row, `r_Rm(x, t₀) ≥ r` gives
`r_Rm(x, t) ≥ r/2` for `|t - t₀| ≤ r² / (8 (n² + 1))` inside the window. -/
theorem CodimTwoBadRowGen.half_floor_of_floor {n : ℕ} {Y : ℝ} (W : CodimTwoBadRowGen.{u} E n Y)
    (x : W.M) {t t₀ r : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart W.T W.tolerance 1) W.T)
    (ht₀ : t₀ ∈ Icc (splittingStart W.T W.tolerance 1) W.T)
    (hgap : |t - t₀| ≤ r ^ 2 / (4 * (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1))))
    (hfl : ENNReal.ofReal r ≤ curvatureRadius W.S x t₀) :
    ENNReal.ofReal (r / 2) ≤ curvatureRadius W.S x t := by
  have hS : IsSolutionOn W.S :=
    W.flow.isSolutionOn_of_ordConnected W.interval W.toLimitRow.start_lt W.window
  have hmod := curvatureRadius_le_add_sqrt_time W.S hS W.interval W.regular
    (W.window ht) (W.window ht₀) x
  set c : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hc
  have hc0 : 0 < c := by positivity
  have hsq : Real.sqrt (c * |t - t₀|) ≤ r / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : c * |t - t₀| ≤ c * (r ^ 2 / (4 * c)) := mul_le_mul_of_nonneg_left hgap hc0.le
    have e : c * (r ^ 2 / (4 * c)) = (r / 2) ^ 2 := by field_simp; ring
    linarith
  have hsplit : ENNReal.ofReal r = ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  have h1 : ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) ≤
      curvatureRadius W.S x t + ENNReal.ofReal (r / 2) := by
    rw [← hsplit]
    exact hfl.trans (hmod.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsq)))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

/-! ## The radius floor: assembly -/

/-- **The worldline radius floor over its two children.** -/
theorem codimTwoTdrrmRowShiftRadiusFloor_of_children {n : ℕ}
    (hW : CodimTwoTdrrmRowShiftWorldlineRegularStatementGen.{u} E n)
    (hB : CodimTwoBadRowRegularLimitRadiusFloorStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftRadiusFloorStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
  -- a floor at each time of `[-s, -a]`
  have key : ∀ t₀ ∈ Icc (-s) (-a), ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal r ≤ curvatureRadius (X (φ (σ i))).S (L.chart i z) ((X (φ (σ i))).T + t₀) := by
    intro t₀ ht₀
    obtain ⟨p, hp, τ, hτ, hconv⟩ := hW hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has t₀ ht₀
    exact hB hdim Y X htol φ R C hRC σ hσ t₀ (by linarith [ht₀.2, ha.1]) τ hτ _ p hp hconv
  choose! r hr hev using key
  set c : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hc
  have hc0 : 0 < c := by positivity
  set δ : ℝ → ℝ := fun j => r j ^ 2 / (4 * c) with hδ
  -- a finite subcover of `[-s, -a]`
  obtain ⟨b, hbI, hbfin, hcov⟩ := (isCompact_Icc (a := -s) (b := -a)).elim_finite_subcover_image
    (b := Icc (-s) (-a)) (c := fun j => Ioo (j - δ j) (j + δ j)) (fun _ _ => isOpen_Ioo)
    (fun t ht => mem_biUnion ht ⟨by
      have := hr t ht
      have : 0 < δ t := by positivity
      linarith, by
      have := hr t ht
      have : 0 < δ t := by positivity
      linarith⟩)
  have hamem : -a ∈ Icc (-s) (-a) := ⟨by linarith, le_rfl⟩
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ j ∈ b, r₀ ≤ r j / 2 := by
    classical
    refine ⟨(insert (-a) hbfin.toFinset).inf' (Finset.insert_nonempty _ _) (fun j => r j / 2),
      ?_, fun j hj => Finset.inf'_le _ (Finset.mem_insert_of_mem (hbfin.mem_toFinset.2 hj))⟩
    rw [Finset.lt_inf'_iff]
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact half_pos (hr _ hamem)
    · exact half_pos (hr _ (hbI (hbfin.mem_toFinset.1 hj)))
  refine ⟨r₀, hr₀, ?_⟩
  have hψ : Tendsto (fun i => φ (σ i)) atTop atTop := (hRC.1.comp hσ).tendsto_atTop
  filter_upwards [hbfin.eventually_all.2 fun j hj => hev j (hbI hj),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 1)] with i hi hstart t ht
  set W := X (φ (σ i)) with hWdef
  obtain ⟨j, hjb, hj⟩ := mem_iUnion₂.1 (hcov ⟨by linarith [ht.1], by linarith [ht.2]⟩ :
    t - W.T ∈ ⋃ j ∈ b, Ioo (j - δ j) (j + δ j))
  have hjI := hbI hjb
  have hrj := hr j hjI
  have hgap : |t - (W.T + j)| ≤ r j ^ 2 / (4 * c) := by
    rw [abs_le]
    constructor <;> [linarith [hj.1]; linarith [hj.2]]
  have hhalf := W.half_floor_of_floor (L.chart i z) hrj
    ⟨by linarith [ht.1], by linarith [ht.2, ha.1]⟩
    ⟨by linarith [hjI.1], by linarith [hjI.2, ha.1]⟩ hgap (hi j hjb)
  exact (ENNReal.ofReal_le_ofReal (hle j hjb)).trans hhalf

/-! ## The radial local lower bound: children -/

variable (E) in
/-- **Child (the radial potential near the worldline point at the single time `Tᵢ - s`).** In
the situation of `CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen`, for `q∞(z) > 0`, `s ≥ a`,
`r > 0` and `ε > 0` there is `ρ > 0` with `q^{(r)}ᵢ(Tᵢ - s, x) ≥ q∞(z) - ε` for `x` in the
`g_{Tᵢ - s}`-ball `B(x'ᵢ, ρ)` on late rows.

Why true (the source, lines 5826–5834). `q^{(r)}ᵢ - q^{(1)}ᵢ → 0` uniformly on the window
(almost selfsimilarity, as in `codimTwoTdrrmRatioRadialLocalLower`). The limit is static and
`∂_t q∞ = 0`; the trajectory of `∂_t` through `(z, -a)` stays in `ℛ` on `[-s - 1, -a]`
(`Lem_tdrrm`), and by Theorem 9.31 (`ψᵢ^* ∂_t → ∂_t`) the row points `(x'ᵢ, Tᵢ - s)` converge to
its point at time `-s`, near which the scale-one radial functions converge locally smoothly to
`q∞`, whose value there is `q∞(z)`. -/
def CodimTwoTdrrmRowShiftRadialSliceLowerStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ z, 0 < q z → ∀ s : ℝ, a ≤ s → ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
          ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
          ∀ x ∈ riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric ((X (φ (σ (χ i)))).T + -s))
            (L.chart (χ i) z) ρ,
            q z - ε ≤ almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) ((X (φ (σ (χ i)))).T + -s) x

variable (E) in
/-- **Child (backward stability near the worldline point).** In the situation of
`CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen`, for `s ≥ a`, `r > 0`, `ε > 0` and `ρ > 0`
there are `ρ', τ₂ > 0` such that on late rows, for `t ∈ [t' - 2τ₂, t']` (`t' = Tᵢ - s`) and `x`
in the `g_t`-ball `B(x'ᵢ, ρ')`: `x` lies in the `g_{t'}`-ball `B(x'ᵢ, ρ)`, and
`q^{(r)}ᵢ(t, x) ≥ q^{(r)}ᵢ(t', x) - ε`.

Why true. The worldline radius floor (`CodimTwoTdrrmRowShiftRadiusFloorStatementGen` at `s + 1`)
bounds `|Rm|` on a parabolic neighbourhood of `(x'ᵢ, t')`, so the metrics `g_t`, `t ∈ [t' - 2τ₂,
t']`, are uniformly equivalent there (distance distortion), giving the ball inclusion for
`ρ' ≤ ρ / 2` and `τ₂` small. On that neighbourhood the kernel `K(p, Tᵢ; ·)` is bounded above and
below (the density floor of Theorem 9.31 at the regular limit point of the worldline) and the
splitting coordinates are bounded (`L.CoordinateLimit`), so parabolic interior estimates bound
`∂_t q^{(r)}ᵢ` uniformly; take `τ₂` small. -/
def CodimTwoTdrrmRowShiftRadialBackwardStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ z, ∀ s : ℝ, a ≤ s → ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ ρ : ℝ, 0 < ρ →
          ∃ ρ' : ℝ, 0 < ρ' ∧ ∃ τ₂ : ℝ, 0 < τ₂ ∧ ∀ᶠ i in atTop,
          ∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ₂) ((X (φ (σ (χ i)))).T + -s),
          ∀ x ∈ riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric t) (L.chart (χ i) z) ρ',
            x ∈ riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric ((X (φ (σ (χ i)))).T + -s))
              (L.chart (χ i) z) ρ ∧
            almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) ((X (φ (σ (χ i)))).T + -s) x - ε ≤
            almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x

/-! ## The radial local lower bound: assembly -/

/-- **The shift radial local lower bound over its two children.** -/
theorem codimTwoTdrrmRowShiftRadialLocalLower_of_children {n : ℕ}
    (hS : CodimTwoTdrrmRowShiftRadialSliceLowerStatementGen.{u} E n)
    (hT : CodimTwoTdrrmRowShiftRadialBackwardStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z hqz s has r hr
  have hε : 0 < q z / 8 := by positivity
  obtain ⟨ρ, hρ, h1⟩ := hS hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq z hqz s has r hr (q z / 8) hε
  obtain ⟨ρ', hρ', τ₂, hτ₂, h2⟩ := hT hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq z s has r hr (q z / 8) hε ρ hρ
  refine ⟨ρ', hρ', τ₂, hτ₂, ?_⟩
  filter_upwards [h1, h2] with i hi1 hi2 t ht x hx
  obtain ⟨hxb, hdrop⟩ := hi2 t ht x hx
  have := hi1 x hxb
  linarith

end RicciFlow.Bamler.Structure
