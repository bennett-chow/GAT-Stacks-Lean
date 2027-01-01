/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCylinderCurvatureSmallChildren

/-! # Child 9a-1 (cylinder image capture) over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (a) `C^∞` convergence on `ℛ`, (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C`); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, l.7143–7146.

`limitRowCylinderImageCapture_of_children` proves the frozen
`LimitRowCylinderImageCaptureStatement` (9a-1, `CentredLimitCylinderCurvatureSmallChildren.lean`)
over two children with the window binders of 9a-1, split as its docstring prescribes:

* `LimitRowChartBallCaptureStatement` (**9a-1a, step (ii): capture at `t₀`**): a `g(T + t₀)`-ball
  of radius `r₀ / 2` about `ψ_k(c(q, t₀))` is eventually `ψ_k` of chart points of the compact
  closed `g_c(t₀)`-ball `B̄(q, r₀)` at the time `t₀`;
* `LimitRowWorldlineChartCaptureStatement` (**9a-1b, steps (iii)+(iv): the nearly static image
  worldlines and capture at `s`**): for a compact `K₀` of the chart carrier there is a compact
  `L` of chart points at times in `[t₁, t₂]` such that eventually, for `q' ∈ K₀` and
  `s ∈ [t₁, t₂]`, the static point `ψ_k(c(q', t₀))` is `ψ_k` of a point of `L` at the time `s`.

Step (i), the centre, is Lane A's proved `limitRowConvergeImageClose`. The glued maps of both
children are along the whole sequence (`κ = id`); the assembly reindexes along `κ`.

No `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, `hCharts`,
`Unif`, Nash-transfer or `ℛ = ℛ*` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child 9a-1a: capture of a large row ball at one chart time** (Bamler II Theorem 9.31(a) at
order `0`). In the window setting, for glued maps `ψ = D.map` along the whole sequence, a regular
chart `c` and a chart time `t₀` whose chart points all lie in `ℛ*`: if the closed
`g_c(t₀)`-ball `B̄(q, r₀)` is compact, then eventually every point of the `g_k(T_k + t₀)`-ball of
radius `r₀ / 2` about `ψ_k(c(q, t₀))` is `ψ_k(c(q', t₀))` for some `q' ∈ B̄(q, r₀)`.

*Why true (route).* `c(B̄(q, r₀) × {t₀})` is a compact subset of `ℛ*`; cover `B̄(q, r₀)` by
finitely many compact coordinate balls of atlas charts with open interiors covering it. By
`slice_metric` at order `0` and the uniform coercivity of `g_c(t₀)` there, eventually
`g_c(t₀) ≤ 2 ψ_k^* g_k(T_k + t₀)` on the union (`exists_coercive_of_pos_on`, as in
`LimitRowGlueMapsCore.exists_nhds_sliceCapture`), and the union lies in `U_k` (`exhausts`). On
the open union `V` the slice `q' ↦ ψ_k(c(q', t₀))` is smooth (`slice_smooth`), an immersion
between manifolds of dimension `dim E` (`dim_eq`), hence a local diffeomorphism, and injective
(`injOn`). `ball_subset_image_of_metric_lower_on_opens` with `L = √2` gives the capture of the
ball of radius `r₀ / √2 ≥ r₀ / 2`. Size: 250–350 lines.

*Refute verdict.* Not vacuous (static flat rows, `ψ_k` the identity coordinates). Quantifiers:
`r₀` and `q` before `k`. Junk values: `D.map k` is total, but the compact chart image lies in
`U_k` eventually, so only genuine images are read; `ℛ*` at `t₀` places `T_k + t₀` in the row
slab. The compactness binder is what makes the radius `r₀` arbitrary (no completeness of `g_c`
is otherwise available). -/
def LimitRowChartBallCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (t₀ : ℝ) (ht₀ : t₀ ∈ c.times),
        (∀ q' : c.Carrier,
          c.toSpaceTime (q', ⟨t₀, ht₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ (q : c.Carrier) (r₀ : ℝ), 0 < r₀ →
        IsCompact (riemannianClosedBallOf (c.metric t₀) q r₀) →
        ∀ᶠ k in atTop, ∀ y : (Z (φ k)).M,
          riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + t₀))
              (D.map k (c.toSpaceTime (q, ⟨t₀, ht₀⟩))) y < ENNReal.ofReal (r₀ / 2) →
            ∃ q' ∈ riemannianClosedBallOf (c.metric t₀) q r₀,
              D.map k (c.toSpaceTime (q', ⟨t₀, ht₀⟩)) = y

variable (E) in
/-- **Child 9a-1b: the static images of a compact chart set are images at every nearby time**
(Bamler II Theorem 9.31(a),(b)). In the window setting, for glued maps `ψ = D.map` along the whole
sequence, a regular chart `c`, `t₀ ∈ [t₁, t₂] ⊆ interior c.times` with the chart points at times
in `[t₁, t₂]` in `ℛ*`, and a compact `K₀` of the chart carrier: there is a compact set `L` of chart
points of `c` at times in `[t₁, t₂]` such that eventually, for every `q' ∈ K₀` and
`s ∈ [t₁, t₂]`, the (static) row point `ψ_k(c(q', t₀))` is `ψ_k` of a point of `L` at time `s`.

*Why true (route).* Let `K₁` be a compact neighbourhood of `K₀` in the chart carrier and
`L = c(K₁ × [t₁, t₂])`, compact, inside `ℛ*` by the binder. (iii) By `time_vector` and
`joint_metric` on `L`, `sup_{q' ∈ K₀, s ∈ [t₁, t₂]} d_{g_k(T_k + s)}(ψ_k c(q', s), ψ_k c(q', t₀))
→ 0` (the uniform, two-sided form of Lane A's `LimitRowImageWorldlineStaticStatement`: the
worldline speed `|∂_s ψ_k c(q', s)|` tends to `0` uniformly on `L`, and the row metrics are
uniformly comparable along the short image worldlines under the curvature-radius floor
`radius_lower` on `L`). (iv) As in 9a-1a at each time `s`, uniformly for `s ∈ [t₁, t₂]` and
`q' ∈ K₀` (coordinate balls of a fixed radius inside `K₁`, `slice_metric` / `joint_metric` at
order `0`), a `g_k(T_k + s)`-ball of a fixed radius `ρ` about `ψ_k c(q', s)` lies in
`ψ_k(c(K₁, s))`. For large `k` the distance in (iii) is `< ρ`. Size: 400–600 lines (it contains
the open child (a) of `LimitRowImageWorldlineCloseProof.lean`, made uniform).

*Refute verdict.* Not vacuous (static flat rows, `ψ_k` the identity coordinates, `L = c(K₀ ×
[t₁, t₂])`). Quantifiers: `L` depends on `K₀` only, before `k`; one `k`-threshold for all `q'` and
`s`. Junk values: `D.map k` is total, but `L ⊆ U_k` eventually (`exhausts`). `[t₁, t₂]` is
interior to the chart times, so `time_vector` has two-sided control; the claim is made both
forward and backward from `t₀`, and the distortion estimate is symmetric. No staticity of the
limit is assumed: the limit metric may vary in time. -/
def LimitRowWorldlineChartCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (t₀ t₁ t₂ : ℝ) (ht₀ : t₀ ∈ c.times),
        t₀ ∈ Icc t₁ t₂ → Icc t₁ t₂ ⊆ interior c.times →
        (∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ →
          c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ K₀ : Set c.Carrier, IsCompact K₀ →
        ∃ L : Set R.flow.SpaceTime, IsCompact L ∧
          (∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
            y = c.toSpaceTime (q', ⟨s, hs⟩)) ∧
          ∀ᶠ k in atTop, ∀ q' ∈ K₀, ∀ s ∈ Icc t₁ t₂, ∃ y' ∈ L, (y'.time : ℝ) = s ∧
            D.map k y' = D.map k (c.toSpaceTime (q', ⟨t₀, ht₀⟩))

/-! ## The assembly -/

/-- **Child 9a-1 over children 9a-1a and 9a-1b.** Put `ρ = |R_b| + 1` and
`K₀ = B̄_{g_c(t₀)}(q, 2ρ)` (compact inside the compact closure of the ball of radius `2ρ + 1`).
(i) `x_n` is eventually within `1` of `ψ_{κ n}(c(q, t₀))` (`limitRowConvergeImageClose`), so the
`g(T + t₀)`-ball `B(x_n, R_b)` lies in the ball of radius `ρ` about `ψ_{κ n}(c(q, t₀))`; (ii) 9a-1a
writes its points as `ψ_{κ n}(c(q', t₀))` with `q' ∈ K₀`; (iii)+(iv) 9a-1b moves them to every
time `s ∈ [t₁, t₂]` inside one compact `L`. -/
theorem limitRowCylinderImageCapture_of_children
    (hA : LimitRowChartBallCaptureStatement.{u} E)
    (hB : LimitRowWorldlineChartCaptureStatement.{u} E) :
    LimitRowCylinderImageCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c t₀ t₁ t₂ ht₀ ht₀I hint hstar hcpt q κ
    hκ x _ hconv Rb
  set ρ : ℝ := |Rb| + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  set K₀ := riemannianClosedBallOf (c.metric t₀) q (2 * ρ) with hK₀
  have hK₀c : IsCompact K₀ := by
    refine (hcpt q (2 * ρ + 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_le
        (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (c.metric t₀) q)
        continuous_const
    · intro z hz
      have hz' : riemannianEDistOf (c.metric t₀) q z ≤ ENNReal.ofReal (2 * ρ) := hz
      have hlt : riemannianEDistOf (c.metric t₀) q z < ENNReal.ofReal (2 * ρ + 1) :=
        hz'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
      exact subset_closure hlt
  have hstar₀ : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨t₀, ht₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun q' => hstar q' t₀ ht₀ ht₀I
  obtain ⟨L, hLc, hLchart, hLev⟩ := hB Y Z htol φ R C hZ a M hlt hS hI hIn hcompat
    D.toLimitRowSpacetimeMapsAlong' c t₀ t₁ t₂ ht₀ ht₀I hint hstar K₀ hK₀c
  have hAev := hA Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D.toLimitRowSpacetimeMapsAlong'
    c t₀ ht₀ hstar₀ q (2 * ρ) (by positivity) hK₀c
  have hcen := limitRowConvergeImageClose htol hZ hlt D (hstar₀ q) hκ hconv 1 one_pos
  refine ⟨L, hLc, hLchart, ?_⟩
  filter_upwards [hκ.tendsto_atTop.eventually hAev, hκ.tendsto_atTop.eventually hLev, hcen]
    with n hnA hnB hnc
  intro y hy s hs
  have hyc : riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t₀))
      (D.map (κ n) (c.toSpaceTime (q, ⟨t₀, ht₀⟩))) y < ENNReal.ofReal (2 * ρ / 2) := by
    rw [show 2 * ρ / 2 = 1 + |Rb| by rw [hρ]; ring,
      ENNReal.ofReal_add zero_le_one (abs_nonneg Rb)]
    refine (riemannianEDistOf_triangle _ _ (x n) _).trans_lt (ENNReal.add_lt_add hnc ?_)
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (le_abs_self Rb))
  obtain ⟨q', hq'K, hq'y⟩ := hnA y hyc
  obtain ⟨y', hy'L, hy't, hy'map⟩ := hnB q' hq'K s hs
  exact ⟨y', hy'L, hy't, hy'map.trans hq'y⟩

end RicciFlow.Bamler.Structure
