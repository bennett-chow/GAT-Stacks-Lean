/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550CompletenessTwoChildren

/-! # Theorem 15.50 (v): uniform local lines at equal entropy, over six children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof of (v), TeX lines 5393–5397, with
Theorem 15.45 (`Thm_NN_in_limit`, TeX lines 5245–5257) and the remark after it (TeX line 5259:
the null condition `eq_dnu_SS_0_condition` holds for almost every scale when `Δ ≥ 1`).

The frozen child `Thm1550EntropyLocalLinesStatement k` (`Thm1550CompletenessTwoChildren.lean`,
M2) is proved here (`thm1550EntropyLocalLines_of_children`) over six children.

## The proof (glue, proved here)

Fix `x ∈ ℛ_{(a,0)}` and `l`. Let `ε₀` be the constant of Theorem 15.45(b)
(`Thm1550EntropyBallStatement`). By Theorem 15.45(c) (`Thm1550EntropyScaleStatement`) choose
`τ > 0` with `t(x) - τ > a` and `∫_{τ/2}^{τ} 𝒩_x ≥ -ε₀ τ / 8`. Put
`ρ = ε₀ √(τ/2) / 2` and `δ = ρ / 2`. Let `z ∈ ℛ_{t(x)}` have the same integrated entropy.

1. *A good scale.* `σ ↦ 𝒩_z(σ)` is integrable on `[τ/2, τ]` (`Thm1550NashIntegrableStatement`)
   and `ν_{z; t(x) - σ}(𝒮) = 0` for almost every `σ` (`Thm1550SingularNullAeStatement`). If
   `𝒩_z(σ) < -ε₀` at almost every null scale `σ ∈ (τ/2, τ]`, then
   `∫_{τ/2}^{τ} 𝒩_z ≤ -ε₀ τ / 2 < -ε₀ τ / 8`, a contradiction. So some `σ ∈ [τ/2, τ]` is null
   with `𝒩_z(σ) ≥ -ε₀`. (The bound `𝒩 ≤ 0` is not needed.)
2. *A compact regular ball.* Theorem 15.45(b) and Lemma 15.16(g) at that scale give a compact
   `K ⊆ ℛ_{t(x)}` containing every regular point at distance `< ε₀ √σ / 2 ≥ ρ` from `z`
   (`Thm1550EntropyBallStatement`, `thm1550RegularBall`).
3. *Local lines.* Through every regular point near any `p ∈ ℛ_{t(x)}` passes a `y∞_l`-line of a
   common length (`Thm1550LocalUniformLinesStatement`: Picard–Lindelöf for the unit field
   `∇y∞_l` in a regular chart). A compact set of good points and these locally uniform lines
   give a line through `z` on `[-ρ/2, ρ/2]` (`Thm1550CompactLineChainingStatement`, generic).

## Children

* `Thm1550EntropyScaleStatement E` — Theorem 15.45(c) averaged (TeX line 5394).
* `Thm1550NashIntegrableStatement E` — integrability of `σ ↦ 𝒩_z(σ)` on `[τ/2, τ]`.
* `Thm1550SingularNullAeStatement E` — `ν_{z; t(z) - σ}(𝒮) = 0` for almost every `σ`.
* `Thm1550EntropyBallStatement E` — Theorem 15.45(b) with Lemma 15.16(g), at one null scale.
* `Thm1550LocalUniformLinesStatement E k` — locally uniform local lines (ODE in a chart).
* `Thm1550CompactLineChainingStatement` — generic metric spaces: chaining in a compact set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A compact regular ball of radius `ρ` at `z ∈ 𝒳_t`**: a compact set `K ⊆ ℛ_t` containing
every regular point of the slice at distance `< ρ` from `z` (the relative compactness in `ℛ_t`
of `B(z, ρ) ∩ ℛ_t`, as in an unscathed parabolic neighbourhood, Bamler II Definition 9.6). -/
def thm1550RegularBall {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (z : F.Slice t) (ρ : ℝ) :
    Prop :=
  ∃ K : Set (F.Slice t), IsCompact K ∧ K ⊆ regularSlice F t ∧
    ∀ w ∈ regularSlice F t, dist z w < ρ → w ∈ K

/-- Compact regular balls shrink. -/
theorem thm1550RegularBall.mono {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {z : F.Slice t}
    {ρ ρ' : ℝ} (h : thm1550RegularBall F t z ρ) (hρ : ρ' ≤ ρ) : thm1550RegularBall F t z ρ' := by
  obtain ⟨K, hK, hKS, hball⟩ := h
  exact ⟨K, hK, hKS, fun w hw hd => hball w hw (hd.trans_le hρ)⟩

/-! ## The generic child -/

/-- **Child (generic metric spaces): chaining local lines in a compact set.** Let `S ⊆ X` and
suppose that near every `p ∈ S` there are local `f`-lines in `S` of a common length through
every point of `S`. If `z ∈ S` and every point of `S` at distance `< ρ` from `z` lies in a
compact `K ⊆ S`, then through `z` passes an `f`-line in `S` on `[-ρ/2, ρ/2]`.

*Route.* The interiors of the neighbourhoods cover `K`; a finite subcover gives one length
`ε > 0` for every point of `K`. Step forward from `z` by `ε` (and backward with the reversed
curves): the base points stay at distance `≤ ρ/2 < ρ` from `z`, hence in `K`; glue the pieces
by the triangle inequality at the grid points (as in `UnitLineExtensionStatement`). Size:
200–300 lines.

*Truth check.* True in every pseudometric space. Not vacuous: `X = ℝ`, `S = K = [-1, 1]`,
`f = id`, `z = 0`, `ρ = 1`. -/
def Thm1550CompactLineChainingStatement : Prop :=
  ∀ (X : Type u) [PseudoMetricSpace X] (S K : Set X) (f : X → ℝ), IsCompact K → K ⊆ S →
    (∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ U, q ∈ S → ∃ c : ℝ → X, c 0 = q ∧
      (∀ σ ∈ Icc (-ε) ε, c σ ∈ S) ∧ LipschitzOnWith 1 c (Icc (-ε) ε) ∧
      ∀ σ ∈ Icc (-ε) ε, f (c σ) = f q + σ) →
    ∀ (z : X) (ρ : ℝ), 0 < ρ → z ∈ S → (∀ w ∈ S, dist z w < ρ → w ∈ K) →
      ∃ c : ℝ → X, c 0 = z ∧ (∀ σ ∈ Icc (-(ρ / 2)) (ρ / 2), c σ ∈ S) ∧
        LipschitzOnWith 1 c (Icc (-(ρ / 2)) (ρ / 2)) ∧
        ∀ σ ∈ Icc (-(ρ / 2)) (ρ / 2), f (c σ) = f z + σ

/-! ## The limit children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (Theorem 15.45(c), averaged; TeX line 5394).** For `x ∈ ℛ_{(a,0)}` and `ε > 0`
there is `τ > 0` with `t(x) - τ > a` and `∫_{τ/2}^{τ} 𝒩_x ≥ -ε τ`.

*Why true.* By Theorem 15.45(c) (`NashSmallScaleLowerBoundStatement'`, proved as
`nashSmallScaleLowerBound'_proved`, on a window `(a, 0)` of a far tail, transported by
`limitPointedNashRestrict`) there is `δ > 0` with `𝒩_x(σ) ≥ -ε` at every scale `σ < δ²` with
`ν_{x; t(x) - σ}(𝒮*) = 0`; this holds for almost every `σ`
(`Thm1550SingularNullAeStatement` and `ℛ ⊆ ℛ*`, `limitRowRegularStar`). Take
`τ < min(δ², t(x) - a)`: then `𝒩_x ≥ -ε` almost everywhere on `[τ/2, τ]`, so the integral is
`≥ -ε τ / 2` if `𝒩_x` is integrable there, and is the junk value `0` otherwise. Size: 150–250
lines.

*Truth check.* Not vacuous (rows `ℝ^k × N`); no `Δ`. -/
def Thm1550EntropyScaleStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ x ∈ thm1550Reg R.flow a, ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ a < (x.time : ℝ) - τ ∧
        -(ε * τ) ≤ thm1550IntNash R.flow (Module.finrank ℝ E) x τ

variable (E) in
/-- **Child (integrability of the pointed Nash entropy in the scale).** For `z ∈ ℛ_{(a,0)}` and
`τ > 0` with `t(z) - τ > a`, `σ ↦ 𝒩_z(σ)` is interval integrable on `[τ/2, τ]`.

*Why true.* At almost every `σ` (the null scales) `𝒩_z(σ)` is the limit of the rows' pointed
Nash entropies at converging points (`limitRowWindowEntropyConvergence`, with the null condition
from `Thm1550SingularNullAeStatement` and `ℛ ⊆ ℛ*`), which are continuous in `σ`, `≤ 0`
(`pointedNashEntropy_nonpos`) and `≥ -C(Y, τ)` (`limit_nashBaseBounds_uniform`,
`integrable_nashIntegrand_of_nashBaseBounds`, `NashLowerBound.lean`); an almost-everywhere limit
of measurable functions is almost everywhere measurable, and it is bounded on `[τ/2, τ]`.
Size: 200–350 lines.

*Truth check.* Not vacuous (rows `ℝ^k × N`, where `𝒩 ≡ 0`). -/
def Thm1550NashIntegrableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ z ∈ thm1550Reg R.flow a, ∀ τ : ℝ, 0 < τ → a < (z.time : ℝ) - τ →
        IntervalIntegrable (fun σ => limitPointedNash R.flow (Module.finrank ℝ E) z σ) volume
          (τ / 2) τ

variable (E) in
/-- **Child (the singular set is null at almost every scale; TeX line 5259).** For
`z ∈ ℛ_{(a,0)}`, for almost every `σ ∈ (0, t(z) - a)`, `ν_{z; t(z) - σ}(𝒮_{t(z) - σ}) = 0`.

*Why true.* On a good subsequence (`thm1528RadiusSelection`) the window `(a, 0)` of a far tail
has the `Δ = 1` space-time cover of `𝒮*` (`limitRowWindowStarSpaceTimeCoverGood`, from
`thm1528StarCoverPoleOne`) and the pole mass bound (`limitRowWindowPoleMass`), so
`ν_{z;s}(𝒮*_s) = 0` for almost every `s` (`limitRowWindowNullAeAt_of_cover`, as in
`thm1560RegularTimesDense`). Since `ℛ* ⊆ ℛ` (`limitRowStar_subset_regularPart`), `𝒮 ⊆ 𝒮*`,
and the window kernel is the kernel of `R.flow`; `s = t(z) - σ` is an affine change of
variable. Size: 150–250 lines.

*Truth check.* Uses `Δ = 1` only; no fixed-time nullity. -/
def Thm1550SingularNullAeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ z ∈ thm1550Reg R.flow a, ∀ᵐ σ : ℝ, ∀ hσ : 0 < σ, a < (z.time : ℝ) - σ →
        ∀ hs : (z.time : ℝ) - σ ∈ R.times,
          R.flow.kernel ⟨_, hs⟩ z.time
              (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ hσ.le) z.point
            {w | (⟨⟨_, hs⟩, w⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart} = 0

variable (E) in
/-- **Child (Theorem 15.45(b) and Lemma 15.16(g) at one null scale; TeX line 5396).** There is
`ε₀ > 0` such that: if `z ∈ ℛ_{(a,0)}`, `0 < σ < t(z) - a`, `ν_{z; t(z) - σ}(𝒮) = 0` and
`𝒩_z(σ) ≥ -ε₀`, then `z` has a compact regular ball of radius `ε₀ √σ / 2`.

*Why true.* As in `thm1560LocalSurvival_of_children` (`Thm1560LocalSurvivalProof.lean`): pass to
the subsequence of `thm1560WindowRadius` (radius `r̃`), work in the window `(a, 0)` of a far tail
with the rows `limitRowWindowNashSupportRow'`; `𝒩` is the same there
(`limitPointedNashRestrict`), and `ν(𝒮*) = ν(𝒮) = 0` since `ℛ ⊆ ℛ*`
(`limitRowRegularStar`). `thm1545b'` gives `z ∈ ℛ*` and `r̃(z) ≥ ε₀ √σ`; `lem1516g` gives an
extended open unscathed neighbourhood of radius `r̃(z)`, whose slice balls of radius
`< r̃(z)` have compact closure in `ℛ_{t(z)}`; transport it to `R.flow`
(`restrictRegularPartHomeomorph`) and take its image in the slice. Size: 300–400 lines.

*Truth check.* `ε₀` is the dimensional constant of 15.45(b). Not vacuous: on rows `ℝ^k × N`
every point of `ℛ` qualifies at small scales. -/
def Thm1550EntropyBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ z ∈ thm1550Reg R.flow a, ∀ σ : ℝ, ∀ hσ : 0 < σ, a < (z.time : ℝ) - σ →
        ∀ hs : (z.time : ℝ) - σ ∈ R.times,
          R.flow.kernel ⟨_, hs⟩ z.time
              (show (z.time : ℝ) - σ ≤ z.time from sub_le_self _ hσ.le) z.point
            {w | (⟨⟨_, hs⟩, w⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart} = 0 →
          -ε₀ ≤ limitPointedNash R.flow (Module.finrank ℝ E) z σ →
          thm1550RegularBall R.flow z.time z.point (ε₀ * Real.sqrt σ / 2)

variable (E) in
/-- **Child (locally uniform local lines; the ODE step of TeX line 5397).** With the hypotheses
of `Thm1550EntropyLocalLinesStatement`: for `t ∈ (a, 0)`, `l` and `p ∈ ℛ_t` there are a
neighbourhood `U` of `p` in `𝒳_t` and `ε > 0` such that through every `q ∈ U ∩ ℛ_t` passes a
`y∞_l`-line in `ℛ_t` on `[-ε, ε]`.

*Why true.* Take a regular chart `c` through `(t, p)`, restricted (`RegularChart.restrictOpen`)
so that its slice at `t` lies in `ℛ_{(a,0)}`. There `y∞_l` is smooth (`Thm1550Converges`, second
clause) and `|∇y∞_l| = 1` (`Thm1550Gram`). Picard–Lindelöf for the smooth field `∇y∞_l` gives
`ε` and a chart neighbourhood `V` of `p` such that the integral curve from every point of `V`
exists on `[-ε, ε]` inside a small chart ball on which the slice map is an isometry for the
Riemannian distance (`RegularChart.localIsometry`). Its `g_t`-speed is `1`, so it is
`1`-Lipschitz for `d_t`, and `d/dσ y∞_l = |∇y∞_l|² = 1`. `U` is the image of `V`, a
neighbourhood since the slice map is an open embedding at the time `t`. Size: 300–400 lines
(cf. `ChartGradientFlowStatement`, `Thm1569LocalFlowLineProof.lean`).

*Truth check.* Not vacuous (rows `ℝ^k × N`: translations). -/
def Thm1550LocalUniformLinesStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (p : R.flow.Slice t),
        p ∈ regularSlice R.flow t → ∃ U ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ U,
          q ∈ regularSlice R.flow t → ∃ c : ℝ → R.flow.Slice t, c 0 = q ∧
            (∀ σ ∈ Icc (-ε) ε, c σ ∈ regularSlice R.flow t) ∧
            LipschitzOnWith 1 c (Icc (-ε) ε) ∧
            ∀ σ ∈ Icc (-ε) ε, yinf l ⟨t, c σ⟩ = yinf l ⟨t, q⟩ + σ

/-! ## The glue -/

/-- **A good scale at equal integrated entropy.** If `f` is interval integrable on `[τ/2, τ]`,
`∫_{τ/2}^{τ} f ≥ -ε₀ τ / 8` and a property `P` holds at almost every scale, then some
`σ ∈ [τ/2, τ]` has `P σ` and `f σ ≥ -ε₀`. -/
theorem thm1550_exists_good_scale {f : ℝ → ℝ} {P : ℝ → Prop} {τ ε₀ : ℝ} (hτ : 0 < τ)
    (hε₀ : 0 < ε₀) (hf : IntervalIntegrable f volume (τ / 2) τ)
    (hI : -(ε₀ / 8 * τ) ≤ ∫ σ in τ / 2..τ, f σ) (hP : ∀ᵐ σ : ℝ, P σ) :
    ∃ σ ∈ Icc (τ / 2) τ, P σ ∧ -ε₀ ≤ f σ := by
  by_contra! hcon
  have hae : f ≤ᵐ[volume.restrict (Icc (τ / 2) τ)] fun _ => -ε₀ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hP] with σ hσ hmem
    exact (hcon σ hmem hσ).le
  have hle := intervalIntegral.integral_mono_ae_restrict (by linarith) hf
    intervalIntegrable_const hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  nlinarith

variable (E) in
/-- **`Thm1550EntropyLocalLinesStatement` (M2) over its six children.** -/
theorem thm1550EntropyLocalLines_of_children {k : ℕ}
    (hScale : Thm1550EntropyScaleStatement.{u} E)
    (hInt : Thm1550NashIntegrableStatement.{u} E)
    (hNull : Thm1550SingularNullAeStatement.{u} E)
    (hBall : Thm1550EntropyBallStatement.{u} E)
    (hLoc : Thm1550LocalUniformLinesStatement.{u} E k)
    (hChain : Thm1550CompactLineChainingStatement.{u}) :
    Thm1550EntropyLocalLinesStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker x hx l
  obtain ⟨ε₀, hε₀, hball⟩ := hBall
  obtain ⟨τ, hτ, hτa, hτI⟩ := hScale Y Z hlim φ R C hZ a M hlt hS x hx (ε₀ / 8) (by positivity)
  set ρ : ℝ := ε₀ * Real.sqrt (τ / 2) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < Real.sqrt (τ / 2) := Real.sqrt_pos.2 (by linarith)
    positivity
  refine ⟨τ, hτ, hτa, ρ / 2, by positivity, ?_⟩
  intro z hzr hzA
  set zz : R.flow.SpaceTime := ⟨x.time, z⟩ with hzz
  have hzReg : zz ∈ thm1550Reg R.flow a := ⟨hzr, hx.2.1, hx.2.2⟩
  have hfI := hInt Y Z hlim φ R C hZ a M hlt hS zz hzReg τ hτ hτa
  have hnull := hNull Y Z hlim φ R C hZ a M hlt hS zz hzReg
  have hI' : -(ε₀ / 8 * τ) ≤
      ∫ σ in τ / 2..τ, limitPointedNash R.flow (Module.finrank ℝ E) zz σ := by
    have h := hτI
    unfold thm1550IntNash at h hzA
    rw [hzA]
    exact h
  obtain ⟨σ, hσI, hσP, hσN⟩ := thm1550_exists_good_scale hτ hε₀ hfI hI' hnull
  have hσ0 : 0 < σ := by linarith [hσI.1]
  have hσa : a < (zz.time : ℝ) - σ := by
    change a < (x.time : ℝ) - σ
    linarith [hσI.2]
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hs : (zz.time : ℝ) - σ ∈ R.times :=
    hmem _ (by change (x.time : ℝ) - σ ≤ 0; linarith [hx.2.2])
  have hB := hball Y Z hlim φ R C hZ a M hlt hS zz hzReg σ hσ0 hσa hs (hσP hσ0 hσa hs) hσN
  have hρσ : ρ ≤ ε₀ * Real.sqrt σ / 2 := by
    have := Real.sqrt_le_sqrt hσI.1
    rw [hρ]
    gcongr
  obtain ⟨K, hK, hKS, hKb⟩ := hB.mono hρσ
  obtain ⟨c, hc0, hcS, hcL, hcf⟩ := hChain (R.flow.Slice x.time) (regularSlice R.flow x.time) K
    (fun w => yinf l ⟨x.time, w⟩) hK hKS
    (fun p hp => hLoc Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie hker x.time hx.2.1 hx.2.2 l p hp) z ρ hρ0 hzr hKb
  exact ⟨c, hc0, hcS, hcL, hcf⟩

end RicciFlow.Bamler.Structure
