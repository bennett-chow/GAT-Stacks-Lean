/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # Theorem 15.28(a) through the pole-truncated Proposition 15.26

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4991–4995) over Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935), in the setting of Subsection `subsec_setup_limit`
(l.4471–4480, `I_i = (-T_i, 0]`).

`thm1528Cover_of_pole` proves `Thm1528CoverStatement` without
`Thm1528FullSublevelCoverStatement`, from the proved pole-truncated cover
`thm1528FullSublevelCoverPole`, the proved radius selection `thm1528RadiusSelection`, the
existing child `LimitRowWindowRadiusTransferStatement` (only for `𝒮* ⊆ 𝒮`, as in
`thm1528Cover_of_children`), and one new child for `Δ > n + 2`.

## Why the pole truncation suffices

Theorem 15.28(a) only covers `𝒮* = {r̃_Rm = 0}`. Truncating a row at its pole
(`LimitRow.poleTrunc`: the time domain becomes the window `[Tᵢ - εᵢ⁻¹, Tᵢ]`) does not change its
slab pair (definitionally), so `(φ, R, C)` is still a limit, and changes the curvature radius
only near the pole: `r ≤ r^tr` and `min (r^tr, ρ) ≤ r` once `ρ² ≤ -t` and `ρ² ≤ t - shiftStart`
(`poleTrunc_curvatureRadius_ge`, `poleTrunc_min_curvatureRadius_le`). At a limit time `t < 0`
this gives `r̃ = 0 ⇒ r̃^tr = 0` (`thm1528_radius_zero_poleTrunc`, by the padding argument of
`thm1528_radius_agree`). So the pole cover of `{r̃^tr ≤ r/3}` covers `𝒮*`, and the recentring
of `thm1528Cover_of_children` finishes. No pseudolocality is needed: the sublevel sets of the
two radii differ on the near-pole band, but their zero sets agree at every negative time.

## Child

* `Thm1528StarEmptyLargeDeltaStatement` (`Δ > n + 2`, where `k = n + 2 - Δ < 0` and the pole
  cover does not apply): `𝒮*` is empty. *Why true:* for `Δ ≥ n + 3` the strong-splitting
  alternative of Assumption 15.6 is trivial (`isStronglySplit_of_nonpos`), so
  `CanonicalSplittingRegularity n Δ` bounds `r_Rm ≥ ε r` at every row point whose entropy at
  scale `r` is `≥ -Y'`; near a limit point at a window time the row entropies at a fixed scale
  are bounded below (entropy oscillation, Bamler I), so `r̃ > 0` there. (If CSR fails for such
  `Δ`, the statement is vacuous.) The frozen statement needs the same content at `Δ > n + 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Rows truncated at their pole -/

namespace LimitRow

variable {Y : ℝ} (X : LimitRow.{u} E Y)

/-- **The row truncated at its pole**: the same solution on the window `[Tᵢ - εᵢ⁻¹, Tᵢ]`. -/
def poleTrunc : LimitRow.{u} E Y where
  M := X.M
  D := RealTimeInterval.closed (splittingStart X.T X.tolerance 1) X.T X.start_lt.le
  S := ⟨X.S.base⟩
  interval := ordConnected_Icc
  regular := by
    change interior (Icc _ _) ⊆ Ioo _ _
    rw [interior_Icc]
  flow := X.flow.mono X.window
  K := X.K
  kernel := X.kernel.mono X.window
  p := X.p
  T := X.T
  tolerance := X.tolerance
  tolerance_mem := X.tolerance_mem
  window := fun _ h => h
  entropy := X.entropy

theorem isGreatest_poleTrunc : IsGreatest X.poleTrunc.D.carrier X.poleTrunc.T :=
  isGreatest_Icc X.start_lt.le

/-- Truncation can only raise the curvature radius. -/
theorem poleTrunc_curvatureRadius_ge (x : X.M) (t : ℝ) :
    curvatureRadius X.S x t ≤ curvatureRadius X.poleTrunc.S x t :=
  curvatureRadius_le_of_carrier_subset X.S X.poleTrunc.S rfl X.window x t

/-- Away from the pole and the start, truncation at `ρ` does not change the radius. -/
theorem poleTrunc_min_curvatureRadius_le {x : X.M} {t ρ : ℝ} (h1 : ρ ^ 2 ≤ X.T - t)
    (h2 : ρ ^ 2 ≤ t - splittingStart X.T X.tolerance 1) :
    min (curvatureRadius X.poleTrunc.S x t) (ENNReal.ofReal ρ) ≤ curvatureRadius X.S x t := by
  unfold curvatureRadius
  apply thm1528Pole_min_parabolicBoundRadius_le
  intro s _ hst
  have h := abs_le.mp hst
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end LimitRow

/-- Truncating the rows at their poles does not change the limit family. -/
theorem limitRowFamily_poleTrunc [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    limitRowFamily (fun i => (Z i).poleTrunc) φ R = limitRowFamily Z φ R :=
  rfl

/-! ## Zero sets of the two radii -/

/-- **`r̃ = 0 ⇒ r̃^tr = 0` at window times.** `rad` is a window radius of the rows `Z` along `φ`;
`rad'` is a radius on every window of the truncated rows along `φ ∘ ψ`. A window sequence of the
subsequence, padded as in `thm1528_radius_agree`, converges within the original window, so its
row radii tend to `rad z = 0`; the truncated radii, capped at `ρ` with
`ρ² = min (-t) (t - a) / 2`, eventually equal the capped row radii, so `rad' z = 0`. -/
theorem thm1528_radius_zero_poleTrunc [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {rad' : R.flow.SpaceTime → ℝ≥0∞}
    (hrad' : Thm1528IsFullRadius (fun i => (Z i).poleTrunc) (φ ∘ ψ) R
      (thm1528SubseqCorrespondence (fun i => (Z i).poleTrunc) φ R C ψ) rad')
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528Radius Z φ R C M a rad)
    (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0) (h0 : rad z = 0) : rad' z = 0 := by
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨M', hNM', hMM'⟩ : ∃ M', N ≤ M' ∧ M ≤ M' := ⟨max N M, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨hlt', hS'⟩ := hN M' hNM'
  have hne' : ∀ k, ((limitRowWindow Z (φ ∘ ψ) R M' a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS'.fullyDefined (some k)
      ⟨⟨((hlt' k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  have hne : ∀ k, ((limitRowWindow Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS.fullyDefined (some k) ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨W', hW', hconv', -⟩ := hS'.converges.exists_pointConvergesWithin_of_full_times
    (hS'.ordConnected none) (fun k => hS'.fullyDefined (some k)) hne' hS'.hConcentrated
    (limitRowWindowPoint Z (φ ∘ ψ) R M' a z.time.2 hsw z.point)
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  let σ : ℕ → ℕ := fun k => ψ (k + M') - M
  have hσM : ∀ k, σ k + M = ψ (k + M') := fun k => by
    have h1 : k + M' ≤ ψ (k + M') := hψ.id_le (k + M')
    change ψ (k + M') - M + M = ψ (k + M')
    omega
  have hσ : StrictMono σ := fun i j hij => by
    have := hψ (show i + M' < j + M' by omega)
    have := hσM i
    have := hσM j
    omega
  let Q : ℕ → Type u := fun m =>
    (((Z (φ m)).slabPair).restrict
      (inter_subset_left : Icc (Z (φ m)).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let ys : ∀ k, (limitRowWindow Z φ R M a (some (σ k))).flow.SpaceTime := fun k =>
    cast (congrArg Q (hσM k).symm) (W' (some k))
  let Yf : ∀ o, (limitRowWindow Z φ R M a (Option.map σ o)).flow.SpaceTime := fun o =>
    match o with
    | none => W none
    | some k => ys k
  have hX : HEq W' Yf := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o with
    | none =>
      change HEq (W' none) (W none)
      rw [hW', hW]
      rfl
    | some k => exact (cast_heq _ _).symm
  have hg : (fun o => Option.map ψ (Option.map (· + M') o)) =
      fun o => Option.map (· + M) (Option.map σ o) := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hσM k).symm
  have hconvY := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map ψ) (Option.map (· + M')) _ hg (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ) hX hconv'
  have hXW : (fun o : Option ℕ => match o with
      | none => W none
      | some n => W (some n)) = W := by
    funext o
    cases o <;> rfl
  have hconvX := (pointConvergesWithin_congr hXW (∅ ∩ Ioo a 0)).mpr hconv
  have hpad := pointConvergesWithin_padSubseq (limitRowWindowCorrespondence Z φ R C M a)
    (W none) (fun n => W (some n)) hσ ys hconvX hconvY
  have h1 := hrad z hsw (fun o => match o with
      | none => W none
      | some n => padSubseq ys (fun n => W (some n)) n) hW hpad
  have h2 := hrad' a M' hlt' hS' z hsw W' hW' hconv'
  have hcast : ∀ (m m' : ℕ) (h : m' = m) (x : Q m'),
      curvatureRadius (Z (φ m)).S (cast (congrArg Q h) x).point.val
          ((Z (φ m)).T + ((cast (congrArg Q h) x).time : ℝ)) =
        curvatureRadius (Z (φ m')).S x.point.val ((Z (φ m')).T + (x.time : ℝ)) := by
    rintro m m' rfl x
    rfl
  -- the row radii along the subsequence tend to `rad z = 0`
  have hf : Tendsto (fun k => curvatureRadius (Z (φ (ψ (k + M')))).S (W' (some k)).point.val
      ((Z (φ (ψ (k + M')))).T + ((W' (some k)).time : ℝ))) atTop (𝓝 (rad z)) := by
    refine (h1.comp hσ.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp_apply, padSubseq_apply hσ]
    exact hcast _ _ (hσM k).symm (W' (some k))
  have hg : Tendsto (fun k => curvatureRadius (Z (φ (ψ (k + M')))).poleTrunc.S
      (W' (some k)).point.val ((Z (φ (ψ (k + M')))).T + ((W' (some k)).time : ℝ))) atTop
      (𝓝 (rad' z)) := h2
  -- the cap `ρ`
  set t0 : ℝ := (z.time : ℝ) with ht0
  set δ : ℝ := min (-t0) (t0 - a) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min (by linarith [hsw.2]) (by linarith [hsw.1]))
  have hδ1 : δ ≤ -t0 / 2 := by
    rw [hδdef]
    linarith [min_le_left (-t0) (t0 - a)]
  have hδ2 : δ ≤ (t0 - a) / 2 := by
    rw [hδdef]
    linarith [min_le_right (-t0) (t0 - a)]
  set ρ : ℝ := Real.sqrt δ with hρdef
  have hρ2 : ρ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hδ
  have htt : Tendsto (fun k => ((W' (some k)).time : ℝ)) atTop (𝓝 t0) := by
    have h : Tendsto (fun k => ((W' (some k)).time : ℝ)) atTop (𝓝 ((W' none).time : ℝ)) :=
      hconv'.1
    have he : (((W' none).time : ℝ)) = t0 := by rw [hW']; rfl
    rwa [he] at h
  have hev : ∀ᶠ k in atTop, t0 - δ < ((W' (some k)).time : ℝ) ∧
      ((W' (some k)).time : ℝ) < t0 + δ :=
    htt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hmin : ∀ᶠ k in atTop,
      min (curvatureRadius (Z (φ (ψ (k + M')))).poleTrunc.S (W' (some k)).point.val
        ((Z (φ (ψ (k + M')))).T + ((W' (some k)).time : ℝ))) (ENNReal.ofReal ρ) ≤
      curvatureRadius (Z (φ (ψ (k + M')))).S (W' (some k)).point.val
        ((Z (φ (ψ (k + M')))).T + ((W' (some k)).time : ℝ)) := by
    filter_upwards [hev] with k hk
    have hs := hlt' k
    have hse := (Z (φ (ψ (k + M')))).shiftStart_eq
    change (Z (φ (ψ (k + M')))).shiftStart < a at hs
    refine (Z (φ (ψ (k + M')))).poleTrunc_min_curvatureRadius_le ?_ ?_
    · rw [hρ2]
      linarith [hk.2]
    · rw [hρ2]
      linarith [hk.1]
  have hlim0 : min (rad' z) (ENNReal.ofReal ρ) ≤ rad z :=
    le_of_tendsto_of_tendsto (hg.min tendsto_const_nhds) hf hmin
  rw [h0] at hlim0
  rcases min_le_iff.mp hlim0 with h | h
  · exact nonpos_iff_eq_zero.mp h
  · exact absurd (ENNReal.ofReal_pos.mpr hρ) (not_lt.mpr h)

/-! ## The child for `Δ > n + 2` -/

variable (E) in
/-- **Child: `𝒮*` is empty for `Δ > n + 2`.** For a window radius `r̃` of a limit-row slab
limit, under `CanonicalSplittingRegularity n Δ` with `Δ > n + 2`, no window point has
`r̃ = 0`. *Why true:* for `Δ ≥ n + 3` both strong-splitting alternatives of Assumption 15.6 are
trivial (`k = n + 3 - Δ ≤ 0`, `isStronglySplit_of_nonpos`), so the assumption gives
`r_Rm ≥ ε r` at every row point with entropy `≥ -Y'` at scale `r`; near a limit point at a
window time the row entropies at a fixed small scale are bounded below (entropy oscillation,
Bamler I), so the row radii stay bounded below and `r̃ > 0`. If the assumption fails for this
`Δ`, the statement is vacuous. The frozen `Thm1528CoverStatement` needs the same content at
`Δ > n + 2`, where the cardinality bound `C r^{Δ-n-2-ε}` tends to `0`. -/
def Thm1528StarEmptyLargeDeltaStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → n + 2 < Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      thm1528Star rad a = ∅

/-! ## Theorem 15.28(a) -/

/-- **Theorem 15.28(a) through the pole-truncated Proposition 15.26.** For `Δ ≤ n + 2`: truncate
the rows at their poles (same limit), select a radius `r̃^tr` of the truncated rows on every
window of a subsequence (`thm1528RadiusSelection`), cover `{r̃^tr ≤ r/3} ⊇ 𝒮*` by the pole
cover (constants before the rows), and recentre at points of `𝒮*` as in
`thm1528Cover_of_children`. For `Δ > n + 2`, `𝒮*` is empty by the child. -/
theorem thm1528Cover_of_pole {n Δ : ℕ}
    (hbig : Thm1528StarEmptyLargeDeltaStatement.{u} E n Δ)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) : Thm1528CoverStatement.{u} E n Δ := by
  intro _ hn hΔ Y A Tm ε hε
  by_cases hΔn : Δ ≤ n + 2
  swap
  · refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intro Z hlim φ R C hZ a M hlt hS rad hrad _ x₀ _ hbase r _
    have hemp := hbig hn hΔ (by omega) Y Z hlim φ R C hZ a M hlt hS rad hrad
    refine ⟨∅, by simp, by simp, ?_⟩
    rintro z ⟨hz, -⟩
    rw [hemp] at hz
    exact hz.elim
  obtain ⟨rb, Cs, hrb, hCs, h⟩ :=
    thm1528FullSublevelCoverPole (E := E) n Δ hn hΔ hΔn Y A Tm ε hε
  refine ⟨3 * rb, Cs / (3 : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε), by positivity,
    div_nonneg hCs (by positivity), ?_⟩
  intro Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
  classical
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hle : ∀ w : R.flow.SpaceTime, (w.time : ℝ) ≤ 0 := fun w =>
    (Set.ext_iff.mp hZ.2.1 _).1 w.time.2
  have hr0 : 0 < (r : ℝ) := hr.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = (r : ℝ) / 3 := ⟨r / 3, by push_cast; ring⟩
  have hs0 : 0 < s := by rw [← NNReal.coe_pos, hs]; positivity
  -- the truncated rows and their selected radius
  have hZt : IsLimitRowSlabLimit (fun i => (Z i).poleTrunc) φ R C := hZ
  obtain ⟨ψ, hψ, rad', hrad'⟩ :=
    thm1528RadiusSelection (E := E) Y (fun i => (Z i).poleTrunc) hlim φ R C hZt
  obtain ⟨c, -, hcard, hcov⟩ := h (fun i => (Z i).poleTrunc)
    (fun i => (Z i).isGreatest_poleTrunc) hlim (φ ∘ ψ) R _
    (isLimitRowSlabLimit_subseq hZt hψ) rad' hrad' x₀ hx₀ hbase s
    ⟨by rw [hs]; positivity, by rw [hs]; linarith [hr.2]⟩
  have hstar := thm1528Star_subset_singularPart htr hlim hZ hlt hS hrad
  let P := R.flow.parabolicNeighborhood x₀ A Tm 0 hbase
  let T : R.flow.SpaceTime → Set R.flow.SpaceTime := fun q =>
    {y | y ∈ thm1528Star rad a ∩ P ∧ ∃ hb : (q.time : ℝ) - (s ^ 2 : ℝ≥0) ∈ R.times,
      y ∈ R.flow.parabolicNeighborhood q s (s ^ 2) (s ^ 2) hb}
  let f : R.flow.SpaceTime → R.flow.SpaceTime := fun q =>
    if hq : (T q).Nonempty then hq.some else q
  have hf : ∀ q, (T q).Nonempty → f q ∈ T q := fun q hq => by
    simp only [f, hq, ↓reduceDIte]
    exact hq.some_mem
  refine ⟨(c.filter fun q => (T q).Nonempty).image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hst, hP⟩, -⟩ := hf q (Finset.mem_filter.mp hq).2
    exact ⟨⟨hstar hst, hst⟩, hP⟩
  · have h1 : (((c.filter fun q => (T q).Nonempty).image f).card : ℝ) ≤ c.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine h1.trans (hcard.trans (le_of_eq ?_))
    rw [hs, Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · intro z hz
    obtain ⟨⟨hzt, hz0⟩, hzP⟩ := hz
    have hz0' : rad' z = 0 :=
      thm1528_radius_zero_poleTrunc hlim hZ hψ hrad' hlt hS hrad z hzt hz0
    have hzs : z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad' z ≤ (s : ℝ≥0∞)} ∩ P :=
      ⟨⟨hzt.2, by rw [hz0']; exact bot_le⟩, hzP⟩
    obtain ⟨q, hqc, hb, hzq⟩ := hcov z hzs
    have hqT : (T q).Nonempty := ⟨z, ⟨⟨hzt, hz0⟩, hzP⟩, hb, hzq⟩
    obtain ⟨-, _hb', hfq⟩ := hf q hqT
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hqc, hqT⟩),
      hmem _ (by linarith [hle (f q), (r ^ 2 : ℝ≥0).coe_nonneg]), ?_⟩
    refine parabolicNeighborhood_subset_of_overlap_of_le R.flow q (f q) s s (s ^ 2) (s ^ 2)
      (s ^ 2) (s ^ 2) r (r ^ 2) (r ^ 2) ?_ ?_ ?_ hb
      (hmem _ (by linarith [hle (f q), (s ^ 2 : ℝ≥0).coe_nonneg])) _
      ⟨f q, hfq, mem_parabolicNeighborhood_self R.flow (f q) s (s ^ 2) (s ^ 2) hs0 _⟩ hzq
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]

/-- The child holds trivially when `Δ ≤ n + 2` (e.g. `Δ = 4`, `n ≥ 2`). -/
theorem thm1528StarEmptyLargeDelta_of_le {n Δ : ℕ} (hΔn : Δ ≤ n + 2) :
    Thm1528StarEmptyLargeDeltaStatement.{u} E n Δ := by
  intro _ _ _ hlt
  omega

/-- **Theorem 15.28(a) for `Δ ≤ n + 2`** over the radius transfer alone. -/
theorem thm1528Cover_of_pole_le {n Δ : ℕ} (hΔn : Δ ≤ n + 2)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) : Thm1528CoverStatement.{u} E n Δ :=
  thm1528Cover_of_pole (thm1528StarEmptyLargeDelta_of_le hΔn) htr

end RicciFlow.Bamler.Structure
