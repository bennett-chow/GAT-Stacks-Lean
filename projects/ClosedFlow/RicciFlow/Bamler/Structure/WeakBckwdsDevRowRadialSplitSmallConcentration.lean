/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialSplitSmallSplit
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreProof

/-! # The concentration child (Sp-K′) over a curvature-radius floor along converging families

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31(c) (direction "only if") and
Lemma 9.19(a);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(l.5826–5829).

`weakBckwdsDevRowRadialKernelConcentration'_of_floor` proves
`WeakBckwdsDevRowRadialKernelConcentrationStatement'` (`WeakBckwdsDevRowRadialSplitSmallSplit.lean`)
over one generic child, `LimitRowConvergentRadiusFloorAlongStatement`: row points converging
within `C`, at varying relative times, to a regular point at a negative time have a positive
curvature-radius floor at their own times, eventually. This is the varying-time form of the
proved `limitRowConvergentPointFloor` (constant times).

*Route* (the pattern of `codimTwoTdrrmRatioCentreProximity` and
`codimTwoTdrrmRatioKernelConcentration_of_centre`). With the floor `r₀`, for
`u ∈ [t₁ - 2τ, t₁ - τ]` and `τ ≤ τ₁(r₀, ρ, η)`: an `H_n`-centre `w` of `ν_{p m, t₁; u}` exists,
`d_u(p m, w) ≤ (C + √H_n) √(t₁ - u) < ρ/2` (`LimitRow.exists_edist_center_le`), and
`ν_u(B_u(w, ρ/2)) ≥ 1 - H_n (t₁ - u) / (ρ/2)² ≥ 1 - η`
(`IsHnCenter.one_sub_variance_div_le_ball_mass`); the ball `B_u(w, ρ/2)` lies in `B_u(p m, ρ)`.

With it, (Sp′) rests on the two open children `LimitRowConvergentRadiusFloorAlongStatement` and
`WeakBckwdsDevRowRadialLocalLowerStatement'` (`weakBckwdsDevRowRadialSplitSmall'_of_floor_lower`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable (E) in
/-- **Child (Sp-F): a curvature-radius floor along row points converging to a regular point**
(Bamler II Theorem 9.31(c), "only if", at varying times; Bamler III `Cl_rrm_RRstar_conv` (a),
l.4764). Along an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to `0`, row
points `x k` of `Z (φ (κ k))` converging within `C`, along relative times `s k`, to a regular
point `p` with `t(p) < 0` have `r_Rm(x k, T + s k) ≥ ρ` for some `ρ > 0`, eventually.

*Why true.* `ℛ ⊆ ℛ*` (`limitRowRegularStar`). Near `p ∈ ℛ*` the convergence is smooth in
space-time (Theorem 9.31): for a compact space-time neighbourhood `Q ⊆ ℛ*` of `p` the rows have
`r_Rm ≥ r(Q) > 0` on the images of `Q` (`radius_lower`), and `(x k, s k)` lies in these images
eventually (Theorem 9.31(c), since `s k → t(p)`). The constant-time case `s k = -a` is the
proved `limitRowConvergentPointFloor`; the varying-time case adds the time direction of the
neighbourhood `Q` (the varying capture `limitRowSpacetimeMapsSliceCaptureVarying` and
`limitRowFloorPointsCloseVarying`).

*Refute verdict.* Survives. Static flat rows: `r_Rm = ∞`. A shrinking curvature bubble at
`x k` would make `p` singular. `t(p) < 0` keeps the times inside the row slabs. -/
def LimitRowConvergentRadiusFloorAlongStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ k, (Z (φ (κ k))).M)
        (p : R.flow.SpaceTime), p ∈ R.flow.regularPart → (p.time : ℝ) < 0 →
        LimitRowPointsConvergeWithin C κ s x p →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
          ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + s k)

/-- **Child (Sp-K′) over the curvature-radius floor along converging families.** -/
theorem weakBckwdsDevRowRadialKernelConcentration'_of_floor
    (hF : LimitRowConvergentRadiusFloorAlongStatement.{u} E) :
    WeakBckwdsDevRowRadialKernelConcentrationStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂
    z hz hzt κ s p hκ hconv _ ρ hρ η hη
  obtain ⟨r₀, hr₀, hev⟩ := hF Y (weakBckwdsDevSlabRows h L hξ hD)
    ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD) φ R C hlim
    κ hκ s p z hz (by linarith [hzt.2]) hconv
  obtain ⟨Cc, hCc, hcen⟩ := LimitRow.exists_edist_center_le.{u} (E := E)
  have hH := Hn_pos (Module.finrank ℝ E)
  set H := Hn (Module.finrank ℝ E) with hHdef
  set a := Cc + Real.sqrt H with ha
  have hapos : 0 < a := by positivity
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  refine ⟨min (min ((r₀ / 2) ^ 2 / 2) ((ρ / 2) ^ 2 / (8 * a ^ 2))) (η * (ρ / 2) ^ 2 / (2 * H)),
    lt_min (lt_min (by positivity) (by positivity)) (by positivity), fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτr : τ ≤ (r₀ / 2) ^ 2 / 2 := hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτρ : τ ≤ (ρ / 2) ^ 2 / (8 * a ^ 2) :=
    hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτη : τ ≤ η * (ρ / 2) ^ 2 / (2 * H) := hτ.2.trans (min_le_right _ _)
  filter_upwards [hev, eventually_weakBckwdsDev_window_along h L hξ hD hlim ht₂ hzt hκ hconv
    (τ + 1)] with m hrm hwm u hu
  obtain ⟨hs, hwin⟩ := hwm
  set Z := weakBckwdsDevSlabRows h L hξ hD (φ (κ m)) with hZdef
  set Xj := X (L.subsequence (ξ (φ (κ m)))) with hXj
  have hks := h.kernel_start (L.subsequence (ξ (φ (κ m))))
  have hstart : splittingStart Z.T Z.tolerance 1 = Xj.kernelStart := by
    change splittingStart Xj.time (Xj.time - Xj.kernelStart)⁻¹ 1 = Xj.kernelStart
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    ring
  have hZT : Z.T = Xj.time := rfl
  have h1 : splittingStart Z.T Z.tolerance 1 < u := by
    rw [hstart]
    linarith [hu.1]
  have h2 : u ≤ Z.T + s m := by rw [hZT]; linarith [hu.2]
  have h3 : Z.T + s m < Z.T := by linarith [hs.2]
  have hgap2 : Z.T + s m - u ≤ 2 * τ := by rw [hZT]; linarith [hu.1]
  have hgap : Z.T + s m - u ≤ (r₀ / 2) ^ 2 := by linarith
  have hrad : ENNReal.ofReal (r₀ / 2) < curvatureRadius Z.S (p m) (Z.T + s m) :=
    ((ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)).trans_le hrm
  obtain ⟨w, hw⟩ := Z.exists_isHnCenter_of_start_lt (p m) h1 h2 h3.le
  have hd := hcen Z (p m) (half_pos hr₀) h1 h2 h3 hgap hrad w hw
  -- the centre is within `ρ / 2` of `p m`
  have hsq : Real.sqrt (Z.T + s m - u) ≤ ρ / 2 / (2 * a) := by
    have h4 : Z.T + s m - u ≤ (ρ / 2 / (2 * a)) ^ 2 := by
      have e : (ρ / 2 / (2 * a)) ^ 2 = (ρ / 2) ^ 2 / (8 * a ^ 2) * 2 := by
        field_simp
        ring
      rw [e]
      linarith
    calc Real.sqrt (Z.T + s m - u) ≤ Real.sqrt ((ρ / 2 / (2 * a)) ^ 2) := Real.sqrt_le_sqrt h4
      _ = ρ / 2 / (2 * a) := Real.sqrt_sq (by positivity)
  have hsplit : Real.sqrt (H * (Z.T + s m - u)) = Real.sqrt H * Real.sqrt (Z.T + s m - u) :=
    Real.sqrt_mul hH.le _
  have hlin : Cc * Real.sqrt (Z.T + s m - u) + Real.sqrt (H * (Z.T + s m - u)) =
      a * Real.sqrt (Z.T + s m - u) := by
    rw [hsplit, ha]
    ring
  have hmul : a * Real.sqrt (Z.T + s m - u) ≤ a * (ρ / 2 / (2 * a)) :=
    mul_le_mul_of_nonneg_left hsq hapos.le
  have e2 : a * (ρ / 2 / (2 * a)) = ρ / 4 := by
    field_simp
    ring
  have hdw : riemannianEDistOf (Z.S.base.metric u) (p m) w < ENNReal.ofReal (ρ / 2) := by
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ2).2 ?_)
    rw [hlin]
    linarith
  -- the mass of the ball about the centre
  have hm := hw.one_sub_variance_div_le_ball_mass Z.heatKernel h1.le h3.le hρ2
  have hsub : riemannianBallOf (Z.S.base.metric u) w (ρ / 2) ⊆
      riemannianBallOf (Z.S.base.metric u) (p m) ρ := by
    intro v hv
    change riemannianEDistOf (Z.S.base.metric u) w v < ENNReal.ofReal (ρ / 2) at hv
    change riemannianEDistOf (Z.S.base.metric u) (p m) v < ENNReal.ofReal ρ
    calc riemannianEDistOf (Z.S.base.metric u) (p m) v
        ≤ riemannianEDistOf (Z.S.base.metric u) (p m) w +
            riemannianEDistOf (Z.S.base.metric u) w v :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := ENNReal.add_lt_add hdw hv
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add hρ2.le hρ2.le, add_halves]
  have hP := Z.heatKernel.isProbabilityMeasure_conjugate h1.le h2 h3.le (p m)
  have hmono := measureReal_mono (μ := conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + s m)
    (p m) u) hsub (measure_ne_top _ _)
  have htail : H * (Z.T + s m - u) / (ρ / 2) ^ 2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : H * (2 * τ) ≤ η * (ρ / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hτη
      linarith
    have h6 : H * (Z.T + s m - u) ≤ H * (2 * τ) := mul_le_mul_of_nonneg_left hgap2 hH.le
    linarith
  have hfin : 1 - η ≤ (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + s m) (p m) u).real
      (riemannianBallOf (Z.S.base.metric u) (p m) ρ) := by
    linarith
  exact hfin

/-- **Child (Sp′) over the two open children**: the curvature-radius floor along converging
families (`LimitRowConvergentRadiusFloorAlongStatement`) and the local lower bound of the
almost radial potential (`WeakBckwdsDevRowRadialLocalLowerStatement'`). -/
theorem weakBckwdsDevRowRadialSplitSmall'_of_floor_lower
    (hF : LimitRowConvergentRadiusFloorAlongStatement.{u} E)
    (hC : WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E) :
    WeakBckwdsDevRowRadialSplitSmallStatement'.{u} E :=
  weakBckwdsDevRowRadialSplitSmall'_of_children
    (weakBckwdsDevRowRadialKernelConcentration'_of_floor hF) hC

end RicciFlow.Bamler.Structure
