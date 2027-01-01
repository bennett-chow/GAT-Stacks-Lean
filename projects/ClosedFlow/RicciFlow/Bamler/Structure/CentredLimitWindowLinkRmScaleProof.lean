/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkTimeLipschitzProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial

/-! # (κ1b-1a), proved: a curvature-radius scale along the window link

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
`radius_lower`, (b) and (c)). The child (κ1b-1a) `CentredLimitWindowLinkRmScaleStatement`
(`CentredLimitWindowLinkTimeLipschitzProof.lean`).

Let the link chart `c'` carry `b` over `[-5/8, -1/2]` (`c'(b, -5/8) = x`,
`c'(b, -1/2) = c(q', -1/2)`); as in (κ1a) the whole of `[-5/8, -1/2]` is interior to the chart
times. With glued maps `D` of Theorem 9.31 on the window `(-13/8, 0)` (as in
`limitRowWorldlineForwardTransport`) put `Pₖ = D.map k (c'(b, -1/2))`.

* **Floor at `Pₖ`.** `limitRowImageWorldlineFloor_of_static` (over `limitRowGlueRadiusFloorClosed`)
  gives `ρ > 0` with `r_Rm(Pₖ, Tₖ + s) ≥ ρ` for `s ∈ [-5/8, -1/2]`, for the rows restricted to
  their slab; the slab contains the cylinders of radius `≤ 1/2` at these times, so the same
  radius is admissible for the unrestricted rows.
* **Closeness.** At `-5/8`, `xₙ` is close to `D.map (c'(b, -5/8))` (`limitRowConvergeImageClose`,
  from the reach), which is close to `Pₙ` (`limitRowImageWorldlineStatic`); the forward static
  distortion along `Pₙ` (`staticDistortionFwd_of_curvatureRadius_floor`) keeps `d(Pₙ, xₙ)` small
  at every `Tₙ + s`, `s ∈ [-5/8, -1/2]`.
* **Transfer.** The curvature radius is `1`-Lipschitz in space
  (`curvatureRadius_le_add_riemannianEDistOf`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem wrs_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- A radius below the curvature radius of a time restriction is a curvature radius of the
unrestricted flow, once its time window lies in the restricted carrier. -/
private theorem wrs_radius_of_restrict {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] {D D' : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (x : N) {t r : ℝ} (hr : 0 < r)
    (hsub : Icc (t - r ^ 2) (t + r ^ 2) ⊆ D'.carrier)
    (hlt : ENNReal.ofReal r < curvatureRadius (S.timeRestrict D') x t) :
    ENNReal.ofReal r ≤ curvatureRadius S x t := by
  have h := isCurvatureRadius_of_lt (S.timeRestrict D') hr hlt
  refine IsParabolicBoundRadius.le_radius ⟨hr, fun s _ hst y hy => h.2 s ?_ hst y hy⟩
  rw [abs_le] at hst
  exact hsub ⟨by linarith [hst.1], by linarith [hst.2]⟩

/-- The spatial `1`-Lipschitz bound in the form used: `ρ ≤ r_Rm(P)` and `d(P, x) < ρ/2` give
`ρ/2 ≤ r_Rm(x)`. -/
private theorem wrs_half_le {a b d : ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ) (ha : ENNReal.ofReal ρ ≤ a)
    (hab : a ≤ b + d) (hd : d < ENNReal.ofReal (ρ / 2)) : ENNReal.ofReal (ρ / 2) ≤ b := by
  by_contra hb
  rw [not_le] at hb
  have h := ENNReal.add_lt_add hb hd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
  exact absurd (ha.trans hab) (not_le.2 h)

/-- **Child (κ1b-1a), proved.** -/
theorem centredLimitWindowLinkRmScale : CentredLimitWindowLinkRmScaleStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI'
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hRt : R.times ∈ 𝓝 t := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [ht.2])
    have hot : t ∈ c'.openTimes := by
      rcases eq_or_lt_of_le ht.1 with e1 | e1
      · exact e1 ▸ ho58
      rcases eq_or_lt_of_le ht.2 with e2 | e2
      · exact e2 ▸ ho12
      exact ⟨hIcc ht, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Icc_mem_nhds e1 e2) hIcc)⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-13/8, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-5 / 8 - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-5 / 8 - 1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.limitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-5 / 8 - 1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun n => Lc.chart (σ n) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = D.map k (c'(b, -1/2))`
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.limitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b
    (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hstar
  set ρ₁ : ℝ := min ρ (1 / 2) / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁ρ : ρ₁ < ρ := by
    have := min_le_left ρ (1 / 2)
    linarith
  have hρ₁4 : ρ₁ ≤ 1 / 4 := by
    have := min_le_right ρ (1 / 2)
    linarith
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ₁ / 2 with hε
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num)
    hint' hstar (e₀ / 2) (half_pos he₀0)
  refine ⟨ε, by positivity, ?_⟩
  have hσt := hσ.tendsto_atTop
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hfl,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0)] with n hnN hnfl hnst hnx s hs
  set Xr := (h.limitRow Y hent) (φ (σ n)) with hXr
  have hXa : Xr.shiftStart < -5 / 8 - 1 := by
    have hh := hlt (σ n - N)
    rwa [Nat.sub_add_cancel hnN] at hh
  set P := Dg.map (σ n) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ n) x with hxn
  -- closeness at `-5/8`
  have hc58 := hnst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
      (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hnx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + s`
  obtain ⟨hslab, hregs⟩ := wrs_slab Xr (t := s) (t' := -5 / 8) (by linarith) (by linarith [hs.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + s),
      ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hnfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2, hs.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + s - (Xr.T + -5 / 8) = s + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (s + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (Xr.T + s - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρ
    (by linarith [hs.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (s + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + s)) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- the floor at `P` for the unrestricted row, then at `xn`
  have hcyl : Icc (Xr.T + s - ρ₁ ^ 2) (Xr.T + s + ρ₁ ^ 2) ⊆ Xr.D.carrier := by
    have hq2 : ρ₁ ^ 2 ≤ 1 / 16 := by nlinarith
    refine (Icc_subset_Icc ?_ ?_).trans (wrs_slab Xr (t := -1 / 4) (t' := -5 / 8 - 1) hXa
      (by norm_num)).1
    · linarith [hs.1]
    · linarith [hs.2]
  have hPfl : ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ n))).data.S P (Xr.T + s) :=
    wrs_radius_of_restrict (X (φ (σ n))).data.S P hρ₁0 hcyl
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 hρ₁ρ).trans_le (hnfl s hs))
  exact wrs_half_le hρ₁0 hPfl (curvatureRadius_le_add_riemannianEDistOf _ P xn _) hdist

/-- **(κ1b-1) over child (b) alone**: (a) is `centredLimitWindowLinkRmScale`, (c) is
`caloricLaplacianInteriorBoundScale`. -/
theorem centredLimitWindowLinkTimeLipschitz_of_coordSup
    (hB : CentredLimitWindowLinkCoordSupStatement.{u} E) :
    CentredLimitWindowLinkTimeLipschitzStatement.{u} E :=
  centredLimitWindowLinkTimeLipschitz_of_scaleSup centredLimitWindowLinkRmScale hB

end RicciFlow.Bamler.Structure
