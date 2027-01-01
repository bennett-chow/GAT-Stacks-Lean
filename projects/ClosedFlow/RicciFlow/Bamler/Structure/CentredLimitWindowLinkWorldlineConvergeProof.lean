/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCylinderSubconvergeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRmScaleProof

/-! # Link-worldline convergence below the top of the link

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 (a)–(c)).
Child (κ1b-2-i-b-1-1) `CentredLimitWindowLinkWorldlineConvergeStatement`
(`CentredLimitWindowLinkCylinderSubconvergeChildren.lean`).

**The frozen child allows the limit time `s∞ = -1/2`.** Its binders give
`uIcc (-5/8) (-1/2) ⊆ c'.times`, but not that `-1/2` is a relatively open chart time, so the
target `c'(b, -1/2)` need not be a regular point (`RegularChart.isRegularPoint` needs
`c'.times ∈ 𝓝[I] t`), and no producer of convergence within `C` (`point_tendsto`, Theorem
9.31(c)) applies there. The parent only uses limit times `s∞ ≤ -1/2 - ε`. This file proves the
statement with the extra binder `s∞ < -1/2` (`CentredLimitWindowLinkWorldlineConvergeStatement'`)
and recloses the parent `CentredLimitWindowLinkCylinderSubconvergeStatement` over it and the
cylinder capture child.

*Proof.* Put `t = (s∞ - 1/2)/2`; `[-5/8, t]` is interior to the chart times (`-5/8` is open since
`c'(b, -5/8) = x` is regular). With glued maps `D` on `(-13/8, 0)`, `P = ψ_k c'(b, t)` carries a
curvature floor `ρ` on `[-5/8, t]` (`limitRowImageWorldlineFloor_of_static`). At `-5/8`, the row
point `xₙ` and `Q = ψ_k c'(b, s∞)` are both close to `P` (reach and `limitRowImageWorldlineStatic`
at the anchors `t` and `s∞`); forward static distortion along `P` keeps both close to `P` at
`T + sₖ`. The points `(Q, sₖ)` converge within `C` to `c'(b, s∞)` by `point_tendsto` (with the
times extended from the subsequence to the whole sequence), and `xₙ` is a small same-time
perturbation (`PointConvergesWithin.of_tendsto_edist`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **Link-worldline convergence below the top of the link.** As
`CentredLimitWindowLinkWorldlineConvergeStatement`, with the limit time `s∞ < -1/2`. -/
def CentredLimitWindowLinkWorldlineConvergeStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = 4)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)))
      (κ₁ : ℕ → ℕ), StrictMono κ₁ →
    ∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      CentredLimitPointsConverge C κ₁ (fun _ => -5 / 8) (fun n => Lc.chart (κ₁ n) x)
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
      uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) =
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) →
    ∀ ν : ℕ → ℕ, StrictMono ν → ∀ sq : ℕ → ℝ, (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) →
    ∀ (sinf : ℝ) (hs : sinf ∈ c'.times), sinf < -1 / 2 → Tendsto sq atTop (𝓝 sinf) →
      CentredLimitPointsConverge C (κ₁ ∘ ν) sq (fun k => Lc.chart (κ₁ (ν k)) x)
        (c'.toSpaceTime (b, ⟨sinf, hs⟩))

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem wlc_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- Every limit row starts at or below `-1`. -/
private theorem wlc_shiftStart_le {Y : ℝ} (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem wlc_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  have hm : Z.shiftMetric (τ : ℝ) = Z.S.base.metric (Z.T + (τ : ℝ)) := by
    change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + (τ : ℝ) / 1)) = _
    rw [div_one]
    exact SmoothRiemannianMetric.ext_inner fun x v w => by
      rw [scaleMetric_inner, one_mul]
  rw [← hm]
  rfl

/-- **Forward closeness from `-5/8` along a floor.** For `ρ, ε > 0` there is `e₀ > 0` such that,
along a static point `P` with `r_Rm(P) ≥ ρ` on `[T - 5/8, T + s]`, `s ∈ [-5/8, -1/2]`, every
`y` with `d_{T-5/8}(P, y) < e₀` has `d_{T+s}(P, y) < ε`. -/
private theorem wlc_fwd {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ {Y : ℝ} (Xr : LimitRow.{u} E Y) (s : ℝ), Xr.shiftStart < -5 / 8 →
      s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) → ∀ P y : Xr.M,
      (∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + s), ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s') →
      riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y < ENNReal.ofReal e₀ →
      riemannianEDistOf (Xr.S.base.metric (Xr.T + s)) P y < ENNReal.ofReal ε := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨min R₀ (ε / Lf), lt_min hR₀0 (by positivity), ?_⟩
  intro Y Xr s hX hs P y hfl hPy
  obtain ⟨hslab, hregs⟩ := wlc_slab Xr (t := s) (t' := -5 / 8) hX (by linarith [hs.2])
  have hba : Xr.T + s - (Xr.T + -5 / 8) = s + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (s + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (Xr.T + s - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPy.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρ
    (by linarith [hs.1]) hslab hregs P y hfl hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (s + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  refine hd.trans_lt ?_
  calc ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) *
        riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P y
      < ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top (hPy.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hLf0.le]
        congr 1
        field_simp

/-- Two `ε/2` bounds give an `ε` bound. -/
private theorem wlc_add_half {a b : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (ha : a < ENNReal.ofReal (ε / 2))
    (hb : b < ENNReal.ofReal (ε / 2)) : a + b < ENNReal.ofReal ε := by
  calc a + b < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add ha hb
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Times on a subsequence `σ` extended to all indices: the time of the last subsequence index
not beyond `k`. -/
private theorem wlc_extend {σ : ℕ → ℕ} (hσ : StrictMono σ) {sq : ℕ → ℝ} {sinf : ℝ}
    (hsq : Tendsto sq atTop (𝓝 sinf)) :
    ∃ g : ℕ → ℝ, (∀ n, g (σ n) = sq n) ∧ Tendsto g atTop (𝓝 sinf) ∧
      ∀ k, ∃ n, g k = sq n := by
  refine ⟨fun k => sq (Nat.findGreatest (fun m => σ m ≤ k) k), fun n => ?_, ?_,
    fun k => ⟨_, rfl⟩⟩
  · change sq (Nat.findGreatest (fun m => σ m ≤ σ n) (σ n)) = sq n
    congr 1
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hσ.id_le n, fun _ => le_rfl, fun j hj _ hjle => ?_⟩
    exact absurd hjle (not_le.2 (hσ hj))
  · refine hsq.comp (tendsto_atTop.2 fun m => eventually_atTop.2 ⟨σ m, fun k hk => ?_⟩)
    exact Nat.le_findGreatest ((hσ.id_le m).trans hk) hk

/-- **Link-worldline convergence below the top of the link, proved.** -/
theorem centredLimitWindowLinkWorldlineConverge' :
    CentredLimitWindowLinkWorldlineConvergeStatement'.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim c₀ q₀ hc₀d hc₀t Lc κ₁ hκ₁ x hreach
    c' b h₂ hsub hb ν hν sq hsq sinf hs hslt hsl
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  have hinf58 : -5 / 8 ≤ sinf := ge_of_tendsto' hsl fun k => (hsq k).1
  set t : ℝ := (sinf + -1 / 2) / 2 with htdef
  have hst : sinf < t := by linarith
  have ht2 : t < -1 / 2 := by linarith
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hsub
  have ht : t ∈ c'.times := hIcc ⟨by linarith, ht2.le⟩
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (hb ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hint' : Icc (-5 / 8 : ℝ) t ⊆ interior c'.times := by
    intro s hsI
    rcases eq_or_lt_of_le hsI.1 with e1 | e1
    · subst e1
      have hRt : R.times ∈ 𝓝 (-5 / 8 : ℝ) := by
        rw [hR]
        exact Iic_mem_nhds (by norm_num)
      have hh := ho58.2
      rw [nhdsWithin_eq_nhds.2 hRt] at hh
      exact mem_interior_iff_mem_nhds.2 hh
    · exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
        (Ioo_mem_nhds e1 (show s < -1 / 2 by linarith [hsI.2]))
        fun r hr => hIcc ⟨hr.1.le, hr.2.le⟩)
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
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) t →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.limitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-5 / 8 - 1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hint'' : Icc (-5 / 8 : ℝ) sinf ⊆ interior c'.times :=
    (Icc_subset_Icc le_rfl hst.le).trans hint'
  have hstar' : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) sinf →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.limitRow Y hent) φ R C N (-5 / 8 - 1) hI hIn hcompat :=
    fun s hs hsI => hstar s hs ⟨hsI.1, hsI.2.trans hst.le⟩
  -- the reach along `σ = κ₁ ∘ ν`
  set σ : ℕ → ℕ := κ₁ ∘ ν with hσdef
  have hσ : StrictMono σ := hκ₁.comp hν
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun n => Lc.chart (σ n) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [hb]
    exact hreach.comp hν
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by linarith⟩) hσ hconv
  -- the floor along `P = ψ_k c'(b, t)`
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.limitRow Y hent) htol φ R C hlim (-5 / 8 - 1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b t (-5 / 8) ht h₂ (by linarith) hint' hstar
  -- closeness of `Q = ψ_k c'(b, s∞)` and of `xₙ` to `P` at `T + sₖ`
  have hclose : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      riemannianEDistOf ((h.limitRow Y hent (φ (σ n))).S.base.metric
        ((h.limitRow Y hent (φ (σ n))).T + sq n))
        (Dg.map (σ n) (c'.toSpaceTime (b, ⟨sinf, hs⟩))) (Lc.chart (σ n) x) <
        ENNReal.ofReal r := by
    intro r hr
    obtain ⟨e₀, he₀, hfwd⟩ := wlc_fwd (E := E) hρ (half_pos hr)
    have hst1 := limitRowImageWorldlineStatic (E := E) Y (h.limitRow Y hent) htol φ R C hlim
      (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b t (-5 / 8)
      ht h₂ (by linarith) hint' hstar (e₀ / 4) (by positivity)
    have hst2 := limitRowImageWorldlineStatic (E := E) Y (h.limitRow Y hent) htol φ R C hlim
      (-5 / 8 - 1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b sinf (-5 / 8)
      hs h₂ hinf58 hint'' hstar' (e₀ / 4) (by positivity)
    have hσt := hσ.tendsto_atTop
    filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hfl,
      hσt.eventually hst1, hσt.eventually hst2, h1 (e₀ / 4) (by positivity),
      hsl.eventually (gt_mem_nhds hst)] with n hnN hnfl hn1 hn2 hnx hnt
    set Xr := (h.limitRow Y hent) (φ (σ n)) with hXr
    have hXa : Xr.shiftStart < -5 / 8 := by
      have hh := hlt (σ n - N)
      rw [Nat.sub_add_cancel hnN] at hh
      linarith
    set P := Dg.map (σ n) (c'.toSpaceTime (b, ⟨t, ht⟩)) with hP
    set M₀ := Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) with hM₀
    set Q := Dg.map (σ n) (c'.toSpaceTime (b, ⟨sinf, hs⟩)) with hQ
    set g₀ := Xr.S.base.metric (Xr.T + -5 / 8) with hg₀
    have hPM : riemannianEDistOf g₀ P M₀ < ENNReal.ofReal (e₀ / 4) := by
      rw [riemannianEDistOf_comm]
      exact hn1 (-5 / 8) h₂ ⟨le_rfl, by linarith⟩
    have hMQ : riemannianEDistOf g₀ M₀ Q < ENNReal.ofReal (e₀ / 4) :=
      hn2 (-5 / 8) h₂ ⟨le_rfl, hinf58⟩
    have hMx : riemannianEDistOf g₀ M₀ (Lc.chart (σ n) x) < ENNReal.ofReal (e₀ / 4) := hnx
    have hhalf : e₀ / 4 = e₀ / 2 / 2 := by ring
    have hPQ : riemannianEDistOf g₀ P Q < ENNReal.ofReal e₀ :=
      (riemannianEDistOf_triangle _ _ _ _).trans_lt
        ((wlc_add_half (half_pos he₀) (hhalf ▸ hPM) (hhalf ▸ hMQ)).trans
          ((ENNReal.ofReal_lt_ofReal_iff he₀).2 (half_lt_self he₀)))
    have hPx : riemannianEDistOf g₀ P (Lc.chart (σ n) x) < ENNReal.ofReal e₀ :=
      (riemannianEDistOf_triangle _ _ _ _).trans_lt
        ((wlc_add_half (half_pos he₀) (hhalf ▸ hPM) (hhalf ▸ hMx)).trans
          ((ENNReal.ofReal_lt_ofReal_iff he₀).2 (half_lt_self he₀)))
    have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + sq n),
        ENNReal.ofReal ρ ≤ curvatureRadius Xr.S P s' := by
      intro s' hs'
      have hh := hnfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
    have hQ' := hfwd Xr (sq n) hXa (hsq n) P Q hfl' hPQ
    have hx' := hfwd Xr (sq n) hXa (hsq n) P (Lc.chart (σ n) x) hfl' hPx
    rw [riemannianEDistOf_comm] at hQ'
    exact (riemannianEDistOf_triangle _ _ _ _).trans_lt (wlc_add_half hr hQ' hx')
  -- the images `(Q, sₖ)` converge within `C` (times extended to the whole sequence)
  obtain ⟨g, hgσ, hgt, hgv⟩ := wlc_extend hσ hsl
  have hgmem : ∀ k, g k ∈ Ico ((h.limitRow Y hent) (φ k)).shiftStart 0 := fun k => by
    obtain ⟨n, hn⟩ := hgv k
    rw [hn]
    exact ⟨(wlc_shiftStart_le _).trans (by linarith [(hsq n).1]), by linarith [(hsq n).2]⟩
  obtain ⟨ys, hys, hc⟩ := (Dg.point_tendsto (c'.toSpaceTime (b, ⟨sinf, hs⟩))
    (hstar sinf hs ⟨hinf58, hst.le⟩) g hgt hgmem).comp' hσ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => by
    rw [(hys n).1]
    change g (σ n) < 0
    rw [hgσ n]
    linarith [(hsq n).2]
  let xs : ∀ n, ((h.limitRow Y hent) (φ (σ n))).slabPair.flow.SpaceTime :=
    fun n => ((h.limitRow Y hent) (φ (σ n))).slabPointAt (ys n).time (hyneg n)
      (Lc.chart (σ n) x)
  unfold CentredLimitPointsConverge
  refine ⟨xs, fun n => ⟨(hys n).1.trans (hgσ n), rfl⟩, ?_⟩
  let Xo : ∀ o : Option ℕ, (limitRowFamily (h.limitRow Y hent) φ R (o.map σ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map σ))
      (c'.toSpaceTime (b, ⟨sinf, hs⟩)) ys
  let yo : ∀ o : Option ℕ,
      (limitRowFamily (h.limitRow Y hent) φ R (o.map σ)).flow.Slice (Xo o).time := fun o =>
    match o with
    | none => (c'.toSpaceTime (b, ⟨sinf, hs⟩)).point
    | some n => (xs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (Xo (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [hclose ε.toReal (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := wlc_slab_edist_eq ((h.limitRow Y hent) (φ (σ n))) (ys n).time (sq n)
      ((hys n).1.trans (hgσ n)) (ys n).point (xs n).point
    rw [(hys n).2] at he
    exact ((edist_comm _ _).trans he).trans_le (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have hfin := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xo o).time, yo o⟩ :
      (limitRowFamily (h.limitRow Y hent) φ R (o.map σ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map σ))
        (c'.toSpaceTime (b, ⟨sinf, hs⟩)) xs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 hfin

/-- **(κ1b-2-i-b-1) over the cylinder capture alone.** The proof of
`centredLimitWindowLinkCylinderSubconverge_of_children`, with link-worldline convergence from
`centredLimitWindowLinkWorldlineConverge'` (the limit time is `≤ -1/2 - ε < -1/2`). -/
theorem centredLimitWindowLinkCylinderSubconverge_of_capture
    (h2 : CentredLimitWindowCylinderCaptureStatement.{u} E) :
    CentredLimitWindowLinkCylinderSubconvergeStatement.{u} E := by
  intro _ _hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _hflat κ hκ c₀ q₀ _hq₀ hc₀d
    hc₀t _hp κ' hκ' c _q hq _yinf _hcd _hci _hcq _hsm _hid _hy0 _hconv _hcpt _hext Lc hreach ψ hψ
    _yS _hcoord _hgram _hhess _Φ _hΦ _hΦ0 _hadd _hvec x q' hlink ε hε _hε8 r hr0 hr1 hrev μ hμ
    sq s'q wq hsq hs'q hwq
  obtain ⟨c', b, _h₁, h₂, hsub, -, hb⟩ := hlink
  obtain ⟨sinf, hsinf, ν, hν, hlimν⟩ := isCompact_Icc.tendsto_subseq hsq
  have hsc : sinf ∈ c'.times :=
    hsub (Icc_subset_uIcc ⟨hsinf.1, by linarith [hsinf.2]⟩)
  have hlt : sinf < -1 / 2 := by linarith [hsinf.2]
  have hreg : c'.toSpaceTime (b, ⟨sinf, hsc⟩) ∈ R.flow.regularPart := by
    rcases eq_or_lt_of_le hsinf.1 with h58 | h58
    · subst h58
      exact (show c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) ∈ R.flow.regularPart by
        rw [hb]
        exact ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
    · exact ⟨c', mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds h58 hlt)
        fun t ht => hsub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))), ⟨(b, ⟨sinf, hsc⟩), rfl⟩⟩
  have hsq' : ∀ k, (sq ∘ ν) k ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := fun k =>
    ⟨(hsq (ν k)).1, show sq (ν k) ≤ -1 / 2 by linarith [(hsq (ν k)).2]⟩
  have hc1 := centredLimitWindowLinkWorldlineConverge' hdim A X e y w T₀ L z p B δ D h Y hent φ
    R C hlim c₀ q₀ hc₀d hc₀t Lc (κ ∘ κ') (hκ.comp hκ') x (hreach x) c' b h₂ hsub hb
    (ψ ∘ μ ∘ ν) (hψ.comp (hμ.comp hν)) (sq ∘ ν) hsq' sinf hsc hlt hlimν
  have hfloor : ∀ᶠ k in atTop, ENNReal.ofReal r ≤
      curvatureRadius (X (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).data.S
        (Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x)
        ((h.limitRow Y hent (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).T + (sq ∘ ν) k) :=
    ((hμ.comp hν).tendsto_atTop.eventually hrev).mono fun k hk => hk _ (hsq (ν k))
  obtain ⟨μ'', hμ'', xinf, hxreg, hxc⟩ := h2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    ((κ ∘ κ') ∘ (ψ ∘ μ ∘ ν)) ((hκ.comp hκ').comp (hψ.comp (hμ.comp hν)))
    (fun k => Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x) (sq ∘ ν)
    (c'.toSpaceTime (b, ⟨sinf, hsc⟩)) hreg hsq' hc1 r hr0 hr1
    hfloor (s'q ∘ ν) (fun k => wq (ν k)) (fun k => hs'q (ν k)) (fun k => hwq (ν k))
  refine ⟨ν ∘ μ'', hν.comp hμ'', xinf, hxreg, ?_, hxc⟩
  have ht := centredLimitPointsConverge_tendsto_time hxc
  have hle := le_of_tendsto' ht fun k =>
    sub_le_iff_le_add.mpr ((hs'q (ν (μ'' k))).2.trans
      ((add_le_add (le_refl _) (hsq (ν (μ'' k))).2).trans_eq (add_comm _ _)))
  linarith

end RicciFlow.Bamler.Structure
