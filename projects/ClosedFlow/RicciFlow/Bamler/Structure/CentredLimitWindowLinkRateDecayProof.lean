/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayFloorChildren
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRmScaleProof
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmallDim
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # (κ1b-2-i) over its floors: route B, the Hessian subsolution and the mean value inequality

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. This file proves the frozen
(κ1b-2-i) `CentredLimitWindowLinkRateDecayStatement` (`CentredLimitWindowLinkEarlyDriftChildren`)
over the two floors of `CentredLimitWindowLinkRateDecayFloorChildren.lean`
(`centredLimitWindowLinkRateDecay_of_floors`).

Write `m = φ(κ κ' ψ n)`, `xₙ = Lc.chart (κ κ' ψ n) x`, `Uₘ = Bₘ(yₘ - yₘ(zₘ, pₘ))` (the
coordinates `centredPoleCoords`) and `J_ε = [-5/8, -1/2 - ε]`. The steps are:

* **Rate = Laplacian.** `Uₘ` is the strong splitting map of the split rows
  (`CentredPastRows.splitRow_split`), so it is caloric on the splitting band. Derivatives within
  the nontrivial `J_ε` are unique, so `Dr n s = Δ Uₘᵃ(xₙ, T + s)`. Then
  `|Δ U| ≤ √n |∇² U|` (`laplacian_sq_le_dim_mul_normSq_hessTensorAt`).
* **Pointwise Hessian from integrated Hessian** (`rdc_hess_le`, generic on a limit row): we use
  - the subsolution `∂ₜ|∇²U|² ≤ Δ|∇²U|² + C|Rm||∇²U|²` (`heatHessianSubsolution`);
  - the local mean value inequality at a curvature radius `r`
    (`ricciFlowLocalMeanValueAt_of_two_le`);
  - the volume floor of `B(x, r/4)`;
  - the kernel floor `K ≥ c` on the cylinder (`LimitRow.lintegral_le_conjugate`).
  Together these bound `|∇²U|²(x, t₀)` by `C/(r² v c)` times the conjugate space-time integral of
  `|∇²U|²` over the cylinder.
* **Smallness.** Prop 12.21 for the split rows (`LimitRow.eventually_hessian_lintegral_le`, the
  tolerances `δₘ → 0`) makes that integral eventually `≤ e`, for any `e > 0`.
* **Scale.** `r = min ρ 1 / 2`, with `ρ` the curvature floor of `centredLimitWindowLinkRmScale`;
  the two floors are the children at scale `min ρ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The generic step: a pointwise Hessian bound on a limit row -/

/-- **Pointwise Hessian bound from the integrated one**, on a limit row with a strong splitting
map. If `r` is a curvature radius at `(x, t₀)`, the cylinder `[t₀ - r², t₀]` lies in the open
splitting band, `|B_{t₀}(x, r/4)| ≥ v`, the conjugate kernel is `≥ c` on the cylinder over
`B_{t₀}(x, r)`, and `∫∫ |∇²yₐ|² dν ds ≤ e` over the cylinder, then
`|∇²yₐ|²(x, t₀) ≤ C/(r² v) c⁻¹ e`. -/
private theorem rdc_hess_le [NeZero (Module.finrank ℝ E)] (hn2 : 2 ≤ Module.finrank ℝ E) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) {k : ℕ}
      {y : Fin k → ℝ → Z.M → ℝ},
      IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y →
      ∀ (a : Fin k) (x : Z.M) (t₀ r v c e : ℝ), 0 < r → 0 < v → 0 < c → 0 ≤ e →
      splittingStart Z.T Z.tolerance 1 < t₀ - r ^ 2 →
      t₀ < splittingEnd Z.T Z.tolerance 1 →
      IsCurvatureRadius Z.S x t₀ r →
      ENNReal.ofReal v ≤ sliceVolume Z.S.base.metric t₀
        (riemannianBallOf (Z.S.base.metric t₀) x (r / 4)) →
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ w ∈ riemannianBallOf (Z.S.base.metric t₀) x r,
        c ≤ Z.K Z.p Z.T w s) →
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ w,
        ENNReal.ofReal (normSq0S (Z.S.base.metric s) w 2
          (hessTensorAt (Z.S.base.metric s) (y a s) w))
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s ≤ ENNReal.ofReal e →
      hessFamilyNormSq Z.S.base.metric (y a) t₀ x ≤ Ca / (r ^ 2 * v) * c⁻¹ * e := by
  obtain ⟨Cb, hCb, hHessC⟩ := heatHessianSubsolution.{u, uE} (Module.finrank ℝ E)
  obtain ⟨Ca, hCa, hMVC⟩ := ricciFlowLocalMeanValueAt_of_two_le.{u, uE} hn2 Cb hCb
  refine ⟨Ca, hCa, ?_⟩
  intro Y Z k y hy a x t₀ r v c e hr hv hc he hlo hhi hcr hvolB hden hint
  have hδ := Z.tolerance_mem
  have horder := splitting_time_order (T := Z.T) hδ.1 hδ.2 one_pos
  have hcyl : Icc (t₀ - r ^ 2) t₀ ⊆
      Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) :=
    fun s hs => ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hcar : Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) ⊆
      Z.D.carrier :=
    (Icc_subset_Icc le_rfl horder.2.le).trans Z.window
  have hreg : Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) ⊆
      Z.D.regular :=
    (Ioo_subset_Ioo le_rfl horder.2.le).trans Z.regularSlab
  obtain ⟨hfsm, hfsub⟩ := hHessC E rfl Z.M Z.D Z.S Z.isSolutionOn Z.flow _ _ horder.1 hcar
    hreg (Z.locallySmooth.mono le_rfl horder.2.le) (y a) (hy.smooth a) (hy.heat a)
  have hsub : ∀ s ∈ Ioo (t₀ - r ^ 2) t₀,
      ∀ w ∈ riemannianBallOf (Z.S.base.metric t₀) x r,
      deriv (fun s' => hessFamilyNormSq Z.S.base.metric (y a) s' w) s ≤
        sliceLaplacian Z.S.base.metric s (hessFamilyNormSq Z.S.base.metric (y a) s) w +
          Cb * r⁻¹ ^ 2 * hessFamilyNormSq Z.S.base.metric (y a) s w := by
    intro s hs w hw
    have hsI := hcyl (Ioo_subset_Icc_self hs)
    have h1 := hfsub s hsI w
    have h2 : Real.sqrt (normSq0S (Z.S.base.metric s) w 4 (Z.S.base.rm04 s w)) ≤ r⁻¹ ^ 2 :=
      hcr.2 s (hcar (Ioo_subset_Icc_self hsI))
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, sq_nonneg r]⟩) w hw
    have h3 : 0 ≤ hessFamilyNormSq Z.S.base.metric (y a) s w := normSq0S_nonneg _ _ _ _
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hCb) h3))
  have hMVi := hMVC E rfl Z.M Z.D Z.S Z.isSolutionOn Z.flow x t₀ r hcr (hcyl.trans hreg)
    (Z.locallySmooth.mono hlo.le (by linarith [horder.2]))
    (hessFamilyNormSq Z.S.base.metric (y a))
    (hfsm.mono (prod_mono hcyl Subset.rfl)) (fun s _ w => normSq0S_nonneg _ _ _ _) hsub
  have : IsFiniteMeasure (sliceVolume Z.S.base.metric t₀) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hvol : v ≤ (sliceVolume Z.S.base.metric t₀
      (riemannianBallOf (Z.S.base.metric t₀) x (r / 4))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hvolB
  have hdiv : Ca / (r ^ 2 * (sliceVolume Z.S.base.metric t₀
      (riemannianBallOf (Z.S.base.metric t₀) x (r / 4))).toReal) ≤ Ca / (r ^ 2 * v) :=
    div_le_div_of_nonneg_left hCa (by positivity) (mul_le_mul_of_nonneg_left hvol (sq_nonneg r))
  have htrans : ∫⁻ s in Icc (t₀ - r ^ 2) t₀,
      ∫⁻ w in riemannianBallOf (Z.S.base.metric t₀) x r,
        ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) s w)
          ∂sliceVolume Z.S.base.metric s ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ w,
        ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) s w)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    exact Z.lintegral_le_conjugate (hlo.le.trans hs.1) (by linarith [hs.2, horder.2, hhi])
      (Z.measurableSet_riemannianBallOf _ _ _) hc (fun w hw => hden s hs w hw) _
      (fun w => normSq0S_nonneg _ _ _ _)
  have hfin : ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) t₀ x) ≤
      ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
    calc ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) t₀ x)
        ≤ _ := hMVi
      _ ≤ ENNReal.ofReal (Ca / (r ^ 2 * v)) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal e) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hdiv) (htrans.trans (mul_le_mul' le_rfl hint))
      _ = ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← ENNReal.ofReal_mul (by positivity),
            mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-! ## The parent -/

/-- **(κ1b-2-i) over the two floors** (route B; see the module docstring). -/
theorem centredLimitWindowLinkRateDecay_of_floors
    (hV : CentredLimitWindowLinkBallVolumeStatement.{u} E)
    (hKf : CentredLimitWindowLinkKernelFloorStatement.{u} E) :
    CentredLimitWindowLinkRateDecayStatement.{u} E := by
  intro _ hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8 Dr hDr η hη
  obtain ⟨ρ, hρ0, hρev⟩ := centredLimitWindowLinkRmScale hEps hdim A X e y w T₀ L z p B δ D h
    Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid
    hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink
  have hr₀ : 0 < min ρ 1 := lt_min hρ0 one_pos
  have hr₀1 : min ρ 1 ≤ 1 := min_le_right _ _
  have hfl : ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
      ENNReal.ofReal (min ρ 1) ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S
        (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s) := by
    filter_upwards [hρev] with n hn s hs
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hn s ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨v, hv, hvev⟩ := hV hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach
    ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 (min ρ 1) hr₀ hr₀1 hfl
  obtain ⟨cK, hcK, hcev⟩ := hKf hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc
    hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 (min ρ 1) hr₀
    hr₀1 hfl
  have hr : 0 < min ρ 1 / 2 := half_pos hr₀
  have hr2 : (min ρ 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨Ca, hCa, hG⟩ := rdc_hess_le (E := E) (by rw [hdim]; norm_num)
  have hBc : 0 ≤ Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ := by positivity
  have hn0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by rw [hdim]; norm_num
  obtain ⟨e', he0, he1, heε, hBe⟩ : ∃ e' : ℝ, 0 < e' ∧ e' ≤ 1 / 2 ∧ e' ≤ ε ∧
      (Module.finrank ℝ E : ℝ) * (Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ * e') ≤ η ^ 2 := by
    set Bc := Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ with hBcdef
    set nE := (Module.finrank ℝ E : ℝ) with hnE
    refine ⟨min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))), lt_min (lt_min (by norm_num) hε)
      (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))) ≤ η ^ 2 / (nE * (Bc + 1)) :=
      min_le_right _ _
    have h2 : nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) ≤ η ^ 2 := by
      rw [show nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) = η ^ 2 * (Bc / (Bc + 1)) by
        field_simp]
      exact mul_le_of_le_one_right (sq_nonneg η) ((div_le_one (by linarith)).2 (by linarith))
    calc nE * (Bc * min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))))
        ≤ nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hBc) hn0.le
      _ ≤ η ^ 2 := h2
  have hinv : (2 : ℝ) ≤ e'⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) he0]
    linarith
  have hint := LimitRow.eventually_hessian_lintegral_le (X := h.splitRow Y hent) h.tendsto
    (h.splitRow_split Y hent) (e := e') ⟨he0, by linarith⟩ (τ₀ := -1 / 8 - (min ρ 1 / 2) ^ 2)
    (τ₁ := -ε) (by linarith) (by linarith)
  have hσt := (hκ.comp (hκ'.comp hψ)).tendsto_atTop
  have hφσ : Tendsto (fun n => φ ((κ ∘ κ' ∘ ψ) n)) atTop atTop :=
    hlim.1.tendsto_atTop.comp hσt
  have hδev : ∀ᶠ i in atTop, δ i < ε := h.tendsto.eventually (gt_mem_nhds hε)
  filter_upwards [hfl, hvev, hcev, hφσ.eventually hint, hDr, hφσ.eventually hδev]
    with n hfln hvn hcn hin hdn hδn s hs
  have hT : (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T = (z (φ ((κ ∘ κ' ∘ ψ) n))).time + 1 / 2 :=
    rfl
  have hst := h.start_add (φ ((κ ∘ κ' ∘ ψ) n))
  have hend : splittingEnd (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1 =
      (z (φ ((κ ∘ κ' ∘ ψ) n))).time - δ (φ ((κ ∘ κ' ∘ ψ) n)) := by
    simp only [splittingEnd, one_pow, mul_one]
  have hlo : splittingStart (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1 <
      (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - (min ρ 1 / 2) ^ 2 := by
    rw [hT]; linarith [hs.1]
  have hhi : (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s <
      splittingEnd (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1 := by
    rw [hT, hend]; linarith [hs.2]
  -- the curvature radius `r = min ρ 1 / 2` of the split row
  have hcr1 := isCurvatureRadius_of_lt (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S hr
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)) (hfln s hs))
  have hcr : IsCurvatureRadius (h.splitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).S
      (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)
      (min ρ 1 / 2) :=
    ⟨hcr1.1, fun s' hs' hst' w hw => hcr1.2 s'
      ((X (φ ((κ ∘ κ' ∘ ψ) n))).domain.regular_subset (h.slab _ hs')) hst' w hw⟩
  have hvol := hvn s hs
  rw [show min ρ 1 / 8 = min ρ 1 / 2 / 4 by ring] at hvol
  have hint' := (lintegral_mono_set (Icc_subset_Icc
    (show (h.splitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + (-1 / 8 - (min ρ 1 / 2) ^ 2) ≤
      (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - (min ρ 1 / 2) ^ 2 by
        rw [hT]; dsimp only; linarith [hs.1])
    (show (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s ≤
      (h.splitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + -ε by
        rw [hT]; dsimp only; linarith [hs.2]))).trans (hin a)
  have hH := hG (h.splitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))) (h.splitRow_split Y hent _) a
    (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) _ (min ρ 1 / 2) v cK e' hr hv hcK he0.le hlo hhi hcr hvol
    (fun s' hs' w hw => hcn s hs s' hs' w hw) hint'
  -- the rate is the Laplacian
  have hband : (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s ∈
      Icc (splittingStart (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1)
        (splittingEnd (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1) :=
    ⟨hlo.le.trans (by linarith [sq_nonneg (min ρ 1 / 2)]), hhi.le⟩
  have hheat := (h.splitRow_split Y hent (φ ((κ ∘ κ' ∘ ψ) n))).heat a _ hband
    (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)
  have hJ : (-5 / 8 : ℝ) < -1 / 2 - ε := by linarith
  have hf : HasDerivWithinAt (fun σ : ℝ => (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + σ) 1
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s :=
    (hasDerivWithinAt_id s _).const_add _
  have hmaps : MapsTo (fun σ : ℝ => (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + σ)
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε))
      (Icc (splittingStart (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1)
        (splittingEnd (z (φ ((κ ∘ κ' ∘ ψ) n))).time (δ (φ ((κ ∘ κ' ∘ ψ) n))) 1)) :=
    fun σ hσ => ⟨by rw [hT]; linarith [hσ.1], by rw [hT, hend]; linarith [hσ.2]⟩
  have heq := (uniqueDiffOn_Icc hJ s hs).eq_deriv _ (hdn s hs) (hheat.comp s hf hmaps)
  rw [heq, mul_one]
  -- `|Δ U| ≤ √n |∇² U|`
  have hsmU := splitting_component_contMDiff
    ((h.splitRow_split Y hent (φ ((κ ∘ κ' ∘ ψ) n))).smooth a) hband
  have hl := laplacian_sq_le_dim_mul_normSq_hessTensorAt
    ((h.splitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).S.base.metric
      ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)) hsmU (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)
  calc _ ≤ _ := Real.abs_le_sqrt hl
    _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) *
          (Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ * e')) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH hn0.le)
    _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hBe
    _ = η := Real.sqrt_sq hη.le

end RicciFlow.Bamler.Structure
