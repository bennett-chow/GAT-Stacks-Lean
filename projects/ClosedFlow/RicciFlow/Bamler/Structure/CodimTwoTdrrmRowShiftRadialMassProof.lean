/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowShiftChildrenProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # The shift radial mass child over the worldline radius floor and a local lower bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5826–5834, `eq_intint_bigger_la2` for small `τ'`, with `∂_t q∞ = 0`).

`codimTwoTdrrmRowShiftRadialMass_of_children` proves
`CodimTwoTdrrmRowShiftRadialMassStatementGen` (`CodimTwoTdrrmRowSplitLargeProof.lean`) over

* `CodimTwoTdrrmRowShiftRadiusFloorStatementGen` (`CodimTwoTdrrmRowShiftChildrenProof.lean`,
  used at the time `Tᵢ - s` only);
* `CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen` (new: `q^{(r)}ᵢ ≥ (3/4) q∞(z)` on
  `[t' - 2τ₂, t'] × B_t(x'ᵢ, ρ)`, `t' = Tᵢ - s`, on late rows).

Proved here, as in `codimTwoTdrrmRatioRadialMass_of_children` at `s = a`:

* `LimitRow.exists_ball_mass_ge`: under `r_Rm(x, t') > r` and `t' - t` small,
  `ν_{x, t'; t}(B_t(x, ρ)) ≥ 1 - H_n (t' - t) / (ρ/2)²` (an `H_n`-centre lies within `ρ/2`,
  Bamler II Lemma 9.19(a), then Chebyshev);
* `CodimTwoBadRowGen.shift_radial_integrable`: integrability on the window;
* the assembly: `∫ (q^{(r)}ᵢ)₊ dν_t ≥ (3/4) q∞(z) · (2/3)` at each `t` of the window.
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

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (the almost radial potential is `≥ (3/4) q∞(z)` near `(x'ᵢ, Tᵢ - s)`).** In the
situation of `CodimTwoTdrrmRowShiftRadialMassStatementGen`, for every `z` with `q∞(z) > 0`,
every `s ≥ a` and every pole scale `r > 0` there are `ρ, τ₂ > 0` such that on late rows, for
`t ∈ [t' - 2τ₂, t']` (`t' = Tᵢ - s`) and `x` in the `g_t`-ball `B(x'ᵢ, ρ)`, where
`x'ᵢ = ψᵢ(z)` is the chart point at time `-a`, `q^{(r)}ᵢ(t, x) ≥ (3/4) q∞(z)`.

Why true (the source, lines 5826–5834). `q^{(r)}ᵢ - q^{(1)}ᵢ → 0` uniformly on the window
(almost selfsimilarity, as in `codimTwoTdrrmRatioRadialLocalLower`). The limit is static and
`∂_t q∞ = 0`; the trajectory of `∂_t` through `(z, -a)` stays in `ℛ` on `[-s - 1, -a]`
(`Lem_tdrrm`), the radial functions converge locally smoothly in space-time near it
(Theorem 9.31 with `ψᵢ^* ∂_t → ∂_t`), and the row point `(x'ᵢ, Tᵢ - s)` converges to its point
at time `-s`, where `q∞ = q∞(z)`. Uniform interior estimates under the radius floor make
`q^{(r)}ᵢ` equicontinuous on `P(x'ᵢ, Tᵢ - s; r₀)`. At `s = a` this is the proved
`codimTwoTdrrmRatioRadialLocalLower`. -/
def CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen (n : ℕ) : Prop :=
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
        ∀ z, 0 < q z → ∀ s : ℝ, a ≤ s → ∀ r : ℝ, 0 < r →
          ∃ ρ : ℝ, 0 < ρ ∧ ∃ τ₂ : ℝ, 0 < τ₂ ∧ ∀ᶠ i in atTop,
          ∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ₂) ((X (φ (σ (χ i)))).T + -s),
          ∀ x ∈ riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric t) (L.chart (χ i) z) ρ,
            3 / 4 * q z ≤ almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x

/-! ## Ball mass and integrability on a row -/

/-- **Short-time ball mass of a conjugate kernel about its base point.** Under
`r_Rm(x, t') > r`, `t' - t ≤ r²` and `t' - t ≤ ρ² / (16 (C + √H_n)²)`,
`ν_{x, t'; t}(B_t(x, ρ)) ≥ 1 - H_n (t' - t) / (ρ/2)²`. -/
theorem LimitRow.exists_ball_mass_ge [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) (x : Z.M) {t t' r ρ : ℝ}, 0 < r →
      0 < ρ → splittingStart Z.T Z.tolerance 1 < t → t ≤ t' → t' < Z.T → t' - t ≤ r ^ 2 →
      t' - t ≤ ρ ^ 2 / (16 * (C + Real.sqrt (Hn (Module.finrank ℝ E))) ^ 2) →
      ENNReal.ofReal r < curvatureRadius Z.S x t' →
      1 - Hn (Module.finrank ℝ E) * (t' - t) / (ρ / 2) ^ 2 ≤
        (conjugateKernelMeasure Z.S.base.metric Z.K t' x t).real
          (riemannianBallOf (Z.S.base.metric t) x ρ) := by
  obtain ⟨C, hC, hcen⟩ := LimitRow.exists_edist_center_le.{u} (E := E)
  refine ⟨C, hC, ?_⟩
  intro Y Z x t t' r ρ hr hρ hst htt' ht'T hgap hgapρ hrad
  obtain ⟨w, hw⟩ := Z.exists_isHnCenter_of_start_lt x hst htt' ht'T.le
  have hd := hcen Z x hr hst htt' ht'T hgap hrad w hw
  have hH := Hn_pos (Module.finrank ℝ E)
  set H := Hn (Module.finrank ℝ E) with hHdef
  set A := C + Real.sqrt H with hA
  have hApos : 0 < A := by positivity
  have hsq : Real.sqrt (t' - t) ≤ ρ / (4 * A) := by
    have h4 : t' - t ≤ (ρ / (4 * A)) ^ 2 := by
      have e : (ρ / (4 * A)) ^ 2 = ρ ^ 2 / (16 * A ^ 2) := by
        field_simp
        ring
      rw [e]
      exact hgapρ
    calc Real.sqrt (t' - t) ≤ Real.sqrt ((ρ / (4 * A)) ^ 2) := Real.sqrt_le_sqrt h4
      _ = ρ / (4 * A) := Real.sqrt_sq (by positivity)
  have hlin : C * Real.sqrt (t' - t) + Real.sqrt (H * (t' - t)) =
      A * Real.sqrt (t' - t) := by
    rw [Real.sqrt_mul hH.le, hA]
    ring
  have hmul : A * Real.sqrt (t' - t) ≤ A * (ρ / (4 * A)) :=
    mul_le_mul_of_nonneg_left hsq hApos.le
  have e2 : A * (ρ / (4 * A)) = ρ / 4 := by
    field_simp
  have hd' : riemannianEDistOf (Z.S.base.metric t) x w < ENNReal.ofReal (ρ / 2) := by
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).2 ?_)
    rw [hlin]
    linarith
  have h1 : splittingStart Z.T Z.tolerance 1 ≤ t := hst.le
  have hm : 1 - H * (t' - t) / (ρ / 2) ^ 2 ≤
      (conjugateKernelMeasure Z.S.base.metric Z.K t' x t).real
        (riemannianBallOf (Z.S.base.metric t) w (ρ / 2)) :=
    hw.one_sub_variance_div_le_ball_mass Z.heatKernel h1 ht'T.le (half_pos hρ)
  have hsub : riemannianBallOf (Z.S.base.metric t) w (ρ / 2) ⊆
      riemannianBallOf (Z.S.base.metric t) x ρ := by
    intro v hv
    change riemannianEDistOf (Z.S.base.metric t) w v < ENNReal.ofReal (ρ / 2) at hv
    change riemannianEDistOf (Z.S.base.metric t) x v < ENNReal.ofReal ρ
    calc riemannianEDistOf (Z.S.base.metric t) x v
        ≤ riemannianEDistOf (Z.S.base.metric t) x w +
            riemannianEDistOf (Z.S.base.metric t) w v :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := ENNReal.add_lt_add hd' hv
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hP := Z.heatKernel.isProbabilityMeasure_conjugate h1 htt' ht'T.le x
  have hP' : IsProbabilityMeasure (conjugateKernelMeasure Z.S.base.metric Z.K t' x t) := hP
  have hmono := measureReal_mono (μ := conjugateKernelMeasure Z.S.base.metric Z.K t' x t) hsub
    (measure_ne_top _ _)
  linarith

/-- **Integrability on the window at an arbitrary base point** (the argument of
`codimTwoTdrrmRatioRadialIntegrable`). -/
theorem CodimTwoBadRowGen.shift_radial_integrable {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) (yZ : Fin (codimTwoSplitDim n) → ℝ → Z.M → ℝ)
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p yZ)
    {s τ : ℝ} (r : ℝ) (hτ : 0 < τ) (htolS : Z.tolerance < s)
    (hstart : splittingStart Z.T Z.tolerance 1 ≤ Z.T - (s + 2 * τ)) (x : Z.M) :
    (∀ t ∈ Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ),
      Integrable (fun x' => max (almostRadialPotential Z.S.base.metric Z.K Z.T r Z.p yZ t x') 0)
        (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) x t)) ∧
    IntervalIntegrable (fun t => ∫ x', max (almostRadialPotential
        Z.S.base.metric Z.K Z.T r Z.p yZ t x') 0
        ∂conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) x t) MeasureTheory.volume
      (Z.T + -s - 2 * τ) (Z.T + -s - τ) := by
  have hab : Z.T + -s - 2 * τ ≤ Z.T + -s - τ := by linarith
  have hband : Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ⊆
      Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) := by
    refine Icc_subset_Icc (by linarith) ?_
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hbefore : Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ⊆
      Ico (splittingStart Z.T Z.tolerance 1) Z.T :=
    fun t ht => ⟨(hband ht).1, by linarith [ht.2, Z.tolerance_mem.1]⟩
  have hys (j : Fin (codimTwoSplitDim n)) := (hy.smooth j).mono (prod_mono hband Subset.rfl)
  have hq' := almostRadialPotential_contMDiffOn Z.toLimitRow.heatKernel le_rfl hbefore hys r Z.p
  have hF : ContinuousOn (Function.uncurry fun t x' => max (almostRadialPotential
      Z.S.base.metric Z.K Z.T r Z.p yZ t x') 0)
      (Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ×ˢ univ) :=
    continuous_max.comp_continuousOn
      (hq'.continuousOn.prodMk (continuousOn_const (c := (0 : ℝ))))
  have hs0 : 0 < s := Z.tolerance_mem.1.trans htolS
  have hst' : splittingStart Z.T Z.tolerance 1 < Z.T + -s := by linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 : splittingStart Z.T Z.tolerance 1 ≤ t := (hband ht).1
    have hP := Z.toLimitRow.heatKernel.isProbabilityMeasure_conjugate h1
      (show t ≤ Z.T + -s by linarith [ht.2]) (show Z.T + -s ≤ Z.T by linarith) x
    have hP' : IsProbabilityMeasure
        (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) x t) := hP
    have hc : Continuous fun x' => max (almostRadialPotential
        Z.S.base.metric Z.K Z.T r Z.p yZ t x') 0 := by
      rw [← continuousOn_univ]
      exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x' _ => ⟨ht, mem_univ x'⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hcont := Z.toLimitRow.heatKernel.continuousOn_conjugate_moving_integral
      Z.toLimitRow.locallySmooth hst' (show Z.T + -s ≤ Z.T by linarith) x
      (fun t ht => ⟨(hband ht).1, by linarith [ht.2]⟩) _ hF
    exact (hcont.mono (uIcc_of_le hab).le).intervalIntegrable

/-! ## The assembly -/

/-- **The shift radial mass child over the worldline radius floor and the shifted local lower
bound.** -/
theorem codimTwoTdrrmRowShiftRadialMass_of_children {n : ℕ}
    (hF : CodimTwoTdrrmRowShiftRadiusFloorStatementGen.{u} E n)
    (hB : CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftRadialMassStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z hz s has r hr
  obtain ⟨ρ, hρ, τ₂, hτ₂, hlow⟩ := hB hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ
    L hpt χ hχ yinf q hy hq z hz s has r hr
  obtain ⟨r₀, hr₀, hfl⟩ := hF hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
  obtain ⟨Cb, hCb, hball⟩ := LimitRow.exists_ball_mass_ge.{u} (E := E)
  have ha1 : 1 < a := ha.1
  have hH := Hn_pos (Module.finrank ℝ E)
  set H := Hn (Module.finrank ℝ E) with hHdef
  set A := Cb + Real.sqrt H with hA
  have hApos : 0 < A := by positivity
  have hr2 : 0 < r₀ / 2 := half_pos hr₀
  have hrlt : ENNReal.ofReal (r₀ / 2) < ENNReal.ofReal r₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)
  set τ₀ : ℝ := min τ₂ (min ((r₀ / 2) ^ 2 / 2) (min (ρ ^ 2 / (32 * A ^ 2))
    ((ρ / 2) ^ 2 / (6 * H)))) with hτ₀
  refine ⟨τ₀, by positivity, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hττ₂ : τ ≤ τ₂ := hτ.2.trans (min_le_left _ _)
  have hτr : τ ≤ (r₀ / 2) ^ 2 / 2 :=
    hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτA : τ ≤ ρ ^ 2 / (32 * A ^ 2) :=
    hτ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτH : τ ≤ (ρ / 2) ^ 2 / (6 * H) :=
    hτ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at hτr hτA hτH
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hχ.tendsto_atTop.eventually hfl, hlow,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * τ + 1)]
    with i hfi hli hstart
  set W := X (φ (σ (χ i))) with hW
  have hsa : W.T + -s ≤ W.T + -a := by linarith
  have htolS : W.tolerance < s := by linarith [W.tolerance_mem.2, ha.1]
  have hmi := CodimTwoBadRowGen.shift_radial_integrable W (y (φ (σ (χ i))))
    (hsplitY (φ (σ (χ i)))) r hτ0 htolS (by linarith) (L.chart (χ i) z)
  have hrad : ENNReal.ofReal (r₀ / 2) <
      curvatureRadius W.S (L.chart (χ i) z) (W.T + -s) :=
    hrlt.trans_le (hfi (W.T + -s) ⟨le_rfl, hsa⟩)
  have hab : W.T + -s - 2 * τ ≤ W.T + -s - τ := by linarith
  -- the pointwise lower bound on the window
  have hpt' : ∀ t ∈ Icc (W.T + -s - 2 * τ) (W.T + -s - τ), q z / 2 ≤
      ∫ x, max (almostRadialPotential W.S.base.metric W.K W.T r W.p (y (φ (σ (χ i)))) t x) 0
        ∂conjugateKernelMeasure W.S.base.metric W.K (W.T + -s) (L.chart (χ i) z) t := by
    intro t ht
    have h1 : splittingStart W.T W.tolerance 1 ≤ t := by linarith [ht.1]
    have hgap : W.T + -s - t ≤ 2 * τ := by linarith [ht.1]
    have hgap0 : 0 ≤ W.T + -s - t := by linarith [ht.2]
    have hm : 1 - H * (W.T + -s - t) / (ρ / 2) ^ 2 ≤
        (conjugateKernelMeasure W.S.base.metric W.K (W.T + -s) (L.chart (χ i) z) t).real
          (riemannianBallOf (W.S.base.metric t) (L.chart (χ i) z) ρ) :=
      hball W.toLimitRow (L.chart (χ i) z) hr2 hρ
        (show splittingStart W.T W.tolerance 1 < t by linarith [ht.1]) (by linarith [ht.2])
        (show W.T + -s < W.T by linarith) (by linarith)
        (by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ 16 * A ^ 2)])
        hrad
    have hHg : H * (W.T + -s - t) / (ρ / 2) ^ 2 ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : H * (W.T + -s - t) ≤ H * (2 * τ) := mul_le_mul_of_nonneg_left hgap hH.le
      linarith
    have hP := W.toLimitRow.heatKernel.isProbabilityMeasure_conjugate h1
      (show t ≤ W.T + -s by linarith [ht.2]) (show W.T + -s ≤ W.T by linarith)
      (L.chart (χ i) z)
    have hP' : IsProbabilityMeasure
        (conjugateKernelMeasure W.S.base.metric W.K (W.T + -s) (L.chart (χ i) z) t) := hP
    have hBm : MeasurableSet (riemannianBallOf (W.S.base.metric t) (L.chart (χ i) z) ρ) :=
      (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).measurableSet
    have hmain := integral_max_zero_ge_of_le_on _ inferInstance _ hBm
      (hli t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hmi.1 t ht)
    have hm23 : 2 / 3 ≤
        (conjugateKernelMeasure W.S.base.metric W.K (W.T + -s) (L.chart (χ i) z) t).real
          (riemannianBallOf (W.S.base.metric t) (L.chart (χ i) z) ρ) := by linarith
    have hq0 : 0 ≤ 3 / 4 * q z := by positivity
    have := mul_le_mul_of_nonneg_left hm23 hq0
    linarith
  have hconst : ∫ _t in (W.T + -s - 2 * τ)..(W.T + -s - τ), q z / 2 = τ * (q z / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hmi.2 hpt'
  rw [hconst] at hmono
  calc q z / 2 = τ⁻¹ * (τ * (q z / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ0.le)

end RicciFlow.Bamler.Structure
