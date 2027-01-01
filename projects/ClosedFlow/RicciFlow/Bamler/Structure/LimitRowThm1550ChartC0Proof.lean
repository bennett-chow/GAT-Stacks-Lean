/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartBoundsSplit
import RicciFlow.Bamler.Structure.LimitRowSplittingCoordBoundGenProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevCoordPStarRadiusProof
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.Thm1550Full

/-! # (Lc-1a) `LimitRowThm1550ChartC0BoundsStatement k`, proved for every `k`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX 5346–5348,
`Prop_properties_splitting_map`), `Lem_splitting_map_HE_control_beyond` (TeX 6454–6488);
Bamler I, `Thm_HK_pointwise_Gaussian` and Lemma 2.7; Bamler II, Theorem 9.31 (the kernel floor
`density_lower`). Job J289.

`limitRowThm1550ChartC0Bounds k` proves the child (Lc-1a) of
`LimitRowThm1550ChartBoundsSplit.lean` through the kernel floor of `D` (no point clause, no
correspondence `C`): for compact `K` of the chart region of `ℛ_{(a,0)}`,

* the chart image `K̂` (`lrstRead id`) is a compact subset of `ℛ_{(a,0)} ⊆ ℛ*`
  (`thm1550Reg_subset_limitRowStar (limitRowRegularStar E)`), with times in `(a, -δ]`;
* `D.density_lower` gives `K(pᵢ, Tᵢ; ψᵢ x, Tᵢ + t(x)) ≥ c₀` eventually;
* `LimitRow.lc1a_dirac_le` (the port of `LimitRow.coordPStar_dirac_le` from the scale `3` to any
  scale `L ≥ 1`: width-`9` Gaussian bound at an `H_n`-centre with the Nash floor
  `𝒩_{p,T}(τ) ≥ -Y - (n/2) log L²`, `τ ≤ L`) bounds `d_{W₁}(ν_{p,T; T + t}, δ_{ψᵢ x})`;
* `LimitRow.coordPStar_mono` carries it back to time `T - L`, `L = 1 - a`;
* the HE control `IsStrongSplittingMap.abs_le_lrcbWindow` (J226) bounds `|yⁱ_l|`.

No hypothesis is `hstar`, B1 or `NashRowOriginalRadius*`; the draft
`LimitRowSplittingCoordBoundProof` is not imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf

/-! ## The constants at scale `L` -/

/-- The Nash floor at scales `τ ≤ L`: `Y + (n/2) log (L L)`. -/
def lc1aNash (n : ℕ) (Y L : ℝ) : ℝ := Y + (n : ℝ) / 2 * Real.log (L * L)

/-- The Gaussian prefactor at the time floor `δ` and scale `L`. -/
def lc1aPrefactor (n : ℕ) (Y δ L : ℝ) : ℝ :=
  gaussianKernelBound n (-(n : ℝ) / 2) 1 * δ ^ (-((n : ℝ) / 2)) * Real.exp (lc1aNash n Y L)

/-- The transport radius at scale `L`: `√(9 L max(0, -log(c₀ / P))) + √(L H_n)`. -/
def lc1aBound (n : ℕ) (Y c₀ δ L : ℝ) : ℝ :=
  Real.sqrt (9 * L * max 0 (-Real.log (c₀ / lc1aPrefactor n Y δ L))) + Real.sqrt (L * Hn n)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Row estimates at scale `L` -/

namespace LimitRow

variable {Y : ℝ}

/-- **The Nash floor of a limit row at scales `τ ≤ L`** (port of `coordPStar_nash_floor`, scale
`3 → L`), once the row starts `2L` before the pole. -/
theorem lc1a_nash_floor [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y) {L : ℝ}
    (hL : 1 ≤ L) (h2L : Z.shiftStart ≤ -(2 * L)) {τ : ℝ} (hτ : 0 < τ) (hτL : τ ≤ L) :
    -lc1aNash (Module.finrank ℝ E) Y L ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - τ) Z.T Z.p := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := hn'.ne'
  have hss := Z.shiftStart_eq
  have hstart : splittingStart Z.T Z.tolerance 1 < Z.T - L := by linarith
  have hR : ∀ y, -(Module.finrank ℝ E : ℝ) / 2 ≤ Z.S.scalar (Z.T - L) y := by
    intro y
    have : Nonempty Z.M := ⟨y⟩
    have h := scalar_lower_bound_from_earlier_slice Z.S Z.isSolutionOn hstart
      ((Icc_subset_Icc_right (by linarith)).trans Z.window)
      ((Ioo_subset_Ioo_right (by linarith)).trans Z.regularSlab) y
    refine le_trans ?_ h.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn'.le (by norm_num) (by linarith)
  have h1 := pointedNashEntropy_two_scale Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
    Z.regularSlab Z.window hn one_pos hL (by linarith) Z.p hR
  have h2 := pointedNashEntropy_two_scale Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
    Z.regularSlab Z.window hn hτ hτL (by linarith) Z.p hR
  have hQ : L / 1 * (1 - 2 * (-(Module.finrank ℝ E : ℝ) / 2) /
      (Module.finrank ℝ E : ℝ) * (L - 1)) = L * L := by
    field_simp
    ring
  have h1' : pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (L * L) ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - L) Z.T Z.p := by
    have h := h1.2.1
    rw [hQ] at h
    exact h
  have h2' : pointedNashEntropy Z.S.base.metric Z.K (Z.T - L) Z.T Z.p ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - τ) Z.T Z.p := h2.2.2
  have hent := Z.entropy
  unfold lc1aNash
  linarith

/-- **The kernel floor bounds the transport distance to the point mass, at scale `L`** (port of
`coordPStar_dirac_le`, scale `3 → L`). If the row starts `2L` before the pole,
`-L ≤ s ≤ -δ < 0` and `K(p, T; q, T + s) ≥ c₀ > 0`, then
`d_{W₁}(ν_{p, T; T + s}, δ_q) ≤ lc1aBound n Y c₀ δ L`. -/
theorem lc1a_dirac_le [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y) {L : ℝ}
    (hL : 1 ≤ L) (h2L : Z.shiftStart ≤ -(2 * L)) {s δ c₀ : ℝ} (hsL : -L ≤ s) (hsδ : s ≤ -δ)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (q : Z.M) (hq : c₀ ≤ Z.K Z.p Z.T q (Z.T + s))
    (has : splittingStart Z.T Z.tolerance 1 ≤ Z.T + s) (hsT : Z.T + s ≤ Z.T) :
    (riemannianWassersteinOne (Z.S.base.metric (Z.T + s))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has hsT le_rfl Z.p)
      (Measure.dirac q).toProbabilityMeasure).toReal ≤
      lc1aBound (Module.finrank ℝ E) Y c₀ δ L := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hhalf : Z.shiftStart / 2 ≤ s := by linarith
  have hs0 : s < 0 := by linarith
  have hτ : 0 < -s := by linarith
  have hτL : -s ≤ L := by linarith
  -- an `H_n`-centre of `ν_{p, T; T + s}`
  obtain ⟨c, hc⟩ := Z.heatKernel.exists_isHnCenter Z.locallySmooth Z.slab_superRicci has hsT
    le_rfl Z.p
  -- the transport distance through the centre
  have htri := riemannianWassersteinOne_toReal_triangle (Z.S.base.metric (Z.T + s))
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has hsT le_rfl Z.p)
    (Measure.dirac c).toProbabilityMeasure (Measure.dirac q).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at htri
  have hcen : (riemannianWassersteinOne (Z.S.base.metric (Z.T + s))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has hsT le_rfl Z.p)
      (Measure.dirac c).toProbabilityMeasure).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (Z.T - (Z.T + s))) := by
    rw [riemannianWassersteinOne_comm]
    exact hc.wassersteinOne_dirac_le Z.heatKernel has le_rfl
  have hHn := Hn_pos (Module.finrank ℝ E)
  have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * (Z.T - (Z.T + s))) ≤
      Real.sqrt (L * Hn (Module.finrank ℝ E)) := by
    apply Real.sqrt_le_sqrt
    have e : Z.T - (Z.T + s) = -s := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hτL hHn.le
    linarith
  -- the Gaussian upper bound at the centre
  have hc0 : IsHnCenter Z.S.base.metric Z.K Z.p (Z.T + 0) (Z.T + s) c := by
    rw [add_zero]
    exact hc
  have hG := Z.kernel_le_gaussian_at_center hhalf hs0 le_rfl Z.p c q hc0
  rw [add_zero, zero_sub] at hG
  -- the Nash floor
  have hN := Z.lc1a_nash_floor hL h2L hτ hτL
  rw [sub_neg_eq_add] at hN
  -- the prefactor
  have hGpos : 0 < gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 :=
    gaussianKernelBound_pos hn _ _
  have hz : -((Module.finrank ℝ E : ℝ) / 2) ≤ 0 := by
    have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    linarith
  have hpow : (-s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) ≤
      δ ^ (-((Module.finrank ℝ E : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hδ (by linarith) hz
  have hexpN : Real.exp (-pointedNashEntropy Z.S.base.metric Z.K (Z.T + s) Z.T Z.p) ≤
      Real.exp (lc1aNash (Module.finrank ℝ E) Y L) := Real.exp_le_exp.2 (by linarith)
  have hPpos : 0 < lc1aPrefactor (Module.finrank ℝ E) Y δ L := by
    unfold lc1aPrefactor
    have := Real.rpow_pos_of_pos hδ (-((Module.finrank ℝ E : ℝ) / 2))
    positivity
  have hA : gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
      (-s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
      Real.exp (-pointedNashEntropy Z.S.base.metric Z.K (Z.T + s) Z.T Z.p) ≤
      lc1aPrefactor (Module.finrank ℝ E) Y δ L := by
    unfold lc1aPrefactor
    refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hGpos.le) hexpN (Real.exp_pos _).le ?_
    exact mul_nonneg hGpos.le (Real.rpow_nonneg hδ.le _)
  -- the distance from the centre
  set d := (riemannianEDistOf (Z.S.base.metric (Z.T + s)) c q).toReal with hd_def
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hc₁ : c₀ ≤ lc1aPrefactor (Module.finrank ℝ E) Y δ L *
      Real.exp (-(d ^ 2 / (9 * -s))) :=
    hq.trans (hG.trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le))
  have hκ : 0 < c₀ / lc1aPrefactor (Module.finrank ℝ E) Y δ L := div_pos hc₀ hPpos
  have hκE : c₀ / lc1aPrefactor (Module.finrank ℝ E) Y δ L ≤
      Real.exp (-(d ^ 2 / (9 * -s))) := by
    rw [div_le_iff₀ hPpos]
    linarith [hc₁]
  have hlog := (Real.log_le_iff_le_exp hκ).2 hκE
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ,
      Lg = max 0 (-Real.log (c₀ / lc1aPrefactor (Module.finrank ℝ E) Y δ L)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ Lg := by rw [hLg]; exact le_max_left _ _
  have hdL : d ^ 2 / (9 * -s) ≤ Lg := by
    rw [hLg]
    exact (by linarith : d ^ 2 / (9 * -s) ≤
      -Real.log (c₀ / lc1aPrefactor (Module.finrank ℝ E) Y δ L)).trans (le_max_right _ _)
  have h9 : 0 < 9 * -s := by linarith
  rw [div_le_iff₀ h9] at hdL
  have hd2 : d ^ 2 ≤ 9 * L * Lg := by
    have := mul_le_mul_of_nonneg_left hτL hL0
    nlinarith
  have hdsq : d ≤ Real.sqrt (9 * L * Lg) := by
    have := Real.abs_le_sqrt hd2
    rwa [abs_of_nonneg hd0] at this
  unfold lc1aBound
  rw [← hLg]
  linarith

end LimitRow

/-! ## (Lc-1a) -/

variable (E) in
/-- **(Lc-1a) `LimitRowThm1550ChartC0BoundsStatement k`, proved** (through the kernel floor of
`D`; see the module docstring). -/
theorem limitRowThm1550ChartC0Bounds (k : ℕ) :
    LimitRowThm1550ChartC0BoundsStatement.{u} E k := by
  intro _ Y Z y htol hy φ R C hZ a M hlt hSet hI hIn hcompat D l c c' hc' K hK hKsub
  rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨0, Eventually.of_forall fun _ q hq => absurd hq (notMem_empty q)⟩
  obtain ⟨hq₀1, -, -⟩ := hKsub hq₀
  let d : R.flow.SpaceTime := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, interior_subset hq₀1⟩)
  have hKdom : K ⊆ {q | q.1 ∈ c.times ∧ q.2 ∈ c'.target} :=
    fun q hq => ⟨interior_subset (hKsub hq).1, (hKsub hq).2.1⟩
  -- the chart image of `K`
  let S : Set R.flow.SpaceTime := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' K
  have hSc : IsCompact S := hK.image_of_continuousOn ((continuousOn_lrstRead_id c c' d).mono hKdom)
  have hmemS : ∀ q ∈ K, ∀ hq : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩) ∈ S :=
    fun q hqK hq => ⟨q, hqK, lrstRead_id_of_mem c c' d hq⟩
  have hSreg : S ⊆ thm1550Reg R.flow a := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, -, h3⟩ := hKsub hq
    rw [lrstRead_id_of_mem c c' d (interior_subset h1)]
    exact h3 _
  have hSstar : S ⊆ limitRowStar Z φ R C M a hI hIn hcompat :=
    hSreg.trans (thm1550Reg_subset_limitRowStar (limitRowRegularStar E) htol hZ hSet hI hIn
      hcompat)
  -- the times
  obtain ⟨δ, hδ, hSδ⟩ := coordPStar_time_ceiling R.flow S hSc fun x hx => (hSreg hx).2.2
  have ha0 : a < 0 := by
    have h := hSreg (hmemS q₀ hq₀ (interior_subset hq₀1))
    exact h.2.1.trans h.2.2
  -- the kernel floor
  obtain ⟨η, hη, c₀, hc₀, hfloor⟩ := D.density_lower S hSc hSstar
  -- the constants
  obtain ⟨L, hLr⟩ : ∃ L : ℝ, L = 1 - a := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨W, hWr⟩ : ∃ W : ℝ≥0, (W : ℝ) = L := ⟨⟨L, by linarith⟩, rfl⟩
  obtain ⟨Λ, hΛr⟩ : ∃ Λ : ℝ≥0,
      (Λ : ℝ) = max 0 (lc1aBound (Module.finrank ℝ E) Y c₀ δ L) :=
    ⟨⟨_, le_max_left _ _⟩, rfl⟩
  refine ⟨lrcbWindowConstant (Module.finrank ℝ E) Y Λ W, ?_⟩
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.coe_nonneg
  have hτ0 : 0 ≤ lrcbTau (Module.finrank ℝ E) Λ W :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
      (by linarith)
  have hc0 : 0 < 1 / (2 * (lrcbTau (Module.finrank ℝ E) Λ W + W + 2)) :=
    div_pos one_pos (by linarith)
  have hc : 0 < min (1 / (2 * (lrcbTau (Module.finrank ℝ E) Λ W + W + 2))) δ :=
    lt_min hc0 hδ
  have hδφ : Tendsto (fun i => (Z (φ i)).tolerance) atTop (𝓝 0) :=
    htol.comp hZ.1.tendsto_atTop
  filter_upwards [hfloor, (tendsto_order.1 hδφ).2 _ hc] with i hi hdi q hq
  obtain ⟨h1, -, -⟩ := hKsub hq
  have hqt : q.1 ∈ c.times := interior_subset h1
  have hxS := hmemS q hq hqt
  obtain ⟨-, has₀, hs₀⟩ := hSreg hxS
  have hsδ : q.1 ≤ -δ := hSδ _ hxS
  change a < q.1 at has₀
  change q.1 < 0 at hs₀
  have hread : thm1550ChartRead D y l c c' i q =
      y (φ i) l ((Z (φ i)).T + q.1) (D.map i (c.toSpaceTime (c'.symm q.2, ⟨q.1, hqt⟩))) := by
    simp only [thm1550ChartRead, hqt, ↓reduceDIte, lrstSliceRead]
  rw [hread]
  -- the kernel floor at `ψᵢ x`
  have hq0 := hi 0 ⟨by linarith, hη.le⟩ _ hxS
  rw [add_zero] at hq0
  change c₀ ≤ (Z (φ i)).K (Z (φ i)).p (Z (φ i)).T
    (D.map i (c.toSpaceTime (c'.symm q.2, ⟨q.1, hqt⟩))) ((Z (φ i)).T + q.1) at hq0
  -- the tolerance
  have hδi := (Z (φ i)).tolerance_mem
  have hd1 := hdi.trans_le (min_le_left _ _)
  have hd2 := hdi.trans_le (min_le_right _ _)
  have hinv := (inv_lt_inv₀ hc0 hδi.1).2 hd1
  rw [one_div, inv_inv] at hinv
  have hss : splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1 =
      (Z (φ i)).T - (Z (φ i)).tolerance⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hse : splittingEnd (Z (φ i)).T (Z (φ i)).tolerance 1 =
      (Z (φ i)).T - (Z (φ i)).tolerance := by
    simp only [splittingEnd, one_pow, mul_one]
  have h2L : (Z (φ i)).shiftStart ≤ -(2 * L) := by
    rw [(Z (φ i)).shiftStart_eq, hss]
    linarith
  have has : splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1 ≤ (Z (φ i)).T + q.1 := by
    rw [hss]; linarith
  have hsT : (Z (φ i)).T + q.1 ≤ (Z (φ i)).T := by linarith
  have hstart : splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1 ≤ (Z (φ i)).T - (W : ℝ) := by
    rw [hss, hWr]; linarith
  have hr₁ : (Z (φ i)).T - (W : ℝ) ≤ (Z (φ i)).T := by linarith
  have hrt : (Z (φ i)).T - (W : ℝ) ≤ (Z (φ i)).T + q.1 := by rw [hWr]; linarith
  have hte : (Z (φ i)).T + q.1 ≤ splittingEnd (Z (φ i)).T (Z (φ i)).tolerance 1 := by
    rw [hse]; linarith
  -- transport bound at `T + t(x)`, then back to `T - W`
  have hdir := (Z (φ i)).lc1a_dirac_le hL1 h2L (by linarith) hsδ hδ hc₀ _ hq0 has hsT
  have hmono := LimitRow.coordPStar_mono (Z (φ i))
    (D.map i (c.toSpaceTime (c'.symm q.2, ⟨q.1, hqt⟩))) (Z (φ i)).heatKernel hstart hrt hsT
    hstart hr₁ le_rfl hsT
  have hrow : (riemannianWassersteinOne ((Z (φ i)).S.base.metric ((Z (φ i)).T - W))
      (conjugateKernelProbability (Z (φ i)).S.base.metric (Z (φ i)).K
        (Z (φ i)).heatKernel hstart hr₁ le_rfl (Z (φ i)).p)
      (conjugateKernelProbability (Z (φ i)).S.base.metric (Z (φ i)).K
        (Z (φ i)).heatKernel hstart hrt hsT
        (D.map i (c.toSpaceTime (c'.symm q.2, ⟨q.1, hqt⟩))))).toReal ≤ Λ := by
    rw [hΛr]
    exact (hmono.trans hdir).trans (le_max_right _ _)
  exact IsStrongSplittingMap.abs_le_lrcbWindow (Z (φ i)).S (Z (φ i)).isSolutionOn
    (Z (φ i)).heatKernel (Z (φ i)).locallySmooth (Z (φ i)).regularSlab
    (Z (φ i)).window le_rfl hδi (hy _) (Z (φ i)).entropy hinv.le l hstart hr₁ hrt
    hsT hte hrow

end RicciFlow.Bamler.Structure
