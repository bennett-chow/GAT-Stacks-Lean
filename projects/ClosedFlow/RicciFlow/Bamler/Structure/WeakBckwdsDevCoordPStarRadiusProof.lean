/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowCoordJetOnCompactProof
import RicciFlow.Bamler.Structure.Thm1560RowSlabGaussianProof
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # (P*′), the `P*`-radius of compacta of `ℛ*` along `'` glued maps, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(l.6454) and l.7129 (`Lem_conv_P_star`); Bamler I, arXiv:2008.07093v3,
`Thm_HK_pointwise_Gaussian` (`eq_Gaussian_HK_bound_1`) and Lemma 2.7 (`W₁` monotonicity);
Bamler II, arXiv:2008.09298v2, Theorem 9.31 (the kernel floor `density_lower`).

`weakBckwdsDevCoordPStarRadius` proves the frozen `WeakBckwdsDevCoordPStarRadiusStatement`
(`WeakBckwdsDevRowCoordJetOnCompactProof.lean`) through the kernel floor; the point clause of
Theorem 9.31(c) is not used. For `x` in a compact `S ⊆ ℛ*` and `q = Dg.map m x`, eventually:

* `K(p, T; q, T + t(x)) ≥ c₀` (`Dg.density_lower` at shift `0`), with `t(x) ∈ (-3, -δ]`
  (`coordPStar_time_ceiling`);
* `LimitRow.coordPStar_dirac_le`: at an `H_n`-centre `c` of `ν_{p, T; T + t}`, the width-`9`
  Gaussian bound (`LimitRow.kernel_le_gaussian_at_center`) with the Nash floor
  `𝒩_{p,T}(τ) ≥ -Y - (n/2) log 9` for `τ ≤ 3` (`LimitRow.coordPStar_nash_floor`, from
  `pointedNashEntropy_two_scale`) bounds `d(c, q)`, so
  `d_{W₁}(ν_{p, T; T + t}, δ_q) ≤ d(c, q) + √(H_n τ) ≤ coordPStarBound`;
* `LimitRow.coordPStar_mono`: the `W₁` monotonicity of conjugate kernels carries the bound back
  to the base time `T - 3` of `P*(p, T; Λ, 3, 0)`.

`Λ = coordPStarBound n Y c₀ δ + 1` depends on `S` only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

/-! ## The constants -/

/-- The Nash floor at scales `τ ≤ 3`: `Y + (n/2) log 9`. -/
def coordPStarNash (n : ℕ) (Y : ℝ) : ℝ := Y + (n : ℝ) / 2 * Real.log 9

/-- The Gaussian prefactor at the time floor `δ`: `C(n) δ^{-n/2} e^{Y + (n/2) log 9}`. -/
def coordPStarPrefactor (n : ℕ) (Y δ : ℝ) : ℝ :=
  gaussianKernelBound n (-(n : ℝ) / 2) 1 * δ ^ (-((n : ℝ) / 2)) * Real.exp (coordPStarNash n Y)

/-- The transport radius: `√(27 max(0, -log(c₀ / P))) + √(3 H_n)`. -/
def coordPStarBound (n : ℕ) (Y c₀ δ : ℝ) : ℝ :=
  Real.sqrt (27 * max 0 (-Real.log (c₀ / coordPStarPrefactor n Y δ))) + Real.sqrt (3 * Hn n)

/-- **A time ceiling below `0` on a compact set of negative times.** -/
theorem coordPStar_time_ceiling {I : Set ℝ} (F : Bamler.MetricFlow.{u} I)
    (S : Set F.SpaceTime) (hS : IsCompact S) (hSt : ∀ x ∈ S, (x.time : ℝ) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, (x.time : ℝ) ≤ -δ := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, by simp [hE]⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne F.continuous_time.continuousOn
    refine ⟨-(x₀.time : ℝ), by linarith [hSt x₀ hx₀], fun x hx => ?_⟩
    have h3 : (x.time : ℝ) ≤ x₀.time := isMaxOn_iff.1 hmax x hx
    linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Row estimates -/

namespace LimitRow

variable {Y : ℝ}

/-- **The Nash floor of a limit row at scales `τ ≤ 3`**, once the row starts `6` before the
pole: `𝒩_{p,T}(τ) ≥ 𝒩_{p,T}(3) ≥ 𝒩_{p,T}(1) - (n/2) log 9 ≥ -Y - (n/2) log 9`
(`pointedNashEntropy_two_scale`, with `R ≥ -n/2` at `T - 3` by the maximum principle). -/
theorem coordPStar_nash_floor [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    (h6 : Z.shiftStart ≤ -6) {τ : ℝ} (hτ : 0 < τ) (hτ3 : τ ≤ 3) :
    -coordPStarNash (Module.finrank ℝ E) Y ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - τ) Z.T Z.p := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hss := Z.shiftStart_eq
  have hstart : splittingStart Z.T Z.tolerance 1 < Z.T - 3 := by linarith
  have hR : ∀ y, -(Module.finrank ℝ E : ℝ) / 2 ≤ Z.S.scalar (Z.T - 3) y := by
    intro y
    have : Nonempty Z.M := ⟨y⟩
    have h := scalar_lower_bound_from_earlier_slice Z.S Z.isSolutionOn hstart
      ((Icc_subset_Icc_right (by linarith)).trans Z.window)
      ((Ioo_subset_Ioo_right (by linarith)).trans Z.regularSlab) y
    refine le_trans ?_ h.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn'.le (by norm_num) (by linarith)
  have h1 := pointedNashEntropy_two_scale Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
    Z.regularSlab Z.window hn one_pos (by norm_num : (1 : ℝ) ≤ 3) (by linarith) Z.p hR
  have h2 := pointedNashEntropy_two_scale Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
    Z.regularSlab Z.window hn hτ hτ3 (by linarith) Z.p hR
  have hQ : (3 : ℝ) / 1 * (1 - 2 * (-(Module.finrank ℝ E : ℝ) / 2) /
      (Module.finrank ℝ E : ℝ) * (3 - 1)) = 9 := by
    field_simp
    ring
  have h1' : pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log 9 ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 3) Z.T Z.p := by
    have h := h1.2.1
    rw [hQ] at h
    exact h
  have h2' : pointedNashEntropy Z.S.base.metric Z.K (Z.T - 3) Z.T Z.p ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - τ) Z.T Z.p := h2.2.2
  have hent := Z.entropy
  unfold coordPStarNash
  linarith

/-- **`W₁` monotonicity back to a base time `r`.** For `r ≤ u ≤ T` in the row slab, the
distance at time `r` between `ν_{p, T}` and `ν_{q, u}` (any certificate of the row kernel) is
at most `d_{W₁}(ν_{p, T; u}, δ_q)` at time `u` (Bamler I, Lemma 2.7, with `ν_{q, u; u} = δ_q`). -/
theorem coordPStar_mono [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y) (q : Z.M)
    {a b r u : ℝ} (hK : IsEvolvingHeatKernel Z.S.base.metric a b Z.K)
    (hσ : splittingStart Z.T Z.tolerance 1 ≤ r) (hru : r ≤ u) (huT : u ≤ Z.T)
    (har : a ≤ r) (hrT : r ≤ Z.T) (hTb : Z.T ≤ b) (hub : u ≤ b) :
    (riemannianWassersteinOne (Z.S.base.metric r)
      (conjugateKernelProbability Z.S.base.metric Z.K hK har hrT hTb Z.p)
      (conjugateKernelProbability Z.S.base.metric Z.K hK har hru hub q)).toReal ≤
    (riemannianWassersteinOne (Z.S.base.metric u)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel (hσ.trans hru) huT le_rfl Z.p)
      (Measure.dirac q).toProbabilityMeasure).toReal := by
  have e1 : conjugateKernelProbability Z.S.base.metric Z.K hK har hrT hTb Z.p =
      conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσ hrT le_rfl Z.p := rfl
  have e2 : conjugateKernelProbability Z.S.base.metric Z.K hK har hru hub q =
      conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσ hru huT q := rfl
  have hmono : (riemannianWassersteinOne (Z.S.base.metric r)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσ hru huT q)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hσ hrT le_rfl Z.p)).toReal ≤
      (riemannianWassersteinOne (Z.S.base.metric u)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel (hσ.trans hru) le_rfl huT q)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel (hσ.trans hru) huT le_rfl
        Z.p)).toReal :=
    Z.heatKernel.conjugateKernelDistance_mono Z.locallySmooth hσ hru le_rfl huT huT le_rfl
      (fun w hw => Z.slab_superRicci w ⟨hσ.trans_lt hw.1, hw.2.trans_le huT⟩) q Z.p
  rw [conjugateKernelProbability_self] at hmono
  rw [e1, e2, riemannianWassersteinOne_comm (Z.S.base.metric r),
    riemannianWassersteinOne_comm (Z.S.base.metric u)]
  exact hmono

/-- **The kernel floor bounds the transport distance to the point mass.** If the row starts
`6` before the pole, `-3 < s ≤ -δ < 0` and `K(p, T; q, T + s) ≥ c₀ > 0`, then
`d_{W₁}(ν_{p, T; T + s}, δ_q) ≤ coordPStarBound n Y c₀ δ`. Route: an `H_n`-centre `c`, the
width-`9` Gaussian bound with the Nash floor gives `d(c, q)² ≤ 27 max(0, -log(c₀ / P))`, and
`d_{W₁}(ν, δ_q) ≤ d_{W₁}(ν, δ_c) + d(c, q) ≤ √(H_n τ) + d(c, q)`. -/
theorem coordPStar_dirac_le [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    (h6 : Z.shiftStart ≤ -6) {s δ c₀ : ℝ} (hs3 : -3 < s) (hsδ : s ≤ -δ) (hδ : 0 < δ)
    (hc₀ : 0 < c₀) (q : Z.M) (hq : c₀ ≤ Z.K Z.p Z.T q (Z.T + s))
    (has : splittingStart Z.T Z.tolerance 1 ≤ Z.T + s) (hsT : Z.T + s ≤ Z.T) :
    (riemannianWassersteinOne (Z.S.base.metric (Z.T + s))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel has hsT le_rfl Z.p)
      (Measure.dirac q).toProbabilityMeasure).toReal ≤
      coordPStarBound (Module.finrank ℝ E) Y c₀ δ := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hss := Z.shiftStart_lt
  have hhalf : Z.shiftStart / 2 ≤ s := by linarith
  have hs0 : s < 0 := by linarith
  have hτ : 0 < -s := by linarith
  have hτ3 : -s ≤ 3 := by linarith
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
      Real.sqrt (3 * Hn (Module.finrank ℝ E)) := by
    apply Real.sqrt_le_sqrt
    have e : Z.T - (Z.T + s) = -s := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hτ3 hHn.le
    linarith
  -- the Gaussian upper bound at the centre
  have hc0 : IsHnCenter Z.S.base.metric Z.K Z.p (Z.T + 0) (Z.T + s) c := by
    rw [add_zero]
    exact hc
  have hG := Z.kernel_le_gaussian_at_center hhalf hs0 le_rfl Z.p c q hc0
  rw [add_zero, zero_sub] at hG
  -- the Nash floor
  have hN := Z.coordPStar_nash_floor h6 hτ hτ3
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
      Real.exp (coordPStarNash (Module.finrank ℝ E) Y) := Real.exp_le_exp.2 (by linarith)
  have hPpos : 0 < coordPStarPrefactor (Module.finrank ℝ E) Y δ := by
    unfold coordPStarPrefactor
    have := Real.rpow_pos_of_pos hδ (-((Module.finrank ℝ E : ℝ) / 2))
    positivity
  have hA : gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
      (-s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
      Real.exp (-pointedNashEntropy Z.S.base.metric Z.K (Z.T + s) Z.T Z.p) ≤
      coordPStarPrefactor (Module.finrank ℝ E) Y δ := by
    unfold coordPStarPrefactor
    refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hGpos.le) hexpN (Real.exp_pos _).le ?_
    exact mul_nonneg hGpos.le (Real.rpow_nonneg hδ.le _)
  -- the distance from the centre
  set d := (riemannianEDistOf (Z.S.base.metric (Z.T + s)) c q).toReal with hd_def
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hc₁ : c₀ ≤ coordPStarPrefactor (Module.finrank ℝ E) Y δ *
      Real.exp (-(d ^ 2 / (9 * -s))) :=
    hq.trans (hG.trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le))
  have hκ : 0 < c₀ / coordPStarPrefactor (Module.finrank ℝ E) Y δ := div_pos hc₀ hPpos
  have hκE : c₀ / coordPStarPrefactor (Module.finrank ℝ E) Y δ ≤
      Real.exp (-(d ^ 2 / (9 * -s))) := by
    rw [div_le_iff₀ hPpos]
    linarith [hc₁]
  have hlog := (Real.log_le_iff_le_exp hκ).2 hκE
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ,
      Lg = max 0 (-Real.log (c₀ / coordPStarPrefactor (Module.finrank ℝ E) Y δ)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ Lg := by rw [hLg]; exact le_max_left _ _
  have hdL : d ^ 2 / (9 * -s) ≤ Lg := by
    rw [hLg]
    exact (by linarith : d ^ 2 / (9 * -s) ≤
      -Real.log (c₀ / coordPStarPrefactor (Module.finrank ℝ E) Y δ)).trans (le_max_right _ _)
  have h9 : 0 < 9 * -s := by linarith
  rw [div_le_iff₀ h9] at hdL
  have hd2 : d ^ 2 ≤ 27 * Lg := by
    have := mul_le_mul_of_nonneg_left hτ3 hL0
    nlinarith
  have hdsq : d ≤ Real.sqrt (27 * Lg) := by
    have := Real.abs_le_sqrt hd2
    rwa [abs_of_nonneg hd0] at this
  unfold coordPStarBound
  rw [← hLg]
  linarith

end LimitRow

/-! ## The radius -/

/-- **(P*′) `WeakBckwdsDevCoordPStarRadiusStatement`, proved** (through the kernel floor; no
point clause). -/
theorem weakBckwdsDevCoordPStarRadius : WeakBckwdsDevCoordPStarRadiusStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hM hSet hI hIn hcompat Dg S hSc
    hSsub
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have h6 : ∀ᶠ m in atTop, (weakBckwdsDevSlabRows h L hξ hD (φ m)).shiftStart ≤ -6 :=
    ((LimitRow.shiftStart_tendsto_atBot _ htol).comp hlim.1.tendsto_atTop).eventually_le_atBot
      (-6)
  have hstart : ∀ k, splittingStart (weakBckwdsDevSlabRows h L hξ hD k).T
      (weakBckwdsDevSlabRows h L hξ hD k).tolerance 1 = (X (L.subsequence (ξ k))).kernelStart := by
    intro k
    change splittingStart (X _).time ((X _).time - (X _).kernelStart)⁻¹ 1 = _
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    exact sub_sub_cancel _ _
  have e3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  obtain ⟨δ, hδ, hSδ⟩ := coordPStar_time_ceiling R.flow S hSc fun x hx => by
    obtain ⟨hsw, -⟩ := hSsub hx
    exact hsw.2
  obtain ⟨η, hη, c₀, hc₀, hfloor⟩ := Dg.density_lower S hSc hSsub
  refine ⟨(coordPStarBound (Module.finrank ℝ E) Y c₀ δ + 1).toNNReal, ?_⟩
  filter_upwards [hfloor, h6] with m hm h6m x hx
  obtain ⟨hsw, -⟩ := hSsub hx
  have hq := hm 0 ⟨by linarith, hη.le⟩ x hx
  rw [add_zero] at hq
  have hss := (weakBckwdsDevSlabRows h L hξ hD (φ m)).shiftStart_eq
  have hT : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T = (X (L.subsequence (ξ (φ m)))).time :=
    rfl
  have hσ : splittingStart (weakBckwdsDevSlabRows h L hξ hD (φ m)).T
      (weakBckwdsDevSlabRows h L hξ hD (φ m)).tolerance 1 ≤
      (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) := by
    rw [e3]
    linarith
  have hk : (X (L.subsequence (ξ (φ m)))).kernelStart ≤
      (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) := by
    rw [← hstart (φ m)]
    exact hσ
  have hy : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
      (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) := by
    rw [e3, hT]
    linarith [hsw.1]
  have hyb : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time := by
    rw [hT]
    linarith [hsw.2]
  have hu : (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time + ((0 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_zero, add_zero]
    exact hyb
  have h3 : (X (L.subsequence (ξ (φ m)))).time - ((3 : ℝ≥0) : ℝ) ≤
      (X (L.subsequence (ξ (φ m)))).time := sub_le_self _ (3 : ℝ≥0).coe_nonneg
  refine ⟨hk, le_rfl, hy, hyb, hu, ?_⟩
  have hmono := LimitRow.coordPStar_mono (weakBckwdsDevSlabRows h L hξ hD (φ m)) (Dg.map m x)
    (X (L.subsequence (ξ (φ m)))).isKernel hσ hy hyb hk h3 le_rfl hyb
  have hdir := LimitRow.coordPStar_dirac_le (weakBckwdsDevSlabRows h L hξ hD (φ m)) h6m
    hsw.1 (hSδ x hx) hδ hc₀ (Dg.map m x) hq (hσ.trans hy) hyb
  refine (hmono.trans hdir).trans_lt ?_
  have := Real.le_coe_toNNReal (coordPStarBound (Module.finrank ℝ E) Y c₀ δ + 1)
  linarith

end RicciFlow.Bamler.Structure
