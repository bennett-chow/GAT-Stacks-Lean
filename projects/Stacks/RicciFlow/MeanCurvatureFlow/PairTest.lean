/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The closest-pair test in codimension one

Source: Differential Geometry Stacks Project, Mean Curvature Flow, avoidance/directions
(#result).

Let `F : D → E` and `G : D' → E` be `C²` maps with injective differentials at `x` and `y`,
where `dim D = dim D' = m` and `dim E = m + 1`. Suppose the pair `(x, y)` is a local minimum of
`½ |F(x') - G(y')|²` and that the gap vector `Z = F x - G y` is nonzero. Then:

* (first order) both tangent spaces `range dF_x` and `range dG_y` equal the hyperplane `Zᗮ`;
* (second order) `⟨Z, H_F(x) - H_G(y)⟩ ≥ 0`, where `H` is the mean curvature vector
  (a trace, no factor `1/m`) of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`.

Proof. The first variation in the directions `(u, 0)` and `(0, v)` gives `⟨Z, dF u⟩ = 0` and
`⟨Z, dG v⟩ = 0`, so both tangent spaces lie in `Zᗮ`; injectivity and the dimension count
`m = dim Zᗮ` give equality. This is where codimension one is used. Next take an orthonormal
frame `eᵢ` of `Zᗮ` and the matched velocities `dF uᵢ = eᵢ = dG vᵢ`. Along the curve
`h ↦ F(x + h uᵢ) - G(y + h vᵢ)` the first-order terms cancel, so Taylor's formula gives
`Z + (h²/2) (D²F(uᵢ,uᵢ) - D²G(vᵢ,vᵢ)) + o(h²)`, and minimality forces
`⟨Z, D²F(uᵢ,uᵢ) - D²G(vᵢ,vᵢ)⟩ ≥ 0`. Since `Z` is normal, the tangential parts drop out, and
summing over `i` gives `⟨Z, H_F - H_G⟩ ≥ 0`. The one-variable second-order step is proved here
(`inner_nonneg_of_isLittleO`) from the little-o expansion, using only `h → 0⁺`.
-/

namespace RicciFlow.MeanCurvatureFlow.PairTest

open Module Filter Topology Asymptotics
open RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-- Second-order Taylor expansion along short rays: if `F` is `C²` at `x`, there is `r > 0` such
that for every `w` with `‖w‖ < r`,
`F(x + h w) = F x + h dF_x w + (h²/2) D²F(x)(w, w) + o(h²)` as `h → 0⁺`.
`C²` gives differentiability on a ball around `x` and differentiability of `dF` at `x`. -/
theorem exists_taylor_two {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) :
    ∃ r > 0, ∀ w : D, ‖w‖ < r →
      (fun h : ℝ => F (x + h • w) - F x - h • fderiv ℝ F x w -
        (h ^ 2 / 2) • fderiv ℝ (fderiv ℝ F) x w w) =o[𝓝[>] 0] fun h => h ^ 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF.eventually (by simp))
  refine ⟨r, hr, fun w hw => ?_⟩
  have hint : interior (Metric.ball x r) = Metric.ball x r := Metric.isOpen_ball.interior_eq
  have hd : ∀ z ∈ interior (Metric.ball x r), HasFDerivAt F (fderiv ℝ F z) z := by
    intro z hz
    rw [hint] at hz
    exact ((hball z hz).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivWithinAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x)
      (interior (Metric.ball x r)) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h0 : x + (0 : D) ∈ interior (Metric.ball x r) := by
    rw [hint, add_zero]
    exact Metric.mem_ball_self hr
  have h1 : x + (0 : D) + w ∈ interior (Metric.ball x r) := by
    rw [hint, add_zero]
    simpa [dist_eq_norm] using hw
  have := (convex_ball x r).taylor_approx_two_segment hd (Metric.mem_ball_self hr) h2 h0 h1
  simpa only [smul_zero, add_zero, map_zero, zero_apply, sub_zero] using this

/-- The one-variable second-order test. Suppose `γ(h) = Z + (h²/2) W + o(h²)` as `h → 0⁺`
and `|Z| ≤ |γ(h)|` for small `h > 0`. Then `⟨Z, W⟩ ≥ 0`. Indeed
`(|γ(h)|² - |Z|²)/h² = ⟨Z, W⟩ + 2⟨Z, s⟩ + h² |W/2 + s|²` with `s = o(h²)/h² → 0`. -/
theorem inner_nonneg_of_isLittleO {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {Z W : E}
    (hγ : (fun h : ℝ => γ h - Z - (h ^ 2 / 2) • W) =o[𝓝[>] 0] fun h => h ^ 2)
    (hmin : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖Z‖ ^ 2 ≤ ‖γ h‖ ^ 2) : 0 ≤ inner ℝ Z W := by
  set s : ℝ → E := fun h => (h ^ 2)⁻¹ • (γ h - Z - (h ^ 2 / 2) • W) with hs
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝 0) := hγ.tendsto_inv_smul_nhds_zero
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq : Tendsto (fun h => inner ℝ Z W + 2 * inner ℝ Z (s h) +
      h ^ 2 * ‖(1 / 2 : ℝ) • W + s h‖ ^ 2) (𝓝[>] 0)
      (𝓝 (inner ℝ Z W + 2 * inner ℝ Z (0 : E) + 0 ^ 2 * ‖(1 / 2 : ℝ) • W + 0‖ ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.inner hs0))).add
      ((hid.pow 2).mul ((tendsto_const_nhds.add hs0).norm.pow 2))
  simp only [inner_zero_right, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at hq
  refine ge_of_tendsto hq ?_
  filter_upwards [hmin, self_mem_nhdsWithin] with h hh hpos
  have hpos : 0 < h := hpos
  have hh2 : 0 < h ^ 2 := by positivity
  have hγe : γ h = Z + h ^ 2 • ((1 / 2 : ℝ) • W + s h) := by
    simp only [hs, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hh2.ne', one_smul]
    module
  have key : ‖γ h‖ ^ 2 - ‖Z‖ ^ 2 = h ^ 2 * (inner ℝ Z W + 2 * inner ℝ Z (s h) +
      h ^ 2 * ‖(1 / 2 : ℝ) • W + s h‖ ^ 2) := by
    rw [hγe, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, inner_add_right, real_inner_smul_right]
    ring
  have : 0 ≤ h ^ 2 * (inner ℝ Z W + 2 * inner ℝ Z (s h) +
      h ^ 2 * ‖(1 / 2 : ℝ) • W + s h‖ ^ 2) := by
    rw [← key]
    linarith
  exact (mul_nonneg_iff_of_pos_left hh2).mp this

/-- **Closest-pair test in codimension one.** Let `F : D → E`, `G : D' → E` be `C²` at `x`, `y`
with injective differentials, `dim D = dim D' = m`, `dim E = m + 1`, let `(x, y)` be a local
minimum of `½|F(x') - G(y')|²`, and let `Z = F x - G y ≠ 0`. Then both tangent spaces equal
the hyperplane `Zᗮ`, and `⟨Z, H_F(x) - H_G(y)⟩ ≥ 0` for the mean curvature vectors (computed
in any bases `b`, `b'`). The dimension hypothesis is used for the equality of tangent spaces,
which in turn lets one frame `eᵢ` of `Zᗮ` serve both maps with matched velocities. -/
theorem pair_test {D D' E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {F : D → E} {G : D' → E} {x : D}
    {y : D'} (b : Module.Basis (Fin m) ℝ D) (b' : Module.Basis (Fin m) ℝ D')
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G y)
    (hFi : Function.Injective (fderiv ℝ F x)) (hGi : Function.Injective (fderiv ℝ G y))
    (hD : Module.finrank ℝ D = m) (hD' : Module.finrank ℝ D' = m)
    (hE : Module.finrank ℝ E = m + 1)
    (hmin : IsLocalMin (fun p : D × D' => ‖F p.1 - G p.2‖ ^ 2 / 2) (x, y))
    (hZ : F x - G y ≠ 0) :
    tangentSpace F x = (Submodule.span ℝ {F x - G y})ᗮ ∧
      tangentSpace G y = (Submodule.span ℝ {F x - G y})ᗮ ∧
      0 ≤ inner ℝ (F x - G y) (meanCurvatureVector F x b - meanCurvatureVector G y b') := by
  have hmin' : ∀ᶠ p in 𝓝 (x, y), ‖F x - G y‖ ^ 2 ≤ ‖F p.1 - G p.2‖ ^ 2 :=
    Filter.Eventually.mono hmin fun p hp => by simp only at hp; linarith
  set Z := F x - G y with hZdef
  set K := (Submodule.span ℝ {Z})ᗮ with hKdef
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hK : finrank ℝ K = m := by
    have : Fact (finrank ℝ E = m + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton hZ
  -- first variation
  have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hGd := (hG.differentiableAt (by simp)).hasFDerivAt
  have h1 := ((hFd.comp (x, y) hasFDerivAt_fst).sub (hGd.comp (x, y) hasFDerivAt_snd)).norm_sq
  have hzero := (show IsLocalMin (fun p : D × D' => ‖F p.1 - G p.2‖ ^ 2) (x, y) from
    hmin').hasFDerivAt_eq_zero h1
  have hFperp : ∀ u, inner ℝ Z (fderiv ℝ F x u) = 0 := by
    intro u
    have := congrArg (fun L => L (u, 0)) hzero
    simp at this
    rw [hZdef, inner_sub_left]
    linarith
  have hGperp : ∀ v, inner ℝ Z (fderiv ℝ G y v) = 0 := by
    intro v
    have := congrArg (fun L => L (0, v)) hzero
    simp at this
    rw [hZdef, inner_sub_left]
    linarith
  have hTF : tangentSpace F x = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hFperp u)
    · rw [hK, LinearMap.finrank_range_of_inj hFi, hD]
  have hTG : tangentSpace G y = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hGperp v)
    · rw [hK, LinearMap.finrank_range_of_inj hGi, hD']
  refine ⟨hTF, hTG, ?_⟩
  -- one orthonormal frame of `Zᗮ`, pulled back to both domains
  let e : OrthonormalBasis (Fin m) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  have heo : Orthonormal ℝ (fun i => (e i : E)) := e.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let eF : D ≃ₗ[ℝ] K := (LinearEquiv.ofInjective (fderiv ℝ F x : D →ₗ[ℝ] E) hFi).trans
    (LinearEquiv.ofEq _ _ hTF)
  let eG : D' ≃ₗ[ℝ] K := (LinearEquiv.ofInjective (fderiv ℝ G y : D' →ₗ[ℝ] E) hGi).trans
    (LinearEquiv.ofEq _ _ hTG)
  let bF : Module.Basis (Fin m) ℝ D := e.toBasis.map eF.symm
  let bG : Module.Basis (Fin m) ℝ D' := e.toBasis.map eG.symm
  have heF : ∀ z, ((eF z : K) : E) = fderiv ℝ F x z := fun z => by simp [eF]
  have heG : ∀ z, ((eG z : K) : E) = fderiv ℝ G y z := fun z => by simp [eG]
  have hbF : ∀ i, fderiv ℝ F x (bF i) = (e i : E) := by
    intro i
    rw [← heF]
    simp [bF]
  have hbG : ∀ i, fderiv ℝ G y (bG i) = (e i : E) := by
    intro i
    rw [← heG]
    simp [bG]
  have hHF : meanCurvatureVector F x b = ∑ i, secondFundamentalForm F x (bF i) (bF i) := by
    rw [meanCurvatureVector_basis_indep F x b bF]
    exact meanCurvatureVector_eq_sum_of_orthonormal F x bF (by simp only [hbF]; exact heo)
  have hHG : meanCurvatureVector G y b' = ∑ i, secondFundamentalForm G y (bG i) (bG i) := by
    rw [meanCurvatureVector_basis_indep G y b' bG]
    exact meanCurvatureVector_eq_sum_of_orthonormal G y bG (by simp only [hbG]; exact heo)
  -- `Z` is normal, so only the second derivatives matter
  have hsffF : ∀ u, inner ℝ Z (secondFundamentalForm F x u u) =
      inner ℝ Z (fderiv ℝ (fderiv ℝ F) x u u) := by
    intro u
    simp only [secondFundamentalForm, normalPart, inner_sub_right]
    have hmem := hTF.le ((tangentSpace F x).starProjection_apply_mem
      (fderiv ℝ (fderiv ℝ F) x u u))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem, sub_zero]
  have hsffG : ∀ v, inner ℝ Z (secondFundamentalForm G y v v) =
      inner ℝ Z (fderiv ℝ (fderiv ℝ G) y v v) := by
    intro v
    simp only [secondFundamentalForm, normalPart, inner_sub_right]
    have hmem := hTG.le ((tangentSpace G y).starProjection_apply_mem
      (fderiv ℝ (fderiv ℝ G) y v v))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem, sub_zero]
  -- second variation along matched velocities
  obtain ⟨rF, hrF, hTayF⟩ := exists_taylor_two hF
  obtain ⟨rG, hrG, hTayG⟩ := exists_taylor_two hG
  have key : ∀ i, 0 ≤ inner ℝ Z (fderiv ℝ (fderiv ℝ F) x (bF i) (bF i) -
      fderiv ℝ (fderiv ℝ G) y (bG i) (bG i)) := by
    intro i
    have t1 : Tendsto (fun c : ℝ => c • bF i) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id.smul_const (bF i) : Tendsto (fun c : ℝ => c • bF i) (𝓝 0)
        (𝓝 ((0 : ℝ) • bF i)))
    have t2 : Tendsto (fun c : ℝ => c • bG i) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id.smul_const (bG i) : Tendsto (fun c : ℝ => c • bG i) (𝓝 0)
        (𝓝 ((0 : ℝ) • bG i)))
    obtain ⟨c, ⟨hcF, hcG⟩, hc⟩ := (((t1.eventually (Metric.ball_mem_nhds 0 hrF)).and
      (t2.eventually (Metric.ball_mem_nhds 0 hrG))).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
    have hc : (0 : ℝ) < c := hc
    replace hcF : ‖c • bF i‖ < rF := by simpa using hcF
    replace hcG : ‖c • bG i‖ < rG := by simpa using hcG
    have hdw : fderiv ℝ F x (c • bF i) = fderiv ℝ G y (c • bG i) := by
      rw [map_smul, map_smul, hbF, hbG]
    have hγ : (fun h : ℝ => (F (x + h • (c • bF i)) - G (y + h • (c • bG i))) - Z -
        (h ^ 2 / 2) • (fderiv ℝ (fderiv ℝ F) x (c • bF i) (c • bF i) -
          fderiv ℝ (fderiv ℝ G) y (c • bG i) (c • bG i))) =o[𝓝[>] 0] fun h => h ^ 2 :=
      ((hTayF _ hcF).sub (hTayG _ hcG)).congr_left fun h => by
        rw [hdw, hZdef]
        module
    have hcurve : Tendsto (fun h : ℝ => (x + h • (c • bF i), y + h • (c • bG i))) (𝓝 0)
        (𝓝 (x, y)) := by
      have hc0 : Continuous (fun h : ℝ => (x + h • (c • bF i), y + h • (c • bG i))) := by
        fun_prop
      simpa using hc0.tendsto 0
    have hmin2 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖Z‖ ^ 2 ≤ ‖F (x + h • (c • bF i)) - G (y + h • (c • bG i))‖ ^ 2 :=
      (hcurve.eventually hmin').filter_mono nhdsWithin_le_nhds
    have hW := inner_nonneg_of_isLittleO (Z := Z) hγ hmin2
    simp only [map_smul, smul_apply, smul_smul, ← smul_sub,
      real_inner_smul_right] at hW
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hW
  rw [hHF, hHG, inner_sub_right, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ => by
    rw [hsffF, hsffG, ← inner_sub_right]
    exact key i

end RicciFlow.MeanCurvatureFlow.PairTest
