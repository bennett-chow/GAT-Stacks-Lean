/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound

/-! # The actual metric trace in the Euclidean angular plane

Normal transport identifies the Cartesian angular hyperplane with the tangent space
of the true potential level. A genuine metric-orthonormal frame gives a positive
weighted vanishing trace after Euclidean normalization.
-/

noncomputable section
open Set Filter Topology Manifold Module Submodule
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature BryantComparison
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Tangential Ricci trace divided by the dimension of the level. -/
def levelRicciMean (x : E) : ℝ :=
  (metricScalarAt g (C.chart x) - ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x))/3

/-- The pullback in Cartesian slots of Ricci minus the mean tangential trace times the metric. -/
def shearForm (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let L : E →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  (ricciTensor g (C.chart x)).bilinearComp L L - C.levelRicciMean x • C.gram x

theorem shearForm_eq (x u v : E) :
    C.shearForm x u v = C.tangentialShear x
      (mfderiv I₄ I₄ C.chart x u) (mfderiv I₄ I₄ C.chart x v) := rfl

theorem shearForm_symm (x u v : E) : C.shearForm x u v = C.shearForm x v u := by
  let L : E →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  let p := C.chart x
  change ricciTensor g p (L u) (L v) - C.levelRicciMean x * g.inner p (L u) (L v) = _
  rw [ricciTensor_symm g p (L u) (L v), g.symm p (L u) (L v)]
  rfl

/-- In a normalized steady soliton the scalar gradient evaluated in the radial
direction is minus twice the Ricci curvature of the unit level normal. -/
theorem radial_fderiv_scalar (hsol : PositiveSolitonChart g f) {x : E}
    (hx : x ∈ C.chart.source) (hR : metricScalarAt g (C.chart x) < 1) :
    fderiv ℝ (fun y => metricScalarAt g (C.chart y)) x (radialDirection x) =
      -2 * ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x) := by
  let θ := radialDirection x
  have hs := (C.source_iff x).mp hx
  have hθ := norm_radialDirection (C.start_pos.trans hs)
  have he := norm_smul_radialDirection (C.start_pos.trans hs)
  have hA := C.hasDerivAt_scalar_ray hsol hs hθ (he.symm ▸ hR)
  have hsm := ((metricScalar_smooth g).comp_contMDiffOn C.chart.contMDiffOn).contDiffOn
  have hd := ((hsm.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by simp))
  have hθ' : HasDerivAt (fun s : ℝ => s • θ) θ ‖x‖ := by
    simpa using (hasDerivAt_id ‖x‖).smul_const θ
  have h := (hd.hasFDerivAt.comp_hasDerivAt_of_eq ‖x‖ hθ' he.symm).unique hA
  rwa [he] at h

/-- The mean coefficient needs only a weak polynomial bound, obtained from the actual
scalar and its first Cartesian derivative. -/
theorem levelRicciMean_polynomial (hsol : PositiveSolitonChart g f)
    (hs : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x)))
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0)) :
    ∃ m : ℕ, ∀ᶠ x in ∞₄, |C.levelRicciMean x| ≤ ‖x‖ ^ m := by
  obtain ⟨m, hm⟩ := hs 1
  refine ⟨m, ?_⟩
  filter_upwards [hm, tendsto_comap.eventually (eventually_gt_atTop C.start),
    hR.eventually (gt_mem_nhds zero_lt_one)] with x hx hxS hxR
  have hxs := (C.source_iff x).mpr hxS
  let F := fun x => metricScalarAt g (C.chart x)
  let N := ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x)
  have hc : |F x| ≤ ‖x‖ ^ m := by
    simpa only [F, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hx 0 (by decide)
  have hd : ‖fderiv ℝ F x‖ ≤ ‖x‖ ^ m := by simpa only [norm_iteratedFDeriv_one] using hx 1 le_rfl
  have he : fderiv ℝ F x (radialDirection x) = -2 * N := C.radial_fderiv_scalar hsol hxs hxR
  have hk := (fderiv ℝ F x).le_opNorm (radialDirection x)
  rw [norm_radialDirection (C.start_pos.trans hxS), mul_one, he, norm_mul] at hk
  norm_num at hk
  change |(F x - N) / 3| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
  linarith only [abs_sub (F x) N, hc, hk, hd, abs_nonneg N]

/-- Positive weighted vanishing trace of the pulled-back shear in Euclidean-unit
angular directions. The weights are determined by a true orthonormal frame. -/
theorem shearForm_weighted_trace (hsol : PositiveSolitonChart g f) {x : E}
    (hx : x ∈ C.chart.source) (hR : metricScalarAt g (C.chart x) < 1) :
    ∃ (e : Fin 3 → (ℝ ∙ x)ᗮ) (w : Fin 3 → ℝ), (∀ i, ‖e i‖ = 1) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i * C.shearForm x (e i) (e i) = 0 := by
  let p := C.chart x
  let L := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).mfderivToContinuousLinearEquiv (by simp)
  have hn : g.inner p (gradFun g f p) (gradFun g f p) = 1 - metricScalarAt g p := by
    linarith only [hsol.hamilton p]
  have hX₀ : gradFun g f p ≠ 0 := by
    intro h
    rw [h, map_zero] at hn
    linarith
  obtain ⟨q, b, hq, hq₂, hb, hX⟩ := exists_gradient_frame p hX₀
  rw [hn] at hq₂
  have hν : C.normalVector x = b 0 := by
    rw [normalVector, ← hq₂, Real.sqrt_sq hq.le, hX, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  let z (i : Fin 3) : E := L.symm (b i.succ)
  have hz (i : Fin 3) : mfderiv I₄ I₄ C.chart x (z i) = b i.succ := L.apply_symm_apply _
  have hz₀ (i : Fin 3) : z i ≠ 0 := fun he => b.ne_zero i.succ (by
    have hr := congrArg L he
    change L (L.symm (b i.succ)) = L 0 at hr
    simpa only [L.apply_symm_apply, map_zero] using hr)
  have hzT (i : Fin 3) : ⟪x, z i⟫_ℝ = 0 := by
    have h := C.gradient_chart hx (z i)
    rw [hz, hX, map_smul, smul_apply, smul_eq_mul, hb 0 i.succ,
      ite_eq_right_iff.mpr (fun h => ((Fin.succ_ne_zero i) h.symm).elim), mul_zero,
      real_inner_smul_left] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (C.start_pos.trans ((C.source_iff x).mp hx)).ne')
  let e (i : Fin 3) : (ℝ ∙ x)ᗮ := ⟨‖z i‖⁻¹ • z i,
    mem_orthogonal_singleton_iff_inner_right.mpr (by simp [real_inner_smul_right, hzT])⟩
  refine ⟨e, fun i => ‖z i‖ ^ 2, fun i => ?_, fun i => sq_pos_of_pos (norm_pos_iff.mpr (hz₀ i)), ?_⟩
  · change ‖‖z i‖⁻¹ • z i‖ = 1
    simp [norm_smul, norm_ne_zero_iff.mpr (hz₀ i)]
  have hentry (i : Fin 3) : ‖z i‖ ^ 2 * C.shearForm x (e i) (e i) =
      ricciTensor g p (b i.succ) (b i.succ) - C.levelRicciMean x := by
    change ‖z i‖ ^ 2 * C.shearForm x (‖z i‖⁻¹ • z i) (‖z i‖⁻¹ • z i) = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hscale : ‖z i‖ ^ 2 * (‖z i‖⁻¹ * (‖z i‖⁻¹ * C.shearForm x (z i) (z i))) =
        C.shearForm x (z i) (z i) := by field_simp [norm_ne_zero_iff.mpr (hz₀ i)]
    rw [hscale, C.shearForm_eq, hz]
    change ricciTensor g p _ _ - C.levelRicciMean x * g.inner p _ _ = _
    rw [hb i.succ i.succ]
    simp
  simp_rw [hentry]
  have ht := ricciMatrix_trace g p b hb
  change (∑ i : Fin 4, ricciTensor g p (b i) (b i)) = metricScalarAt g p at ht
  rw [Fin.sum_univ_succ] at ht
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold levelRicciMean
  rw [hν]
  linarith

/-- Differences between orthogonal Euclidean-unit tangential diagonals bound all test slots
of the shear. The factor two comes from connecting a pair by a common perpendicular. -/
theorem shearForm_bound_of_orthogonal_diagonal (hsol : PositiveSolitonChart g f) {x : E}
    (hx : x ∈ C.chart.source) (hR : metricScalarAt g (C.chart x) < 1) {d : ℝ}
    (hd : ∀ u v : E, ⟪x, u⟫_ℝ = 0 → ⟪x, v⟫_ℝ = 0 → ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      |C.shearForm x v v - C.shearForm x u u| ≤ d)
    (z w : E) (hz : ⟪x, z⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0) :
    |C.shearForm x z w| ≤ (2 * d) * ‖z‖ * ‖w‖ := by
  let T := (ℝ ∙ x)ᗮ
  let S := (C.shearForm x).toLinearMap₁₂.compl₁₂ T.subtype T.subtype
  have hdim : 3 ≤ finrank ℝ T := by
    have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (norm_pos_iff.mp (C.start_pos.trans ((C.source_iff x).mp hx)))] at h
    have h4 : finrank ℝ E = 4 := by simp [Euc]
    rw [h4] at h
    change 1 + finrank ℝ T = 4 at h
    omega
  obtain ⟨e, wt, he, hω, htr⟩ := C.shearForm_weighted_trace hsol hx hR
  have hfix (u v : T) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
      |S (planeGenerator u v u) v + S u (planeGenerator u v v)| ≤ d := by
    have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hu' : planeGenerator u v u = v := by
      simp [planeGenerator_apply, hu, hvu]
    have hv' : planeGenerator u v v = -u := by
      simp [planeGenerator_apply, hv, huv]
    rw [hu', hv', map_neg, ← sub_eq_add_neg]
    exact hd _ _ (mem_orthogonal_singleton_iff_inner_right.mp u.2)
      (mem_orthogonal_singleton_iff_inner_right.mp v.2) hu hv huv
  exact bilinear_bound_of_infinitesimal_isotropy hdim S (fun u v => C.shearForm_symm x u v)
    e wt he hω htr hfix ⟨z, mem_orthogonal_singleton_iff_inner_right.mpr hz⟩
    ⟨w, mem_orthogonal_singleton_iff_inner_right.mpr hw⟩

end BryantBlueprint.NormalEndChart
