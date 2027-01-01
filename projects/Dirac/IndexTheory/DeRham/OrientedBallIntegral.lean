import IndexTheory.DeRham.OrientedBallDiffeomorph
import IndexTheory.Integration.ModelTopFormIntegral
import IndexTheory.Integration.TopFormOpenRestriction

/-! # Integration in an oriented ball parametrization -/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open Set TopologicalSpace MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.DeRham

/-- A top form supported in the test simplex integrates there
to its coordinate integral. -/
theorem integralSimplex_tau_of_support (n : ℕ)
    (α : DifferentialForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n)
    (hsupp : ∀ y, α y ≠ 0 → (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1) :
    integralSimplex α (tauSimplex n) = ∫ y, α y (stdBasis n) := by
  let φ : (Fin n → ℝ) → ℝ := fun y => α y (stdBasis n)
  have hφ : ContDiff ℝ ∞ φ :=
    (ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ (stdBasis n)).contDiff.comp
      (contDiff_modelSpaceForm α)
  have hα : α = bumpForm n φ hφ := by
    apply ContMDiffSection.ext
    intro y
    have hb : (stdBasis n : Fin n → Fin n → ℝ) = ⇑(Pi.basisFun ℝ (Fin n)) := by
      funext i
      rw [Pi.basisFun_apply]
      rfl
    ext v
    have h := congrArg (fun F : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ => F v)
      ((α y).toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)))
    change α y v = φ y * (Pi.basisFun ℝ (Fin n)).det v
    change α y v = α y (Pi.basisFun ℝ (Fin n)) * (Pi.basisFun ℝ (Fin n)).det v at h
    simpa only [φ, hb] using h
  calc integralSimplex α (tauSimplex n) = integralSimplex (bumpForm n φ hφ) (tauSimplex n) :=
        congrArg (fun form => integralSimplex form (tauSimplex n)) hα
    _ = ∫ y, φ y := integralSimplex_bumpForm_tau n φ hφ
      (fun y hy => hsupp y (fun hzero => hy (by
        change α y (stdBasis n) = 0
        rw [hzero]
        rfl)))

namespace OrientedBallParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

private theorem closedBall_subset_domain {r : ℝ} (hr : r ≤ 1) :
    Metric.closedBall (0 : Fin (m + 1) → ℝ) r ⊆ ψ.domain :=
  (Metric.closedBall_subset_closedBall hr).trans ψ.closedBall_subset

private def pulledForm (η : DifferentialForm I M (m + 1)) :
    DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) ψ.domainOpens (m + 1) :=
  pullback (fun x : ψ.domainOpens => ψ.toFun x)
    (ψ.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.property)) η

private theorem pulledForm_apply (η : DifferentialForm I M (m + 1))
    (x : ψ.domainOpens) : ψ.pulledForm η x = pullbackModel η ψ.toFun x := by
  rw [pulledForm, pullback_apply, mfderiv_restrict_open]
  rfl

private theorem pullbackModel_eq_zero_of_not_mem_ball
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ ψ.domain) (hxr : x ∉ Metric.ball 0 r) :
    pullbackModel η ψ.toFun x = 0 := by
  have hzero : η (ψ.toFun x) = 0 := by
    apply eq_zero_of_not_mem_formTSupport
    intro h
    obtain ⟨y, hy, heq⟩ := hsupp h
    have hyD := ψ.closedBall_subset_domain hr (Metric.ball_subset_closedBall hy)
    exact hxr ((ψ.injOn hyD hx heq) ▸ hy)
  unfold pullbackModel
  rw [hzero]
  ext v
  rfl

private theorem extend_pulledForm_eq_zero
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r)
    {x : Fin (m + 1) → ℝ} (hx : x ∉ Metric.closedBall 0 r) :
    extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η) x = 0 := by
  by_cases hxD : x ∈ ψ.domain
  · rw [extendByZero_of_mem _ _ hxD, ψ.pulledForm_apply]
    exact ψ.pullbackModel_eq_zero_of_not_mem_ball hr η hsupp hxD
      (fun h => hx (Metric.ball_subset_closedBall h))
  · exact dite_eq_right hxD

private theorem contDiff_extend_pulledForm
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    ContDiff ℝ ∞ (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ ψ.domain
  · exact (contDiffOn_extendByZero_modelSpace ψ.domainOpens (ψ.pulledForm η)).contDiffAt
      (ψ.isOpen_domain.mem_nhds hx)
  · have hxK : x ∉ Metric.closedBall (0 : Fin (m + 1) → ℝ) r :=
      fun h => hx (ψ.closedBall_subset_domain hr h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxK] with y hy
    exact ψ.extend_pulledForm_eq_zero hr η hsupp hy

variable [Nontrivial E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private theorem integralTopForm_eq_integral_extend_pulledForm
    (g : SmoothRiemannianMetric I M) {r : ℝ} (hr : r ≤ 1)
    (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralTopForm g o η =
      ∫ x, extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η) x (stdBasis (m + 1)) := by
  let U := ψ.domainOpens
  let V := ψ.imageOpens
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Fin (m + 1) → ℝ) U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let q := Diffeomorph.pullbackMetricCross euclideanMetric e.toDiffeomorph
  let oP := ManifoldOrientation.modelSpace (Pi.basisFun ℝ (Fin (m + 1))).orientation (by simp)
  let A := extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η)
  let δ := DifferentialForm.ofContDiff A (ψ.contDiff_extend_pulledForm hr η hsupp)
  have hδ : pullback (Subtype.val : U → (Fin (m + 1) → ℝ)) contMDiff_subtype_val δ =
      ψ.pulledForm η := by
    apply ContMDiffSection.ext
    intro x
    rw [pullback_subtype_val_apply]
    exact extendByZero_val _ _ x
  have hβ : pullback ψ.diffeomorph ψ.diffeomorph.contMDiff
      (pullback (Subtype.val : V → M) contMDiff_subtype_val η) = ψ.pulledForm η := by
    rw [← pullback_comp]
    rfl
  have hchange := integralTopForm_pullback (q.restrictOpen U) (g.restrictOpen V)
    ψ.diffeomorph (oP.restrictOpen U) (o.restrictOpen V)
    ψ.diffeomorph_preservesOrientation
    (pullback (Subtype.val : V → M) contMDiff_subtype_val η)
  rw [hβ, integralTopForm_restrictOpen] at hchange
  have hηon : integralTopFormOn g o η V = integralTopForm g o η := by
    unfold integralTopFormOn integralTopForm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply topFormDensity_eq_of_eq_smul
    rw [zero_smul]
    apply eq_zero_of_not_mem_formTSupport
    intro h
    obtain ⟨y, hy, rfl⟩ := hsupp h
    exact hx ⟨y, ψ.closedBall_subset_domain hr (Metric.ball_subset_closedBall hy), rfl⟩
  have hδon : integralTopFormOn q oP δ U = integralTopForm q oP δ := by
    unfold integralTopFormOn integralTopForm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply topFormDensity_eq_of_eq_smul
    rw [zero_smul]
    exact dite_eq_right hx
  have heq := integralTopForm_restrictOpen q oP U δ
  rw [hδ, hδon] at heq
  rw [hηon, heq] at hchange
  rw [← hchange, integralTopForm_pi]
  have hb : ⇑(Pi.basisFun ℝ (Fin (m + 1))) = stdBasis (m + 1) := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  rw [hb]
  rfl

omit [Nontrivial E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem integralSimplex_eq_integralSimplex_extend_pulledForm
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralSimplex η ψ.simplex =
      integralSimplex (DifferentialForm.ofContDiff
        (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η))
        (ψ.contDiff_extend_pulledForm hr η hsupp)) (tauSimplex (m + 1)) := by
  let δ := DifferentialForm.ofContDiff
    (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.pulledForm η))
    (ψ.contDiff_extend_pulledForm hr η hsupp)
  calc integralSimplex η ψ.simplex = integralStd (pullbackModel η (ψ.toFun ∘ tauMap (m + 1))) :=
        (integralStd_pullbackModel_eq_integralSimplex η ψ.simplex (fun _ => rfl)).symm
    _ = integralStd (pullbackModel δ (tauMap (m + 1))) := by
      apply integralStd_congr
      intro x hx
      rw [pullbackModel_comp_of_mdifferentiableAt η
        ((ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds (ψ.tauMap_mem x hx))).mdifferentiableAt
          (by simp)) ((contDiff_tauMap (m + 1)).differentiable (by simp) x)]
      change _ = (δ (tauMap (m + 1) x)).compContinuousLinearMap
        (mfderiv _ _ (tauMap (m + 1)) x)
      rw [mfderiv_eq_fderiv]
      change _ = (extendByZero _ (ψ.pulledForm η) (tauMap (m + 1) x)).compContinuousLinearMap _
      rw [extendByZero_of_mem _ _ (ψ.tauMap_mem x hx), ψ.pulledForm_apply]
      rfl
    _ = integralSimplex δ (tauSimplex (m + 1)) :=
        integralStd_pullbackModel_eq_integralSimplex δ (tauSimplex (m + 1)) (fun _ => rfl)

/-- A top form supported in a sufficiently small oriented ball has the same
integral over the manifold and over the associated oriented test simplex. -/
theorem integralTopForm_eq_integralSimplex
    (g : SmoothRiemannianMetric I M) {r : ℝ} (hr : r ≤ 1 / ((m : ℝ) + 1))
    (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralTopForm g o η = integralSimplex η ψ.simplex := by
  have hr1 : r ≤ 1 := hr.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [ψ.integralTopForm_eq_integral_extend_pulledForm g hr1 η hsupp,
    ψ.integralSimplex_eq_integralSimplex_extend_pulledForm hr1 η hsupp]
  symm
  apply integralSimplex_tau_of_support
  intro y hy
  have hyn : ‖y‖ ≤ r := by
    by_contra h
    exact hy (ψ.extend_pulledForm_eq_zero hr1 η hsupp
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using h))
  constructor
  · intro i
    have h := (norm_le_pi_norm y i).trans (hyn.trans hr1)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  · calc ∑ i, y i ≤ ∑ _i : Fin (m + 1), r := Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans ((norm_le_pi_norm y i).trans hyn)
      _ = ((m : ℝ) + 1) * r := by simp
      _ ≤ 1 := by
        have hm : 0 < (m : ℝ) + 1 := by positivity
        simpa only [mul_comm] using (le_div_iff₀ hm).mp hr

end OrientedBallParam
end IndexTheory.DeRham
