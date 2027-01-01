import IndexTheory.Analysis.JointCoefficientCentreAgreement
import IndexTheory.Analysis.JointRadialHeatCoefficientResidual
import IndexTheory.Analysis.JointRadialColumnExpansion
import IndexTheory.Analysis.TwoFormHeatColumnExpansion3

/-!
# Centre-uniform column expansion of the two-form heat kernel in dimension three

Near every point there is a neighbourhood and one constant bounding the radial heat coefficients
and the remainder `|K_t(p, p) b - (4πt)^{-3/2} Σ_{j ≤ 6} t^j U_j b(p)| ≤ A t` for all centres `p` in
the neighbourhood, all bounded fibre vectors `b` and `0 < t ≤ 1`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section PortBranchGaussianBanachApproximation
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology
namespace Analysis

/-- Off-diagonal Gaussian decay for Banach-valued integrands: if the energy is
bounded below by a positive constant wherever the weight is non-zero, the
Gaussian integral tends to zero. -/
private theorem branchApprox_gaussian_tail_tendsto_zero_BranchGaussianBanachApproximation
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℝ) (e w F : X → ℝ) (S : ℝ → X → V)
    (hF : Integrable F μ) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ y, w y ≠ 0 → c ≤ e y)
    (hS : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ y, ‖w y‖ * ‖S s y‖ ≤ F y) :
    Tendsto (fun s : ℝ => ∫ y, (w y * ((4 * Real.pi * s) ^ (-d / 2) *
      Real.exp (-e y / (2 * s)))) • S s y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (Real.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-d / 2) (half_pos hc)).const_mul
    ((4 * Real.pi) ^ (-d / 2) * ∫ y, F y ∂μ)
  rw [mul_zero] at h0
  apply squeeze_zero_norm' _ h0
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have hs0 : 0 < s := hs.1
  have hpos : 0 ≤ (4 * Real.pi * s) ^ (-d / 2) := Real.rpow_nonneg (by positivity) _
  have hbound : ∀ y, ‖(w y * ((4 * Real.pi * s) ^ (-d / 2) *
      Real.exp (-e y / (2 * s)))) • S s y‖ ≤
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-c / (2 * s))) * F y := by
    intro y
    have hFy : 0 ≤ F y :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hS s hs0 hs.2 y)
    by_cases hy : w y = 0
    · rw [hy, zero_mul, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hpos (Real.exp_pos _).le) hFy
    · rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg hpos,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexple : Real.exp (-e y / (2 * s)) ≤ Real.exp (-c / (2 * s)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hgap y hy))
          (by positivity))
      calc
        ‖w y‖ * ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) * ‖S s y‖ =
            ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) *
              (‖w y‖ * ‖S s y‖) := by ring
        _ ≤ ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-c / (2 * s))) * F y :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexple hpos) (hS s hs0 hs.2 y)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hpos (Real.exp_pos _).le)
  have h := norm_integral_le_of_norm_le
    (hF.const_mul ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-c / (2 * s))))
    (Eventually.of_forall hbound)
  rw [integral_const_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hs0.le,
    show -c / (2 * s) = -(c / 2) / s by ring]
  ring

open DifferentialGeometry.Analysis.Parabolic.Euclidean in
/-- The Euclidean heat kernel in closed form. -/
private theorem branchApprox_heatKernel_eq_rpow_BranchGaussianBanachApproximation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z : E) :
    heatKernel t z = (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ E =
      t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold heatKernel heatScale baseHeat baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

section Branch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem branchApprox_inv_eq_normalChart_of_norm_lt_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    (hsmall : ‖B.inv q‖ < expMapC2Radius g p) :
    B.inv q = normalChartAt g p q := by
  have hs := mem_expMapDiffeo_source_of_norm_lt_radius g p hsmall
  have hexp : expMapDiffeo g p (B.inv q) = q :=
    (expMapDiffeo_apply_eq g p hs).trans
      ((congrFun (expMap_eq_expMapIntrinsic g hEnorm p) _).trans (B.right_inv hq))
  have hinv : normalChartAt g p (expMapDiffeo g p (B.inv q)) = B.inv q :=
    (expMapDiffeo g p).left_inv hs
  rw [hexp] at hinv
  exact hinv.symm

private theorem branchApprox_energy_eq_framed_norm_sq_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    (hsmall : ‖B.inv q‖ < expMapC2Radius g p) :
    branchEnergy g B q = ‖(framedExpDiffeo g p).symm q‖ ^ 2 / 2 := by
  rw [branchEnergy, branchApprox_inv_eq_normalChart_of_norm_lt_BranchGaussianBanachApproximation B hq hsmall]
  change (1 / 2 : ℝ) * g.inner p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q)) = _
  have hf := normalFrame_normSq g p ((framedExpDiffeo g p).symm q)
  change g.inner p
      ((normalFrame g p) ((normalFrame g p).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q))))
      ((normalFrame g p) ((normalFrame g p).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q)))) = _ at hf
  rw [ContinuousLinearEquiv.apply_symm_apply] at hf
  rw [hf]
  ring

omit [T2Space (TangentBundle I M)] in
private theorem branchApprox_center_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source) :
    p ∈ B.dom ∧ B.inv p = 0 := by
  have hz : B.hom 0 = p := by
    rw [← B.hom_eq hB]
    simp only [map_zero, expMapIntrinsic_zero]
  have h1 := B.hom.map_source hB
  have h2 := B.hom.left_inv hB
  rw [hz] at h1 h2
  exact ⟨h1, h2⟩

omit [T2Space (TangentBundle I M)] in
private theorem branchApprox_energy_pos_of_ne_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom) (hne : q ≠ p) :
    0 < branchEnergy g B q := by
  change 0 < (1 / 2 : ℝ) * g.inner p
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
  apply mul_pos (by norm_num) (g.pos p _ ?_)
  intro hv
  have he := B.right_inv hq
  rw [hv, expMapIntrinsic_zero] at he
  exact hne he.symm

omit [T2Space (TangentBundle I M)] in
private theorem branchApprox_exists_pos_le_energy_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {K : Set M} (hK : IsCompact K)
    (hKB : K ⊆ B.dom) (hp : p ∉ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, c ≤ branchEnergy g B q := by
  apply hK.exists_forall_le' ((contMDiffOn_branchEnergy B).continuousOn.mono hKB)
  intro q hq
  apply branchApprox_energy_pos_of_ne_BranchGaussianBanachApproximation B (hKB hq)
  intro hqp
  exact hp (hqp ▸ hq)

omit [T2Space (TangentBundle I M)] [CompleteSpace V] in
/-- A cut-off branch Gaussian times a continuous Banach-valued function is
integrable. -/
private theorem branchApprox_integrable_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {η : M → ℝ} (hη : Continuous η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ B.dom)
    {S : M → V} (hS : Continuous S) (c s : ℝ) :
    Integrable (fun y => (η y * (c * Real.exp (-branchEnergy g B y / (2 * s)))) • S y)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hcont : Continuous
      (fun y => (η y * (c * Real.exp (-branchEnergy g B y / (2 * s)))) • S y) := by
    apply continuous_of_tsupport
    intro q hq
    have hqη : q ∈ tsupport η := tsupport_mul_subset_left (tsupport_smul_subset_left _ _ hq)
    have he := (contMDiffOn_branchEnergy B).continuousOn.continuousAt
      (B.hom.open_target.mem_nhds (hsη hqη))
    exact (hη.continuousAt.mul (continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp (he.neg.div_const (2 * s))))).smul
        hS.continuousAt
  have hcs : HasCompactSupport
      (fun y => (η y * (c * Real.exp (-branchEnergy g B y / (2 * s)))) • S y) :=
    hcη.mul_right.smul_right
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact hcont.integrable_of_hasCompactSupport hcs

omit [T2Space (TangentBundle I M)] in
/-- The absolute value of a cut-off branch Gaussian is integrable. -/
private theorem branchApprox_integrable_abs_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ B.dom) (c s : ℝ) :
    Integrable (fun y => |χ y| * (c * Real.exp (-branchEnergy g B y / (2 * s))))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have he : Function.support (fun y => |χ y|) = Function.support χ := by
    ext y
    simp only [Function.mem_support, ne_eq, abs_eq_zero]
  have hsupp : tsupport (fun y => |χ y|) = tsupport χ := by
    rw [tsupport, he, tsupport]
  have hc' : HasCompactSupport (fun y => |χ y|) := by
    rw [HasCompactSupport, hsupp]
    exact hc
  have h := branchApprox_integrable_BranchGaussianBanachApproximation B hχ.abs hc' (by rw [hsupp]; exact hsub)
    (continuous_const : Continuous fun _ : M => (1 : ℝ)) c s
  simpa only [smul_eq_mul, mul_one] using h

/-- Near the centre the branch Gaussian is the Gaussian of the orthonormal
exponential chart, so the framed Banach-valued approximation applies. -/
private theorem branchApprox_near_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (χ : M → ℝ) (A : ℕ → M → V)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχp : χ p = 1)
    (hdom : tsupport χ ⊆ B.dom)
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    (hT : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (hA : ∀ k ≤ N, Continuous (A k)) :
    Tendsto (fun s : ℝ => ∫ y,
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • A j y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0) (𝓝 (A 0 p)) := by
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial g p N χ A hχ hc hχp hT hA
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport χ
  · have hG : DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
          (-((framedExpDiffeo g p).symm y)) =
        (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s)) := by
      rw [branchApprox_heatKernel_eq_rpow_BranchGaussianBanachApproximation hs0, norm_neg,
        branchApprox_energy_eq_framed_norm_sq_BranchGaussianBanachApproximation B (hdom hy) (hsmall y hy)]
      rw [show -(‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2) / (2 * s) =
        -‖(framedExpDiffeo g p).symm y‖ ^ 2 / (4 * s) by ring]
    rw [hG]
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_smul]

omit [T2Space (TangentBundle I M)] [CompleteSpace V] in
/-- Away from the centre the branch Gaussian integral tends to zero. -/
private theorem branchApprox_tail_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (χ : M → ℝ) (A : ℕ → M → V)
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hdom : tsupport χ ⊆ B.dom) (hp : p ∉ tsupport χ)
    (hA : ∀ k ≤ N, Continuous (A k)) :
    Tendsto (fun s : ℝ => ∫ y,
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • A j y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hcpos, hgap⟩ := branchApprox_exists_pos_le_energy_BranchGaussianBanachApproximation B hc hdom hp
  have hFc : Continuous (fun y => ‖χ y‖ * ∑ j ∈ Finset.range (N + 1), ‖A j y‖) :=
    hχ.norm.mul (continuous_finsetSum _ (fun j hj =>
      (hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm))
  have hFint : Integrable (fun y => ‖χ y‖ * ∑ j ∈ Finset.range (N + 1), ‖A j y‖)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    exact hFc.integrable_of_hasCompactSupport hc.norm.mul_right
  apply branchApprox_gaussian_tail_tendsto_zero_BranchGaussianBanachApproximation
    (riemannianVolumeMeasure (I := I) (M := M) g) (Module.finrank ℝ E : ℝ)
    (branchEnergy g B) χ (fun y => ‖χ y‖ * ∑ j ∈ Finset.range (N + 1), ‖A j y‖)
    (fun s y => ∑ j ∈ Finset.range (N + 1), s ^ j • A j y) hFint hcpos
  · intro y hy
    exact hgap y (subset_closure hy)
  · intro s hs0 hs1 y
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs0.le j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0.le hs1)

/-- **Banach-valued Gaussian approximation on an exponential inverse branch.**
If the branch contains the origin and the cutoff is supported in the branch
domain, the cut-off branch Gaussian is an approximate identity at the centre. -/
theorem tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem3
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB0 : (0 : E) ∈ B.hom.source) (N : ℕ)
    (χ : M → ℝ) (A : ℕ → M → V)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχp : χ p = 1)
    (hsub : tsupport χ ⊆ B.dom) (hA : ∀ k ≤ N, Continuous (A k)) :
    Tendsto (fun s : ℝ => ∫ y,
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • A j y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0) (𝓝 (A 0 p)) := by
  obtain ⟨hpdom, hinvp⟩ := branchApprox_center_BranchGaussianBanachApproximation B hB0
  have hpT : p ∈ (framedExpDiffeo g p).target := by
    simpa only [framedExp_zero] using
      (framedExpDiffeo g p).map_source (zero_mem_framedExp_source g p)
  have hW : IsOpen ((B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∩
      (framedExpDiffeo g p).target) :=
    (B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target
      Metric.isOpen_ball).inter (framedExpDiffeo g p).open_target
  have hpW : p ∈ (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∩
      (framedExpDiffeo g p).target :=
    ⟨⟨hpdom, by
      rw [mem_preimage, hinvp]
      exact Metric.mem_ball_self (expMapC2Radius_pos g p)⟩, hpT⟩
  obtain ⟨ρ, hρ, -, hρone, hsρ, -⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) isCompact_singleton hW (singleton_subset_iff.mpr hpW)
  have hρp : ρ =ᶠ[𝓝 p] fun _ => 1 := by
    have h : ρ =ᶠ[𝓝 p] 1 := by simpa only [nhdsSet_singleton] using hρone
    filter_upwards [h] with y hy
    exact hy
  have hs₀ : tsupport (fun y => ρ y * χ y) ⊆ tsupport χ := tsupport_mul_subset_right
  have hs₁ : tsupport (fun y => (1 - ρ y) * χ y) ⊆ tsupport χ := tsupport_mul_subset_right
  have hχ₀ : Continuous (fun y => ρ y * χ y) := hρ.continuous.mul hχ
  have hχ₁ : Continuous (fun y => (1 - ρ y) * χ y) :=
    (continuous_const.sub hρ.continuous).mul hχ
  have hc₀ : HasCompactSupport (fun y => ρ y * χ y) := hc.mul_left
  have hc₁ : HasCompactSupport (fun y => (1 - ρ y) * χ y) := hc.mul_left
  have h₀W : ∀ q ∈ tsupport (fun y => ρ y * χ y),
      q ∈ (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∩
        (framedExpDiffeo g p).target :=
    fun q hq => hsρ (tsupport_mul_subset_left hq)
  have hnear := branchApprox_near_BranchGaussianBanachApproximation B N (fun y => ρ y * χ y) A hχ₀ hc₀
    (by rw [hρp.eq_of_nhds, hχp, one_mul])
    (fun q hq => (h₀W q hq).1.1)
    (fun q hq => by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using (h₀W q hq).1.2)
    (fun q hq => (h₀W q hq).2) hA
  have hχ₁p : (fun y => (1 - ρ y) * χ y) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hρp] with y hy
    simp only [hy, sub_self, zero_mul]
  have htail := branchApprox_tail_BranchGaussianBanachApproximation B N (fun y => (1 - ρ y) * χ y) A hχ₁ hc₁
    (hs₁.trans hsub) (notMem_tsupport_iff_eventuallyEq.mpr hχ₁p) hA
  have hsum := hnear.add htail
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards with s
  have hSc : Continuous (fun y => ∑ j ∈ Finset.range (N + 1), s ^ j • A j y) :=
    continuous_finsetSum _ (fun j hj =>
      (hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_smul (s ^ j))
  rw [← integral_add
    (branchApprox_integrable_BranchGaussianBanachApproximation B hχ₀ hc₀ (hs₀.trans hsub) hSc
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) s)
    (branchApprox_integrable_BranchGaussianBanachApproximation B hχ₁ hc₁ (hs₁.trans hsub) hSc
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) s)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← add_smul]
  congr 1
  ring

/-- **Banach-valued Gaussian approximation on an exponential inverse branch**,
with the star-convex branch condition on the support of the cutoff. -/
theorem tendsto_integral_branch_gaussian_smul_polynomial3
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (χ : M → ℝ) (A : ℕ → M → V)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (hA : ∀ k ≤ N, Continuous (A k)) :
    Tendsto (fun s : ℝ => ∫ y,
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • A j y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0) (𝓝 (A 0 p)) := by
  have hpχ : p ∈ tsupport χ := subset_closure (by simp [Function.mem_support, hχp])
  obtain ⟨U, -, hstar, hsubU, hpU⟩ := hs p hpχ
  have hB0 : (0 : E) ∈ B.hom.source := hsubU (by
    simpa only [zero_smul] using hstar.smul_mem hpU.2 (le_refl (0 : ℝ)) zero_le_one)
  exact tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem3 B hB0 N χ A hχ hc hχp
    (fun q hq => by
      obtain ⟨U', -, -, -, hqU⟩ := hs q hq
      exact hqU.1) hA

/-- The total mass of the cut-off branch Gaussian is eventually at most two. -/
theorem eventually_integral_abs_cutoff_branch_gaussian_le_two3
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ y, |χ y| *
        ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s)))
      ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ 2 := by
  have he : Function.support (fun y => |χ y|) = Function.support χ := by
    ext y
    simp only [Function.mem_support, ne_eq, abs_eq_zero]
  have hsupp : tsupport (fun y => |χ y|) = tsupport χ := by
    rw [tsupport, he, tsupport]
  have hc' : HasCompactSupport (fun y => |χ y|) := by
    rw [HasCompactSupport, hsupp]
    exact hc
  have hlim := tendsto_integral_branch_gaussian_smul_polynomial3 B 0
    (fun y => |χ y|) (fun _ _ => (1 : ℝ)) hχ.abs hc' (by rw [hχp, abs_one])
    (by rw [hsupp]; exact hs) (fun _ _ => continuous_const)
  filter_upwards [hlim.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with s hs2
  refine le_trans (le_of_eq ?_) hs2
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, smul_eq_mul,
      mul_one]

end Branch

section FibreNorm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

private theorem branchColumn_fiberNorm_eq_norm_BranchGaussianBanachApproximation {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ u, Real.sqrt (D.inner u u) = ‖e u‖ := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun u => ?_⟩
  rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem branchColumn_fiberNorm_smul_BranchGaussianBanachApproximation {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (c : ℝ) (v : V) :
    Real.sqrt (D.inner (c • v) (c • v)) = |c| * Real.sqrt (D.inner v v) := by
  obtain ⟨e, he⟩ := branchColumn_fiberNorm_eq_norm_BranchGaussianBanachApproximation D
  rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]

private theorem branchColumn_fiberNorm_sum_le_BranchGaussianBanachApproximation {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} (s : Finset ι)
    (v : ι → V) :
    Real.sqrt (D.inner (∑ j ∈ s, v j) (∑ j ∈ s, v j)) ≤
      ∑ j ∈ s, Real.sqrt (D.inner (v j) (v j)) := by
  obtain ⟨e, he⟩ := branchColumn_fiberNorm_eq_norm_BranchGaussianBanachApproximation D
  rw [he, map_sum]
  simp_rw [he]
  exact norm_sum_le _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem branchColumn_fiber_inner_BranchGaussianBanachApproximation (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem branchColumn_continuous_fiberNorm_BranchGaussianBanachApproximation (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [branchColumn_fiber_inner_BranchGaussianBanachApproximation]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] [T2Space M] in
/-- A polynomial in the time `s ∈ [0, 1]` with smooth form coefficients has a
fibre norm bounded uniformly in the time and in the point; a scalar factor
comes out with its absolute value. -/
private theorem branchColumn_pointwise_bound_BranchGaussianBanachApproximation (N : ℕ) (α : ℕ → DifferentialForm I M 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (c : ℝ) (y : M),
      Real.sqrt ((twoFormMetricData g y).inner
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤ B * |c| := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y,
      Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (branchColumn_continuous_fiberNorm_BranchGaussianBanachApproximation g (α j)).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (hC y (mem_univ y))⟩
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), |C j|,
    Finset.sum_nonneg (fun j _ => abs_nonneg _), fun s hs0 hs1 c y => ?_⟩
  have hsum : Real.sqrt ((twoFormMetricData g y).inner
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤
      ∑ j ∈ Finset.range (N + 1), |C j| := by
    refine (branchColumn_fiberNorm_sum_le_BranchGaussianBanachApproximation (twoFormMetricData g y) (Finset.range (N + 1))
      (fun j => s ^ j • α j y)).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hj := branchColumn_fiberNorm_smul_BranchGaussianBanachApproximation (twoFormMetricData g y) (s ^ j) (α j y)
    rw [abs_of_nonneg (pow_nonneg hs0 j)] at hj
    calc
      _ = s ^ j * Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) := hj
      _ ≤ 1 * |C j| := mul_le_mul (pow_le_one₀ hs0 hs1)
        ((hC j y).trans (le_abs_self _)) (Real.sqrt_nonneg _) zero_le_one
      _ = |C j| := one_mul _
  calc
    _ = |c| * Real.sqrt ((twoFormMetricData g y).inner
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) :=
      branchColumn_fiberNorm_smul_BranchGaussianBanachApproximation (twoFormMetricData g y) c _
    _ ≤ |c| * ∑ j ∈ Finset.range (N + 1), |C j| :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg c)
    _ = (∑ j ∈ Finset.range (N + 1), |C j|) * |c| := mul_comm _ _

end FibreNorm

section TwoForm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev branchColumnTangentContinuity_BranchGaussianBanachApproximation :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [branchColumnTangentContinuity_BranchGaussianBanachApproximation (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
/-- A Gaussian polynomial whose energy is the branch energy on the support of
the cutoff and whose coefficients carry the cutoff is the cut-off branch
Gaussian times the uncut polynomial. -/
private theorem branchColumn_form_eq_BranchGaussianBanachApproximation
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (χ e : M → ℝ)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (s : ℝ) (y : M) :
    bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y =
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y := by
  have hsum : ∑ k ∈ Finset.range (N + 1), s ^ k • β k y =
      χ y • ∑ k ∈ Finset.range (N + 1), s ^ k • α k y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y, smul_comm]
  change ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-e y / (2 * s))) • ∑ k ∈ Finset.range (N + 1), s ^ k • β k y = _
  rw [hsum]
  by_cases hy : y ∈ tsupport χ
  · rw [he y hy, smul_smul]
    congr 1
    ring
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero, zero_mul]

/-- **Static weak limit of a branch Gaussian column.** Pairing the column with a
fixed positive-time row of the heat kernel converges to the kernel column at the
centre applied to the leading coefficient. -/
theorem tendsto_integral_twoFormHeatKernel_branch_gaussian_column3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {hEnorm : IsMetricNorm g} {p : M} (B : ExponentialInverseBranch g hEnorm p) (N : ℕ)
    (χ e : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s, 0 < s → ∀ y, P s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y)
    (t : ℝ) (ht : 0 < t) (x : M) :
    Tendsto (fun ε => ∫ y, twoFormHeatKernel3 g o t ht x y (P ε y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p (α 0 p))) := by
  have hlim := tendsto_integral_branch_gaussian_smul_polynomial3 B N χ
    (fun j y => twoFormHeatKernel3 g o t ht x y (α j y)) hχ
    (HasCompactSupport.of_compactSpace χ) hχp hs
    (fun j _ => continuous_twoFormHeatKernel_apply3 g o t ht x (α j))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs0
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [hP s hs0 y, branchColumn_form_eq_BranchGaussianBanachApproximation B N χ e he α β hβ s y]
    simp only [map_smul, map_sum]

/-- **L¹ bound of a branch Gaussian column.** The fibrewise L¹ norm of the column
is bounded for small positive times. -/
theorem exists_eventually_integral_fiberNorm_branch_gaussian_column_le3
    (g : SmoothRiemannianMetric I M)
    {hEnorm : IsMetricNorm g} {p : M} (B : ExponentialInverseBranch g hEnorm p) (N : ℕ)
    (χ e : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s, 0 < s → ∀ y, P s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ C := by
  obtain ⟨B₀, hB₀, hBb⟩ := branchColumn_pointwise_bound_BranchGaussianBanachApproximation g N α
  have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  have hdom : tsupport χ ⊆ B.dom := fun q hq => by
    obtain ⟨U, -, -, -, hqU⟩ := hs q hq
    exact hqU.1
  refine ⟨B₀ * 2, ?_⟩
  filter_upwards [eventually_integral_abs_cutoff_branch_gaussian_le_two3 B χ hχ hc hχp hs,
    Ioc_mem_nhdsGT zero_lt_one] with s hmass hs01
  have hs0 : 0 < s := hs01.1
  have hG0 (y : M) : 0 ≤ (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-branchEnergy g B y / (2 * s)) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hpt (y : M) : Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y)) ≤
      B₀ * (|χ y| * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) := by
    have h := hBb s hs0.le hs01.2
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) y
    rw [← branchColumn_form_eq_BranchGaussianBanachApproximation B N χ e he α β hβ s y, ← hP s hs0 y] at h
    rwa [abs_mul, abs_of_nonneg (hG0 y)] at h
  calc
    ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
        ∫ y, B₀ * (|χ y| * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s))))
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        ((branchApprox_integrable_abs_BranchGaussianBanachApproximation B hχ hc hdom _ s).const_mul B₀)
        (Eventually.of_forall hpt)
    _ = B₀ * ∫ y, |χ y| * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s)))
        ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
    _ ≤ B₀ * 2 := mul_le_mul_of_nonneg_left hmass hB₀

/-- **Shifted initial limit of a branch Gaussian column.** The heat flow of the
column at the moving time `t - ε` converges at every point to the heat-kernel
column at the centre applied to the leading coefficient. -/
theorem tendsto_twoFormHeat_shifted_branch_gaussian_column3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {hEnorm : IsMetricNorm g} {p : M} (B : ExponentialInverseBranch g hEnorm p) (N : ℕ)
    (χ e : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s, 0 < s → ∀ y, P s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y)
    (t : ℝ) (ht : 0 < t) (x : M) :
    Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup3 g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p (α 0 p))) :=
  tendsto_twoFormHeat_shifted_column3 g o P p (α 0 p) t ht x
    (tendsto_integral_twoFormHeatKernel_branch_gaussian_column3 g o B N χ e hχ hχp hs he
      α β hβ P hP t ht x)
    (exists_eventually_integral_fiberNorm_branch_gaussian_column_le3 g B N χ e hχ hχp hs he
      α β hβ P hP)

end TwoForm

end Analysis

end PortBranchGaussianBanachApproximation


section PortBranchColumnRemainder
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace Analysis

section Kernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Kernel column remainder for Gaussian columns.** If the forcing of a global Gaussian
column satisfies the two L² bounds of the column remainder engine on `0 < s ≤ 1` with
constant `A`, and the heat flow of the column at the moving time `t - ε` converges at `x`
to the heat-kernel column `K(t, x, p) a`, then the kernel column differs from the Gaussian
column at `(t, x)` by at most `C A t` in the fibre metric, with `C` depending only on the
metric and the orientation. -/
theorem exists_twoFormHeatKernel_gaussianColumn_remainder_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (d : ℝ) (e : M → ℝ)
      (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖smoothFormToAlternatingL2 g 2
        (gaussianColumnResidualForm3 g o d e he β N s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm3 g o d e he β N s))‖ ≤ A) →
      ∀ (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x : M,
      Tendsto (fun ε => if h : 0 < t - ε then
          smoothTwoFormHeatSemigroup3 g o (t - ε) h
            (smoothFormToAlternatingL2 g 2 (gaussianColumnForm3 d e he β N ε)) x
          else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel3 g o t ht x p a)) →
      (twoFormMetricData g x).inner
          (twoFormHeatKernel3 g o t ht x p a - gaussianColumnForm3 d e he β N t x)
          (twoFormHeatKernel3 g o t ht x p a - gaussianColumnForm3 d e he β N t x) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeat_gaussianColumn_remainder_bound3 g o
  refine ⟨C, hC, fun A hA d e he β N hF hΛF p a t ht ht1 x hlim => ?_⟩
  exact h A hA d e he β N t ht ht1
    (fun s hs => hF s ⟨hs.1, hs.2.le.trans ht1⟩)
    (fun s hs => hΛF s ⟨hs.1, hs.2.le.trans ht1⟩)
    x (twoFormHeatKernel3 g o t ht x p a) hlim

end Kernel

section Branch
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev branchRemainderTangentContinuity_BranchColumnRemainder :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [branchRemainderTangentContinuity_BranchColumnRemainder (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre column theorem in branch form.** There is a constant `C`, depending only on
the metric and the orientation, such that for every centre `p`, every inverse branch `B` of
the exponential map at `p`, every continuous cutoff `χ` with `χ p = 1` whose support is
star-convexly contained in the branch, every smooth energy `e` equal to the branch energy on
the support of `χ`, and all coefficient forms `β j = χ • α j`, `j ≤ N`: if on `0 < s ≤ 1`
the raw residual `R s = P' s - L (P s)` of the Gaussian column `P` is pointwise `≤ A₁ s⁴` in
the squared exterior metric and its second iterate under the shifted pointwise operator
`σ ↦ c₀ σ - L σ`, `c₀ = ‖K‖ + 1`, is pointwise `≤ A₁`, then for `0 < t ≤ 1` the heat-kernel
column `K(t, x, p) (α 0 p)` differs from the Gaussian column at `(t, x)` by at most
`C √(2 vol(M) A₁) t` in the fibre metric. The column enters the bound only through `A₁`. -/
theorem exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hEnorm : IsMetricNorm g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e),
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (A₁ : ℝ),
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q)))
        (gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) ≤
          A₁ * s ^ 4) →
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) q)
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) q) ≤
          A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      (twoFormMetricData g x).inner
          (twoFormHeatKernel3 g o t ht x p (α 0 p) -
            gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N t x)
          (twoFormHeatKernel3 g o t ht x p (α 0 p) -
            gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N t x) ≤
        (C * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeatKernel_gaussianColumn_remainder_bound3 g o
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE α β N hβ A₁ h0 h2 t ht ht1 x => ?_⟩
  obtain ⟨hF, hΛF⟩ := gaussianColumnResidualForm_L2_bounds_of_pointwise3 g o
    (Module.finrank ℝ E : ℝ) e he β N A₁ h0 h2
  exact h _ (Real.sqrt_nonneg _) (Module.finrank ℝ E : ℝ) e he β N hF hΛF p (α 0 p) t ht ht1 x
    (tendsto_twoFormHeat_shifted_branch_gaussian_column3 g o B N χ e hχ hχp hs hE α β hβ
      (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N)
      (fun s _ y => gaussianColumnForm_apply3 (Module.finrank ℝ E : ℝ) e he β N s y) t ht x)

end Branch

end Analysis

end PortBranchColumnRemainder


section PortJointColumnDiagonalExpansion
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace Analysis

section Uniform
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointColumnTangentContinuity_JointColumnDiagonalExpansion :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [jointColumnTangentContinuity_JointColumnDiagonalExpansion (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre diagonal expansion from raw residual bounds.** The per-centre column theorem
evaluated at the centre, with the residual bounds in the raw form produced by the residual
bound theorems, for coefficient sections `b k` which are the values of the forms `β k`. -/
private theorem exists_centre_diagonal_expansion_JointColumnDiagonalExpansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hEnorm : IsMetricNorm g) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ e →
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) → e p = 0 →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ), (∀ k x, β k x = b k x) →
      ∀ (A₁ : ℝ),
      (let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x)
        let R := fun (s : ℝ) (q : M) =>
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e q / (2 * s))) •
            ((e q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
            L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e b N s) q
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M,
          metricExteriorInnerAt g q (R s q) (R s q) ≤ A₁ * s ^ 4 ∧
          metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
          (twoFormHeatKernel3 g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • b j p)
          (twoFormHeatKernel3 g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • b j p) ≤
        (C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound3 g o hEnorm
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE hep α β N hβ b hb A₁ hA t ht ht1 => ?_⟩
  have hbeq : b = fun k x => β k x := funext fun k => funext fun x => (hb k x).symm
  subst hbeq
  have hk := h p B χ hχ hχp hs e he hE α β N hβ A₁ (fun s hs q => (hA s hs q).1)
    (fun s hs q => (hA s hs q).2) t ht ht1 p
  have hcentre : gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N t p =
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
        ∑ j ∈ Finset.range (N + 1), t ^ j • β j p := by
    rw [gaussianColumnForm_apply3]
    change ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-e p / (2 * t))) • ∑ k ∈ Finset.range (N + 1), t ^ k • β k p = _
    rw [hep, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [hcentre] at hk
  exact hk

/-- The centre-uniform expansion, with the residual bound over a compact parameter family
as a hypothesis. -/
private theorem exists_uniform_expansion_of_parameter_bound_JointColumnDiagonalExpansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ)
    (hRPB : ∀ (Q₀ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsOpen Q₀ →
      ∀ (e : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → M → ℝ),
      ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)) →
      ∀ (β : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, β z.1 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
        (Q₀ ×ˢ (univ : Set M))) →
      ∀ (KQ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsCompact KQ → KQ ⊆ Q₀ →
      (∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q) →
      ∀ (W K₁ K₂ : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M)), IsOpen W → IsClosed K₁ →
      K₁ ⊆ W → IsClosed K₂ → KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂ →
      ∀ (c₀ : ℝ), 0 < c₀ → (∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) →
      let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x)
      let R := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (s : ℝ) (q : M) =>
        ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e ζ q / (2 * s))) •
          ((e ζ q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
              (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
          L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e ζ) (β ζ) N s) q
      let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
      (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) • L (β z.1 N) z.2) →
      ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
        metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
        metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p) ≤ (A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hcol⟩ := exists_centre_diagonal_expansion_JointColumnDiagonalExpansion g o hEnorm
  obtain ⟨U, hU, hcU, hUc, -, χ, hχ, hχc, hχ1, -, hstar, hχD, U', e, hU', hUU', he, he0,
    hediag, heχ, W, K₁, K₂, c₀, hW, hK₁, hK₁W, hK₂, hcover, hdiagK, hc₀, hgap, hWD⟩ :=
    exists_jointGaussianColumnData B hD hcD
  obtain ⟨V, hV, hKV, -, hsm, α, β, hα, hβ⟩ :=
    exists_jointCutoffCoefficientForms hD C hC hχ hχc hUc hχD
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hslice : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) z.2 := by
    intro z hz a j _
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) ∞
        (fun q : M => ((z.1, a), q)) := contMDiff_const.prodMk contMDiff_id
    have hg : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨w.2, C w.1.1 w.1.2 j w.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
        ((z.1, a), z.2) :=
      (hC j).contMDiffAt ((hD.preimage hπ.continuous).mem_nhds
        (show ((z.1, a), z.2) ∈
          (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (w.1.1, w.2)) ⁻¹' D from hz))
    exact ContMDiffAt.comp (f := fun q : M => ((z.1, a), q)) z.2 hg hι.contMDiffAt
  have hresW := jointGaussianColumn_cutoff_rawResidual B hDB C (Module.finrank ℝ E : ℝ) N
    hslice (fun z hz a s hs => hR z hz a N s hs) hWD
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  refine ⟨U, hU, hcU, hUc, fun p hp => (hWD (p, p) (hK₁W (hdiagK p hp))).1, fun r => ?_⟩
  have heQ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => e ζ.1))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1.2, mem_univ _⟩)
  have hβQ : ∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun j _ => (hsm 1 j).mono (fun z hz => ⟨⟨hz.1.1.1, mem_univ _⟩, mem_univ _⟩)
  obtain ⟨A₁, -, hbd⟩ := hRPB ((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ)))
    ((hV.inter hU').prod isOpen_univ) (fun ζ => e ζ.1) heQ
    (fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) hβQ
    (closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r)
    (hUc.prod (isCompact_closedBall 0 r))
    (fun ζ hζ => ⟨⟨hKV hζ.1, hUU' hζ.1⟩, mem_univ _⟩)
    (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
    (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
    (hK₂.preimage hπ.continuous)
    (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
      ⟨hz.1.1, mem_univ _⟩))
    c₀ hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1)
    (fun z hz s hs => hresW (z.1.1, z.2) hz z.1.2 s hs)
  refine ⟨C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
    A₁), mul_nonneg hC₀ (Real.sqrt_nonneg _), fun p hp a ha t ht ht1 => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpV : p ∈ V := hKV hpc
  have hχp : χ p = 1 := (hχ1 p hpc).self_of_nhds
  have hep : ContMDiff I 𝓘(ℝ, ℝ) ∞ (e p) := by
    have hι : ContMDiff I (I.prod I) ∞ (fun q : M => (p, q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp
      (he.comp hι.contMDiffOn (fun q _ => ⟨hUU' hpc, mem_univ q⟩))
  have h := hcol p (B.fixed p) χ hχ.continuous hχp (hstar p hpc) (e p) hep (heχ p hpc)
    (hediag p hpc) (α p a) (β p a) N
    (fun j _ y => by rw [hβ p hpV a j y, hα p hpV a j y, smul_smul, pow_two])
    (fun k q => χ q ^ 2 • C p a k q) (fun k x => hβ p hpV a k x) A₁
    (hbd (p, a) ⟨hpc, mem_closedBall_zero_iff.mpr ha⟩) t ht ht1
  have h0 : α p a 0 p = C p a 0 p := by
    rw [hα p hpV a 0 p, hχp, one_smul]
  have hsum : ∑ j ∈ Finset.range (N + 1), t ^ j • (χ p ^ 2 • C p a j p) =
      ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p :=
    Finset.sum_congr rfl fun j _ => by rw [hχp, one_pow, one_smul]
  have hX : twoFormHeatKernel3 g o t ht p p (α p a 0 p) -
        ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
          ∑ j ∈ Finset.range (N + 1), t ^ j • (χ p ^ 2 • C p a j p) =
      twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
        ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
          ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p := by
    rw [h0, hsum]
  rw [← hX]
  exact h

/-- **Centre-uniform diagonal column expansion of the two-form heat kernel.** Let `B` be a
diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of pairs
inside the domain of `B`, and `C p a j` a family of two-form coefficient sections, jointly smooth
in `((p, a), q)` for `(p, q) ∈ D`, whose uncut Gaussian polynomial of every order with the
branch energy of `B.fixed p` has exactly its last source `-(4πs)^(-n/2) exp(-E/(2s)) s^N L (C p a N)`
as heat residual on `D`. Then for `N ≥ 6` there is an open neighbourhood `U` of `c` with compact
closure, with `(p, p) ∈ D` for `p ∈ closure U`, such that for every radius `r` there is one
constant `A` with `|K(t, p, p) (C p a 0 p) - (4πt)^(-n/2) Σ_{j ≤ N} t^j C p a j p| ≤ A t` in the
fibre metric at `p`, for all centres `p ∈ U`, all inputs `‖a‖ ≤ r` and all `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_diagonal_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ) (hN : 6 ≤ N) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p) ≤ (A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  exact exists_uniform_expansion_of_parameter_bound_JointColumnDiagonalExpansion g o hEnorm B hD hcD hDB C hC hR N
    (fun _ hQ₀ _ he _ hβ _ hKQ hKQ₀ he0 _ _ _ hW hK₁ hK₁W hK₂ hcover _ hc₀ hgap =>
      exists_bound_gaussianColumn_heatResidual_parameter
        (Q := M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g hQ₀ he hβ
        hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap (d := (Module.finrank ℝ E : ℝ)) hd hN
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))

end Uniform

end Analysis

end PortJointColumnDiagonalExpansion


section PortJointRadialColumnExpansion
section FibreInner
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
/- Pasted: this lemma is private in `IndexTheory.Geometry.TwoFormStarTraceBound`. -/
private theorem jointRadial_fiber_inner_exterior_JointRadialColumnExpansion (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm


end FibreInner

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

namespace Analysis

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- **Uniform fibre-norm comparison.** Over a compact subset of the base set of a
trivialization `f` of the bundle of two-forms, the model norm of the trivialized covector
is bounded on the fibre ball of squared tensor radius two. -/
theorem exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two3
    (g : SmoothRiemannianMetric I M)
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {K : Set M} (hK : IsCompact K) (hKf : K ⊆ f.baseSet) :
    ∃ r : ℝ, ∀ p ∈ K, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g p).inner b b ≤ 2 → ‖f.continuousLinearMapAt ℝ p b‖ ≤ r := by
  obtain ⟨κ, _, hκ, -, h⟩ := exists_norm_sq_le_metricExteriorInnerAt_symmL g f hK hKf
  refine ⟨κ + 1, fun p hp b hb => ?_⟩
  have h1 := (h p hp (f.continuousLinearMapAt ℝ p b)).1
  rw [f.symmL_continuousLinearMapAt (R := ℝ) (hKf hp) b] at h1
  have h2 : metricExteriorInnerAt g p b b ≤ 1 := by
    have h3 := jointRadial_fiber_inner_exterior_JointRadialColumnExpansion g p b b
    linarith
  have h4 : ‖f.continuousLinearMapAt ℝ p b‖ ^ 2 ≤ κ :=
    h1.trans (mul_le_of_le_one_right hκ h2)
  nlinarith [sq_nonneg (‖f.continuousLinearMapAt ℝ p b‖ - 1)]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- **Uniform bound of jointly smooth coefficients at the centre.** A coefficient family
`C p a j` which is jointly smooth in the centre, the model covector and the point on
`{((p, a), q) | (p, q) ∈ D}` has bounded exterior norm at the centre `q = p`, uniformly
for `p` in a compact set of centres with `(p, p) ∈ D` and `a` in a closed ball. -/
theorem exists_metricExteriorInnerAt_centre_le_of_contMDiffOn3
    (g : SmoothRiemannianMetric I M) {D : Set (M × M)}
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (j : ℕ)
    (hC : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, C z.1.1 z.1.2 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {K : Set M} (hK : IsCompact K) (hKD : ∀ p ∈ K, (p, p) ∈ D) (r : ℝ) :
    ∃ Bd : ℝ, ∀ p ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
      metricExteriorInnerAt g p (C p a j p) (C p a j p) ≤ Bd := by
  have hG := (contMDiffOn_metricExteriorInnerAt_partial
    (IP := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g
    (α := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 j x)
    (β := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 j x) hC hC).continuousOn
  have hmap : ContinuousOn (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => (ζ, ζ.1))
      (K ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r) :=
    (continuous_id.prodMk continuous_fst).continuousOn
  have hcomp := hG.comp hmap (fun ζ hζ => hKD ζ.1 hζ.1)
  obtain ⟨Bd, hBd⟩ := (hK.prod (isCompact_closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r))
    |>.exists_bound_of_continuousOn hcomp
  exact ⟨Bd, fun p hp a ha => (Real.le_norm_self _).trans
    (hBd (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩)⟩

/-- **Centre-uniform radial column expansion from a centre-uniform joint column
expansion.** Let `C p a j` be a coefficient family, jointly smooth near the diagonal, which
at the centre agrees with the radial heat coefficients of the two-form
`f.symmL ℝ p a` for a trivialization `f` of the bundle of two-forms. If on a neighbourhood
`U` of `c` with compact closure the diagonal heat kernel column with initial covector
`C p a 0 p` is expanded by the coefficients `C p a j p`, `j ≤ N`, up to `A * t`, with `A`
uniform for `p ∈ U` and `a` in a model ball, then on `U` the diagonal heat kernel column of
every covector `b` of squared tensor norm at most two is expanded by the radial heat
coefficients `U_j b (p)`, `j ≤ N`, up to `A * t`, and these coefficients are bounded by
`A` at the centre, with one constant `A` for all `p ∈ U` and all such `b`. -/
theorem exists_uniform_radial_column_expansion_of_joint_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) {c : M}
    {D : Set (M × M)}
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, C z.1.1 z.1.2 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hfD : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (hagree : ∀ p, (p, p) ∈ D → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
      C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p)
    (N : ℕ)
    (hcol : ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧
      (∀ p ∈ closure U, (p, p) ∈ D) ∧ ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel3 g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          ≤ (A * t) ^ 2) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  obtain ⟨U, hU, hcU, hUc, hUD, hcolr⟩ := hcol
  have hd : (Module.finrank ℝ E : ℝ) = 3 := by
    rw [o.dimension_eq]
    norm_num
  have hUf : closure U ⊆ f.baseSet := fun p hp => hfD (p, p) (hUD p hp)
  obtain ⟨r, hr⟩ :=
    exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two3 g f hUc hUf
  obtain ⟨A₀, hA₀, hA⟩ := hcolr r
  have hbd : ∀ j, ∃ Bd : ℝ, ∀ p ∈ closure U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
      metricExteriorInnerAt g p (C p a j p) (C p a j p) ≤ Bd := fun j =>
    exists_metricExteriorInnerAt_centre_le_of_contMDiffOn3 g C j (hC j) hUc hUD r
  choose Bd hBd using hbd
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1) :=
    Finset.sum_nonneg fun j _ => by positivity
  refine ⟨U, hU, hcU, A₀ + ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1),
    add_nonneg hA₀ hS0, fun p hp b hb => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpD : (p, p) ∈ D := hUD p hpc
  obtain ⟨a, ha⟩ : ∃ a : E [⋀^Fin 2]→L[ℝ] ℝ, a = f.continuousLinearMapAt ℝ p b := ⟨_, rfl⟩
  have har : ‖a‖ ≤ r := by
    rw [ha]
    exact hr p hpc b hb
  have hsymm : f.symmL ℝ p a = b := by
    rw [ha]
    exact f.symmL_continuousLinearMapAt (R := ℝ) (hUf hpc) b
  have hCj : ∀ j, C p a j p = radialHeatCoefficientSection g p j b p := fun j => by
    rw [hagree p hpD a j, hsymm]
  have hC0 : C p a 0 p = b := by
    rw [hCj 0, radialHeatCoefficientSection_zero, radialHeatLeadingSection_center]
  constructor
  · intro j hj
    rw [← hCj j, jointRadial_fiber_inner_exterior_JointRadialColumnExpansion]
    have h1 := hBd j p hpc a har
    have h2 : 2 * |Bd j| + 1 ≤ ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1) :=
      Finset.single_le_sum (f := fun j => 2 * |Bd j| + 1) (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    nlinarith [le_abs_self (Bd j), abs_nonneg (Bd j)]
  · intro t ht ht1
    have h := hA p hp a har t ht ht1
    have hsum : ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p =
        ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p :=
      Finset.sum_congr rfl fun j _ => by rw [hCj j]
    rw [hC0, hd, hsum] at h
    exact h.trans (pow_le_pow_left₀ (mul_nonneg hA₀ ht.le)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS0) ht.le) 2)

end Core

end Analysis

namespace Analysis

section Branch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointRadialTangentContinuity_JointRadialColumnExpansion :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [jointRadialTangentContinuity_JointRadialColumnExpansion (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **Centre-uniform radial column expansion of the two-form heat kernel.** Let `B` be a
diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of
pairs inside the domain of `B`, and `C p a j` a family of two-form coefficient sections,
jointly smooth in `((p, a), q)` over `D`, whose uncut Gaussian polynomial with the branch
energy of `B.fixed p` has exactly its last source as heat residual on `D`, and which at
the centre agrees with the radial heat coefficients of `f.symmL ℝ p a` for a
trivialization `f` of the bundle of two-forms over the first factor of `D`. Then for every
order `N ≥ 6` there are a neighbourhood `U` of `c` and a constant `A` such that for every
`p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two the radial
coefficients `U_j b (p)`, `j ≤ N`, are bounded by `A`, and the diagonal heat kernel column
`K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ N} t^j U_j b (p)` by at most `A * t` in the
fibre metric, for all `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_diagonal_radial_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hfD : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (hagree : ∀ p, (p, p) ∈ D → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
      C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p)
    (N : ℕ) (hN : 6 ≤ N) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 :=
  exists_uniform_radial_column_expansion_of_joint_column_expansion3 g o C hC f hfD hagree N
    (exists_uniform_twoFormHeatKernel_diagonal_column_expansion3 g o hEnorm B hD hcD hDB C hC hR N hN)

end Branch

end Analysis

end PortJointRadialColumnExpansion


section PortDeRhamSignatureFormula
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis

section JointPackage
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private instance columnTangentFiberBundle_DeRhamSignatureFormula : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance columnTangentVectorBundle_DeRhamSignatureFormula : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance columnTangentSmoothVectorBundle_DeRhamSignatureFormula :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance columnModelFormFinite (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance columnModelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E

private abbrev actualCov_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) :=
  metricTwoFormCurvaturePotential g

/-- The finite Gaussian polynomial of two-form sections, with the model norm on the fibres. -/
private abbrev gaussPolyE_DeRhamSignatureFormula (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) :
    ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleGaussianPolynomial d en A N s

/-- The exact last-source residual identity of a finite two-form Gaussian polynomial at a
point and a time, with the model norm on the fibres. -/
private def ResidualE_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) : Prop :=
  deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (bundleGaussianPolynomial d en A N s) q -
        metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
    (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
        metricTwoFormCurvaturePotential g q (A N q))

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The joint coefficients of the common branch, as a family in the centre. -/
private abbrev jointC_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleHeatCoefficientInCoordinates (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    g (actualCov_DeRhamSignatureFormula g) (actualPotential_DeRhamSignatureFormula g)
    (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (fun q => (e (B.inv (p, q))).2)
    (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
      paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
    (T p) a n

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem gaussPoly_eq_gaussPolyE_DeRhamSignatureFormula (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) :
    bundleGaussianPolynomial (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
      d en A N = gaussPolyE_DeRhamSignatureFormula d en A N := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem residualE_of_raw_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M)
    (h : deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N r q) s -
        (rawBundleConnLap g (actualCov_DeRhamSignatureFormula g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s) q -
          actualPotential_DeRhamSignatureFormula g q (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov_DeRhamSignatureFormula g) (A N) q - actualPotential_DeRhamSignatureFormula g q (A N q))) :
    ResidualE_DeRhamSignatureFormula g d en A N s q := by
  rw [gaussPoly_eq_gaussPolyE_DeRhamSignatureFormula] at h
  exact h

/-- From the clauses of the joint residual package: on a smaller open neighbourhood of
`(c, c)` the joint coefficients form an abstract jointly smooth family with the exact uncut
residual and with the actual radial coefficients as centre values. -/
private theorem exists_abstract_joint_coefficients_DeRhamSignatureFormula
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hce : c ∈ e.baseSet)
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (hDf : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hgerm : ∀ p : M, (p, p) ∈ D → ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      T p q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q)
    (hsm : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, jointC_DeRhamSignatureFormula g hEnorm B e T z.1.1 z.1.2 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hres : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
          (branchEnergy g (B.fixed z.1)) (jointC_DeRhamSignatureFormula g hEnorm B e T z.1 a) N r z.2) s -
        (rawBundleConnLap g (actualCov_DeRhamSignatureFormula g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC_DeRhamSignatureFormula g hEnorm B e T z.1 a) N s) z.2 -
          actualPotential_DeRhamSignatureFormula g z.2 (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC_DeRhamSignatureFormula g hEnorm B e T z.1 a) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov_DeRhamSignatureFormula g) (jointC_DeRhamSignatureFormula g hEnorm B e T z.1 a N) z.2 -
          actualPotential_DeRhamSignatureFormula g z.2 (jointC_DeRhamSignatureFormula g hEnorm B e T z.1 a N z.2))) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧ D' ⊆ B.dom ∧
      (∀ z ∈ D', z.1 ∈ f.baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE_DeRhamSignatureFormula g (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1)) (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p) := by
  let Z : Set M := (zeroSection E (TangentSpace I)) ⁻¹' B.hom.source
  have hZ : IsOpen Z := B.hom.open_source.preimage
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I)).continuous
  have hcZ : c ∈ Z := B.zero_mem
  let D' : Set (M × M) := D ∩ ((Z ∩ e.baseSet) ×ˢ univ)
  have hD' : IsOpen D' := hD.inter ((hZ.inter e.open_baseSet).prod isOpen_univ)
  refine ⟨D', hD', ⟨hcD, ⟨hcZ, hce⟩, mem_univ _⟩, fun z hz => hDB hz.1,
    fun z hz => hDf z hz.1, jointC_DeRhamSignatureFormula g hEnorm B e T, fun j => (hsm j).mono fun z hz => hz.1,
    ?_, ?_⟩
  · intro z hz a N s hs
    exact residualE_of_raw_DeRhamSignatureFormula g _ _ _ N s z.2 (hres z hz.1 a N s hs)
  · intro p hp a j
    have hp0 : (0 : E) ∈ (B.fixed p).hom.source := hp.2.1.1
    exact (IndexTheory.bundleHeatCoefficientInCoordinates_diagonalBranch_eventuallyEq (p := p) g
      hEnorm B e f hp.2.1.2 (hDf (p, p) hp.1) hp0 (T p) (hgerm p hp.1) a j).self_of_nhds

/-- The abstract family for the actual joint coefficients of the standard diagonal branch,
the tangent trivialization and the two-form trivialization at the base point. -/
private theorem exists_abstract_actual_joint_coefficients_DeRhamSignatureFormula
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧
      D' ⊆ (standardDiagonalInverseBranch g hEnorm c).dom ∧
      (∀ z ∈ D', z.1 ∈ (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE_DeRhamSignatureFormula g (Module.finrank ℝ E)
            (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
            (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          C p a j p = radialHeatCoefficientSection g p j
            ((trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).symmL ℝ p a) p) := by
  obtain ⟨D, hD, hcD, hDB, hDf, T, -, -, hgerm, -, -, hsm, -, -, -, -, hR⟩ :=
    exists_radial_alternating_heat_coefficients_joint_residual g hEnorm c
      (standardDiagonalInverseBranch g hEnorm c) (trivializationAt E (TangentSpace I) c)
      (mem_baseSet_trivializationAt E (TangentSpace I) c) 2
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c)
      (mem_baseSet_trivializationAt _ _ c) (actualPotential_DeRhamSignatureFormula g) (actualPotential_DeRhamSignatureFormula g).contMDiff
  exact exists_abstract_joint_coefficients_DeRhamSignatureFormula g hEnorm _ _
    (mem_baseSet_trivializationAt E (TangentSpace I) c) _ hD hcD hDB hDf T hgerm hsm hR

end JointPackage

section Branch
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev columnTangentContinuity_DeRhamSignatureFormula :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [columnTangentContinuity_DeRhamSignatureFormula (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance branchCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance branchTwoFormFinite (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance branchMeasurable : MeasurableSpace M := borel M
private local instance branchBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [columnTangentContinuity_DeRhamSignatureFormula (I := I) (M := M)] in
private theorem residualE_iff_DeRhamSignatureFormula (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) :
    ResidualE_DeRhamSignatureFormula g d en A N s q ↔
      deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial d en A N s) q -
            metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
            metricTwoFormCurvaturePotential g q (A N q)) := Iff.rfl

/-- **Centre-uniform column expansion for the actual coefficients (Riemannian instance
form).** For every centre `c` there are a neighbourhood `U` of `c` and a constant `A` such
that for every `p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two,
the radial heat coefficients `U_j b (p)`, `j ≤ 6`, are bounded by `A`, and the diagonal
heat-kernel column `K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j b (p)` by at
most `A * t` in the fibre metric, for `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ 6, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  obtain ⟨D, hD, hcD, hDB, hDf, C, hC, hR, hagree⟩ :=
    exists_abstract_actual_joint_coefficients_DeRhamSignatureFormula g hEnorm c
  exact exists_uniform_twoFormHeatKernel_diagonal_radial_column_expansion3 g o hEnorm
    (standardDiagonalInverseBranch g hEnorm c) hD hcD hDB C hC
    (fun z hz a N s hs => (residualE_iff_DeRhamSignatureFormula g _ _ _ N s z.2).mp (hR z hz a N s hs)) _ hDf hagree
    6 le_rfl

end Branch

section Adapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Instance adapter (as in `IndexTheory.Analysis.RadialHeatColumnExpansion`, where it is
private): a statement about a smooth Riemannian metric on a compact manifold may be proved
with the Riemannian bundle structure, the Riemannian distance and its completeness available
as instances. -/
private theorem columnExpansion_of_riemannianBundle_instances_DeRhamSignatureFormula
    (g : SmoothRiemannianMetric I M) {motive : Prop}
    (h : ∀ [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
      [IsRiemannianManifold I M] [CompleteSpace M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)],
      IsMetricNorm g → motive) : motive := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact h hEnorm

end Adapter

section Plain
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Centre-uniform column expansion of the two-form heat kernel.** On a compact oriented
Riemannian three-manifold, every centre `c` has a neighbourhood `U` and a constant `A` such
that for every `p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two,
the radial heat coefficients `U_j b (p)`, `j ≤ 6`, are bounded by `A`, and the diagonal
heat-kernel column `K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j b (p)` by at
most `A * t` in the fibre metric, for `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_radial_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ 6, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel3 g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  exact columnExpansion_of_riemannianBundle_instances_DeRhamSignatureFormula g fun hEnorm =>
    exists_uniform_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm3 g o hEnorm c

end Plain

end Analysis

end PortDeRhamSignatureFormula

end IndexTheory
