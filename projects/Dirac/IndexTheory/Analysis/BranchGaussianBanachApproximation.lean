import IndexTheory.Analysis.FramedGaussianBanachApproximation
import IndexTheory.Analysis.TwoFormHeatShiftedInitialLimit
import IndexTheory.Analysis.TwoFormHeatKernelPairingContinuity
import IndexTheory.Analysis.BundleGaussianPolynomial
import DifferentialGeometry.Geometry.Exponential.NormalChartCompatibility
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Framed
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # Banach-valued Gaussian approximation on an exponential inverse branch

Let `B` be an inverse branch of the exponential map at `p` and `χ` a continuous
compactly supported cutoff with `χ p = 1` whose support lies in the branch
domain. The cut-off branch Gaussian
`χ(y) (4πs)^(-n/2) exp(-branchEnergy g B y / (2s))` is an approximate identity
at `p` as `s → 0⁺`:

* `tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem`,
  `tendsto_integral_branch_gaussian_smul_polynomial`: for continuous
  coefficients `A j` valued in one fixed Banach space,
  `∫ (χ G_s) • Σ_{j ≤ N} s^j • A j → A 0 p`;
* `eventually_integral_abs_cutoff_branch_gaussian_le_two`: `∫ |χ| G_s ≤ 2` for
  small positive `s`.

The cutoff is split by a bump function at `p`. Near `p` the branch energy is
half the squared radius of the orthonormal exponential chart, so the framed
Banach-valued theorem `tendsto_integral_manifold_gaussian_smul_polynomial`
applies. Away from `p` the branch energy is bounded below on the compact
support, so the Gaussian integral tends to zero.

On a compact oriented four-manifold this gives, for a Gaussian column
`P s = (4πs)^(-n/2) exp(-e/(2s)) Σ_{j ≤ N} s^j β_j` with `e` the branch energy on
the support of `χ` and `β_j = χ α_j`:

* `tendsto_integral_twoFormHeatKernel_branch_gaussian_column`: the static weak
  limit `∫ K(t, x, y) (P ε y) → K(t, x, p) (α_0 p)`;
* `exists_eventually_integral_fiberNorm_branch_gaussian_column_le`: an eventual
  bound of the fibrewise L¹ norm of `P ε`;
* `tendsto_twoFormHeat_shifted_branch_gaussian_column`: the shifted initial
  limit `(e^{-(t-ε)Δ} P ε)(x) → K(t, x, p) (α_0 p)`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis

/-- Off-diagonal Gaussian decay for Banach-valued integrands: if the energy is
bounded below by a positive constant wherever the weight is non-zero, the
Gaussian integral tends to zero. -/
private theorem branchApprox_gaussian_tail_tendsto_zero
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
private theorem branchApprox_heatKernel_eq_rpow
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

private theorem branchApprox_inv_eq_normalChart_of_norm_lt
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

private theorem branchApprox_energy_eq_framed_norm_sq
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    (hsmall : ‖B.inv q‖ < expMapC2Radius g p) :
    branchEnergy g B q = ‖(framedExpDiffeo g p).symm q‖ ^ 2 / 2 := by
  rw [branchEnergy, branchApprox_inv_eq_normalChart_of_norm_lt B hq hsmall]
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
private theorem branchApprox_center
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
private theorem branchApprox_energy_pos_of_ne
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
private theorem branchApprox_exists_pos_le_energy
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {K : Set M} (hK : IsCompact K)
    (hKB : K ⊆ B.dom) (hp : p ∉ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, c ≤ branchEnergy g B q := by
  apply hK.exists_forall_le' ((contMDiffOn_branchEnergy B).continuousOn.mono hKB)
  intro q hq
  apply branchApprox_energy_pos_of_ne B (hKB hq)
  intro hqp
  exact hp (hqp ▸ hq)

omit [T2Space (TangentBundle I M)] [CompleteSpace V] in
/-- A cut-off branch Gaussian times a continuous Banach-valued function is
integrable. -/
private theorem branchApprox_integrable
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
private theorem branchApprox_integrable_abs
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
  have h := branchApprox_integrable B hχ.abs hc' (by rw [hsupp]; exact hsub)
    (continuous_const : Continuous fun _ : M => (1 : ℝ)) c s
  simpa only [smul_eq_mul, mul_one] using h

/-- Near the centre the branch Gaussian is the Gaussian of the orthonormal
exponential chart, so the framed Banach-valued approximation applies. -/
private theorem branchApprox_near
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
      rw [branchApprox_heatKernel_eq_rpow hs0, norm_neg,
        branchApprox_energy_eq_framed_norm_sq B (hdom hy) (hsmall y hy)]
      rw [show -(‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2) / (2 * s) =
        -‖(framedExpDiffeo g p).symm y‖ ^ 2 / (4 * s) by ring]
    rw [hG]
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_smul]

omit [T2Space (TangentBundle I M)] [CompleteSpace V] in
/-- Away from the centre the branch Gaussian integral tends to zero. -/
private theorem branchApprox_tail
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
  obtain ⟨c, hcpos, hgap⟩ := branchApprox_exists_pos_le_energy B hc hdom hp
  have hFc : Continuous (fun y => ‖χ y‖ * ∑ j ∈ Finset.range (N + 1), ‖A j y‖) :=
    hχ.norm.mul (continuous_finsetSum _ (fun j hj =>
      (hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm))
  have hFint : Integrable (fun y => ‖χ y‖ * ∑ j ∈ Finset.range (N + 1), ‖A j y‖)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    exact hFc.integrable_of_hasCompactSupport hc.norm.mul_right
  apply branchApprox_gaussian_tail_tendsto_zero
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
theorem tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem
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
  obtain ⟨hpdom, hinvp⟩ := branchApprox_center B hB0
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
  have hnear := branchApprox_near B N (fun y => ρ y * χ y) A hχ₀ hc₀
    (by rw [hρp.eq_of_nhds, hχp, one_mul])
    (fun q hq => (h₀W q hq).1.1)
    (fun q hq => by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using (h₀W q hq).1.2)
    (fun q hq => (h₀W q hq).2) hA
  have hχ₁p : (fun y => (1 - ρ y) * χ y) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hρp] with y hy
    simp only [hy, sub_self, zero_mul]
  have htail := branchApprox_tail B N (fun y => (1 - ρ y) * χ y) A hχ₁ hc₁
    (hs₁.trans hsub) (notMem_tsupport_iff_eventuallyEq.mpr hχ₁p) hA
  have hsum := hnear.add htail
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards with s
  have hSc : Continuous (fun y => ∑ j ∈ Finset.range (N + 1), s ^ j • A j y) :=
    continuous_finsetSum _ (fun j hj =>
      (hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_smul (s ^ j))
  rw [← integral_add
    (branchApprox_integrable B hχ₀ hc₀ (hs₀.trans hsub) hSc
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) s)
    (branchApprox_integrable B hχ₁ hc₁ (hs₁.trans hsub) hSc
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) s)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← add_smul]
  congr 1
  ring

/-- **Banach-valued Gaussian approximation on an exponential inverse branch**,
with the star-convex branch condition on the support of the cutoff. -/
theorem tendsto_integral_branch_gaussian_smul_polynomial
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
  exact tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem B hB0 N χ A hχ hc hχp
    (fun q hq => by
      obtain ⟨U', -, -, -, hqU⟩ := hs q hq
      exact hqU.1) hA

/-- The total mass of the cut-off branch Gaussian is eventually at most two. -/
theorem eventually_integral_abs_cutoff_branch_gaussian_le_two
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
  have hlim := tendsto_integral_branch_gaussian_smul_polynomial B 0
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

private theorem branchColumn_fiberNorm_eq_norm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ u, Real.sqrt (D.inner u u) = ‖e u‖ := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun u => ?_⟩
  rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem branchColumn_fiberNorm_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (c : ℝ) (v : V) :
    Real.sqrt (D.inner (c • v) (c • v)) = |c| * Real.sqrt (D.inner v v) := by
  obtain ⟨e, he⟩ := branchColumn_fiberNorm_eq_norm D
  rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]

private theorem branchColumn_fiberNorm_sum_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} (s : Finset ι)
    (v : ι → V) :
    Real.sqrt (D.inner (∑ j ∈ s, v j) (∑ j ∈ s, v j)) ≤
      ∑ j ∈ s, Real.sqrt (D.inner (v j) (v j)) := by
  obtain ⟨e, he⟩ := branchColumn_fiberNorm_eq_norm D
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
private theorem branchColumn_fiber_inner (x : M)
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
private theorem branchColumn_continuous_fiberNorm (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [branchColumn_fiber_inner]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] [T2Space M] in
/-- A polynomial in the time `s ∈ [0, 1]` with smooth form coefficients has a
fibre norm bounded uniformly in the time and in the point; a scalar factor
comes out with its absolute value. -/
private theorem branchColumn_pointwise_bound (N : ℕ) (α : ℕ → DifferentialForm I M 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (c : ℝ) (y : M),
      Real.sqrt ((twoFormMetricData g y).inner
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤ B * |c| := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y,
      Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (branchColumn_continuous_fiberNorm g (α j)).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (hC y (mem_univ y))⟩
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), |C j|,
    Finset.sum_nonneg (fun j _ => abs_nonneg _), fun s hs0 hs1 c y => ?_⟩
  have hsum : Real.sqrt ((twoFormMetricData g y).inner
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤
      ∑ j ∈ Finset.range (N + 1), |C j| := by
    refine (branchColumn_fiberNorm_sum_le (twoFormMetricData g y) (Finset.range (N + 1))
      (fun j => s ^ j • α j y)).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hj := branchColumn_fiberNorm_smul (twoFormMetricData g y) (s ^ j) (α j y)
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
      branchColumn_fiberNorm_smul (twoFormMetricData g y) c _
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
private abbrev branchColumnTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [branchColumnTangentContinuity (I := I) (M := M)]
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
private theorem branchColumn_form_eq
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
theorem tendsto_integral_twoFormHeatKernel_branch_gaussian_column
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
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
    Tendsto (fun ε => ∫ y, twoFormHeatKernel g o t ht x y (P ε y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p (α 0 p))) := by
  have hlim := tendsto_integral_branch_gaussian_smul_polynomial B N χ
    (fun j y => twoFormHeatKernel g o t ht x y (α j y)) hχ
    (HasCompactSupport.of_compactSpace χ) hχp hs
    (fun j _ => continuous_twoFormHeatKernel_apply g o t ht x (α j))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs0
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [hP s hs0 y, branchColumn_form_eq B N χ e he α β hβ s y]
    simp only [map_smul, map_sum]

/-- **L¹ bound of a branch Gaussian column.** The fibrewise L¹ norm of the column
is bounded for small positive times. -/
theorem exists_eventually_integral_fiberNorm_branch_gaussian_column_le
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
  obtain ⟨B₀, hB₀, hBb⟩ := branchColumn_pointwise_bound g N α
  have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  have hdom : tsupport χ ⊆ B.dom := fun q hq => by
    obtain ⟨U, -, -, -, hqU⟩ := hs q hq
    exact hqU.1
  refine ⟨B₀ * 2, ?_⟩
  filter_upwards [eventually_integral_abs_cutoff_branch_gaussian_le_two B χ hχ hc hχp hs,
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
    rw [← branchColumn_form_eq B N χ e he α β hβ s y, ← hP s hs0 y] at h
    rwa [abs_mul, abs_of_nonneg (hG0 y)] at h
  calc
    ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
        ∫ y, B₀ * (|χ y| * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s))))
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        ((branchApprox_integrable_abs B hχ hc hdom _ s).const_mul B₀)
        (Eventually.of_forall hpt)
    _ = B₀ * ∫ y, |χ y| * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B y / (2 * s)))
        ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
    _ ≤ B₀ * 2 := mul_le_mul_of_nonneg_left hmass hB₀

/-- **Shifted initial limit of a branch Gaussian column.** The heat flow of the
column at the moving time `t - ε` converges at every point to the heat-kernel
column at the centre applied to the leading coefficient. -/
theorem tendsto_twoFormHeat_shifted_branch_gaussian_column
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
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
        smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p (α 0 p))) :=
  tendsto_twoFormHeat_shifted_column g o P p (α 0 p) t ht x
    (tendsto_integral_twoFormHeatKernel_branch_gaussian_column g o B N χ e hχ hχp hs he
      α β hβ P hP t ht x)
    (exists_eventually_integral_fiberNorm_branch_gaussian_column_le g B N χ e hχ hχp hs he
      α β hβ P hP)

end TwoForm

end IndexTheory.Analysis
