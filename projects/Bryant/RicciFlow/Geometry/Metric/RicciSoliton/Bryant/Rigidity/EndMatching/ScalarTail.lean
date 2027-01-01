/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Shear
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Tracking

/-! # Exponential forcing and phase selection from angular isotropy -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open BryantComparison
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The genuine smooth comparison error and the scalar angular oscillation have identical
Cartesian jets on the end where the cutoff defining the ray profile is identically one. -/
theorem shellJetDecay_comparison_error
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖)) :
    ShellJetDecay ((difference g f C.scalarProfile_smooth : M → ℝ) ∘ C.chart) := by
  intro k
  obtain ⟨K, hK, a, ha, S, hS⟩ := hiso k
  refine ⟨K, hK, a, ha, max S (C.start + 3), ?_⟩
  intro x hx j hj
  have ht := (le_max_right ..).trans_lt hx
  have he : ((difference g f C.scalarProfile_smooth : M → ℝ) ∘ C.chart) =ᶠ[𝓝 x]
      (fun y => metricScalarAt g (C.chart y) - C.rayScalar ‖y‖) := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds ht)] with y hy
    change C.start + 3 < ‖y‖ at hy
    have hm : y ∈ C.chart.source := (C.source_iff y).mpr (by linarith)
    simp only [Function.comp_apply, difference_apply, C.potential_eq y hm,
      C.scalarProfile_eq hy.le]
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hS x ((le_max_left ..).trans_lt hx) j hj

/-- Along the basepoint ray the weighted Laplacian of the comparison error equals the
ordinary metric Laplacian since its potential derivative vanishes. -/
theorem weightedLaplacian_difference_ray {s : ℝ} (hst : C.start + 3 < s)
    (hR : metricScalarAt g (C.chart (s • north)) < 1) :
    let w := difference g f C.scalarProfile_smooth
    let p := C.chart (s • north)
    weightedLaplacian g (-f) w p = laplacian (LeviCivita g) g w p := by
  let w := difference g f C.scalarProfile_smooth
  let p := C.chart (s • north)
  have hz := C.difference_grad_ray hst hR
  have hgp : g.inner p (gradFun g f p) (gradFun g w p) = 0 :=
    (inner_gradFun_right g w p _).trans hz
  dsimp only
  rw [weightedLaplacian_apply, laplacian_levi_eq g w.contMDiff p]
  have hn : gradFun g (⇑(-f)) p = - gradFun g f p :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p)
  change ΔG g w p - g.inner p (gradFun g (⇑(-f)) p) (gradFun g w p) = _
  rw [hn, map_neg, neg_apply, hgp, neg_zero, sub_zero]
  rfl

private theorem residual_bound_algebra {L N A J d Q : ℝ}
    (hJ : 1 ≤ J) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hQ : 1 / 2 ≤ Q)
    (hL : |L| ≤ 4 * J * (d + d * J * (3 / 2 * J)))
    (hN₀ : 0 ≤ N) (hN : N ≤ 3 * (J * d ^ 2)) (hA₀ : 0 ≤ A) (hA : A ≤ 9 * d ^ 2) :
    |-L - N / Q - 2 * A| ≤ 34 * (J ^ 3 * d) := by
  have hJp : 0 ≤ J := by linarith
  have hQp : 0 < Q := by linarith
  have hJ₁ : J ≤ J ^ 3 := by simpa using pow_le_pow_right₀ hJ (show 1 ≤ 3 by decide)
  have hd₂ : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hJd : J * d ≤ J ^ 3 * d := mul_le_mul_of_nonneg_right hJ₁ hd
  have hdJ : d ≤ J * d := le_mul_of_one_le_left hd hJ
  have hL' : |L| ≤ 10 * (J ^ 3 * d) := by linarith only [hL, hJd]
  have hN' : N / Q ≤ 6 * (J ^ 3 * d) := by
    have hhalf : N / Q ≤ 2 * N := by
      rw [div_le_iff₀ hQp]
      nlinarith only [mul_nonneg hN₀ (sub_nonneg.mpr hQ)]
    have hNd := mul_le_mul_of_nonneg_left hd₂ hJp
    linarith only [hhalf, hN, hNd, hJd]
  have hA' : 2 * A ≤ 18 * (J ^ 3 * d) := by linarith only [hA, hd₂, hdJ, hJd]
  have htriangle := (abs_sub (-L - N / Q) (2 * A)).trans
    (add_le_add (abs_sub (-L) (N / Q)) (le_refl _))
  rw [abs_neg, abs_of_nonneg (div_nonneg hN₀ hQp.le),
    abs_of_nonneg (mul_nonneg (by norm_num) hA₀)] at htriangle
  linarith only [htriangle, hL', hN', hA']

/-- Exponential forcing at a ray point from the two Cartesian error derivatives,
polynomial metric bounds and intrinsic shear. -/
theorem scalarResidual_ray_bound (hsol : PositiveSolitonChart g f) {s J d : ℝ}
    (hst : C.start + 3 < s) (hR : metricScalarAt g (C.chart (s • north)) ≤ 1 / 2)
    (hJ : 1 ≤ J) (hDG : C.gramDerivativeNorm (s • north) ≤ J)
    (hco : ∀ v : Euc 4, ‖v‖ ^ 2 ≤ J * C.gram (s • north) v v)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hD : ‖fderiv ℝ ((difference g f C.scalarProfile_smooth : M → ℝ) ∘ C.chart) (s • north)‖ ≤ d)
    (hD₂ : ‖fderiv ℝ (fderiv ℝ ((difference g f C.scalarProfile_smooth : M → ℝ) ∘ C.chart))
      (s • north)‖ ≤ d)
    (hS : ∀ v w : TangentSpace I₄ (C.chart (s • north)),
      g.inner _ (gradFun g f (C.chart (s • north))) v = 0 →
      g.inner _ (gradFun g f (C.chart (s • north))) w = 0 →
      |C.tangentialShear (s • north) v w| ≤ d * √(g.inner _ v v) * √(g.inner _ w w)) :
    |scalarResidual (C.scalarProfile s) (deriv C.scalarProfile s)
      (deriv (deriv C.scalarProfile) s)| ≤ 34 * (J ^ 3 * d) := by
  let x := s • north
  let p := C.chart x
  let w := difference g f C.scalarProfile_smooth
  have hx : x ∈ C.chart.source := C.ray_mem (by linarith) norm_north
  have hJp : 0 ≤ J := by linarith
  have hR' : metricScalarAt g p < 1 := lt_of_le_of_lt hR (by norm_num)
  have hn : g.inner p (gradFun g f p) (gradFun g f p) = 1 - metricScalarAt g p := by
    linarith only [hsol.hamilton p]
  have hX₀ : gradFun g f p ≠ 0 := by
    intro h
    rw [h, map_zero] at hn
    linarith
  obtain ⟨q, b, hq, hq₂, hb, hX⟩ := exists_gradient_frame p hX₀
  rw [hn] at hq₂
  have hn' : C.normalVector x = b 0 := by
    rw [normalVector, ← hq₂, Real.sqrt_sq hq.le, hX, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  have hshear := C.shearEnergy_le b hb hX hn' hd hS
  rw [C.scalarResidual_ray hsol hst q hq b hb hX, C.weightedLaplacian_difference_ray hst hR']
  apply residual_bound_algebra hJ hd hd₁ (by linarith only [hR, hq₂])
  · apply (C.laplacian_bound hx hJp hco w).trans
    gcongr
    positivity [C.gramDerivativeNorm_nonneg x]
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · have hg (i : Fin 3) : dEval w p (b i.succ) ^ 2 ≤ J * d ^ 2 := by
      apply (C.unit_differential_bound hx hco w (b i.succ) (by simpa using hb i.succ i.succ)).trans
      gcongr
    exact (Finset.sum_le_sum (fun i _ => hg i)).trans_eq (by simp)
  · exact hshear.1
  · exact hshear.2

/-- The actual ray scalar solves the Bryant scalar equation with exponential error on a
normalized, polynomially controlled end with exponentially round Ricci and scalar data. -/
theorem expSmall_scalarResidual (hsol : PositiveSolitonChart g f)
    (hmetric : C.PolynomialMetricBounds)
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hshear : C.TangentialRicciSmall) (hlim : Tendsto C.rayScalar atTop (𝓝 0)) :
    ExpSmall (fun s => scalarResidual (C.scalarProfile s) (deriv C.scalarProfile s)
      (deriv (deriv C.scalarProfile) s)) := by
  obtain ⟨m, P, hP⟩ := hmetric
  obtain ⟨K, hK, a, ha, S, hS⟩ := hshear
  obtain ⟨L, hL, b, hb, T, hT⟩ := C.shellJetDecay_comparison_error hiso 2
  let d := fun s : ℝ => max K L * Real.exp (-min a b * s)
  have hd (s : ℝ) : 0 < d s := mul_pos (hK.trans_le (le_max_left ..)) (Real.exp_pos _)
  have hdexp : ExpSmall d := ⟨max K L, hK.trans_le (le_max_left ..), min a b, lt_min ha hb,
    Eventually.of_forall (fun s => (abs_of_pos (hd s)).le)⟩
  apply (hdexp.pow_mul (m * 3)).of_eventually_abs_le_mul (K := 34) (by norm_num)
  filter_upwards [eventually_gt_atTop (C.start + 3), eventually_gt_atTop P,
    eventually_gt_atTop S, eventually_gt_atTop T, eventually_ge_atTop (1 : ℝ),
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hdexp.tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with s hs hp hs₀ ht hs₁ hR hd₁
  have hspos : 0 < s := by linarith
  have hx : ‖s • north‖ = s := by simp [norm_smul, abs_of_pos hspos]
  have hmet := hP (s • north) (by simpa only [hx] using hp)
  rw [hx] at hmet
  have hL' : L * Real.exp (-b * s) ≤ d s := by
    unfold d
    gcongr
    · exact le_max_right ..
    · exact min_le_right ..
  have hK' : K * Real.exp (-a * s) ≤ d s := by
    unfold d
    gcongr
    · exact le_max_left ..
    · exact min_le_left ..
  have hj (j : ℕ) (hj : j ≤ 2) := hT (s • north) (by simpa only [hx] using ht) j hj
  have hd1 := hj 1 (by decide)
  have hd2 := hj 2 (by decide)
  rw [hx, norm_iteratedFDeriv_one] at hd1
  rw [hx, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hd2
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hspos.le _) (hd s).le), pow_mul]
  apply C.scalarResidual_ray_bound hsol hs (le_of_lt hR) (one_le_pow₀ hs₁) hmet.1 hmet.2
    (hd s).le hd₁.le (hd1.trans hL') (hd2.trans hL')
  intro v w hv hw
  have hh := hS (s • north) (by simpa only [hx] using hs₀) v w hv hw
  rw [hx] at hh
  exact hh.trans (by gcongr)

/-- The unique Bryant translation is selected from the intrinsic geometric data on the end. -/
theorem exists_unique_phase {B : ℝ → ℝ} (hB : ReferenceScalar B) (hsol : PositiveSolitonChart g f)
    (hmetric : C.PolynomialMetricBounds)
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hshear : C.TangentialRicciSmall)
    (hlead : Tendsto (fun s => s * C.rayScalar s) atTop (𝓝 (3 / 2 : ℝ)))
    (hslope : Tendsto (deriv C.scalarProfile) atTop (𝓝 0)) :
    ∃ c : ℝ, Tendsto (fun s => Function.invFunOn B (Ioi 0) (C.scalarProfile s) - s)
      atTop (𝓝 c) ∧ ExpSmall (fun s => C.scalarProfile s - B (s + c)) ∧
      ∀ e : ℝ, ExpSmall (fun s => C.scalarProfile s - B (s + e)) → e = c := by
  have hzero := tendsto_zero_of_mul_argument hlead
  have he : C.scalarProfile =ᶠ[atTop] C.rayScalar :=
    (eventually_ge_atTop (C.start + 3)).mono (fun _ hs => C.scalarProfile_eq hs)
  have hrange : ∀ᶠ s in atTop, C.scalarProfile s ∈ Ioo 0 1 := by
    filter_upwards [he, eventually_gt_atTop (0 : ℝ), hlead.eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)),
      hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s h hs hp hu
    rw [h]
    exact ⟨(mul_pos_iff_of_pos_left hs).mp hp, hu⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp hrange
  apply hB.scalarTracking S C.scalarProfile (C.scalarProfile_smooth.of_le (by decide)).contDiffOn
    (fun s hs => hS s hs.le) _ hslope (C.expSmall_scalarResidual hsol hmetric hiso hshear hzero)
  exact hlead.congr' (he.symm.mono (fun _ h => congrArg (_ * ·) h))

end BryantBlueprint.NormalEndChart
