/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitParallelLinesChildren
import DifferentialGeometry.Geometry.Metric.InfinitesimalDistance
import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity

/-! # Child (γ2): calibrated `1`-Lipschitz curves are gradient lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(the lines of the splitting coordinates are integral curves of their gradients).

`calibratedLineIntegralCurve` proves the frozen generic child
`CalibratedLineIntegralCurveStatement` (`CentredLimitParallelLinesChildren.lean`).

*Route (pointwise, no Rademacher).* Fix `σ₀`, `p = γ σ₀`, and normal coordinates `ψ` at `p`.
Near `p` the Riemannian distance is `d(p, q) = |ψ q|_{g_p}`
(`eventually_riemannianEDistOf_eq_normal_norm`), and `dψ_p = id`. With `w = ψ(γ(σ₀ + s))`:
`|w|_{g_p} ≤ |s|` (Lipschitz) and `⟨∇f(p), w⟩_{g_p} = s + o(s)` (calibration and the
derivative of `f ∘ ψ⁻¹` at `0`). Since `|∇f(p)| = 1`,
`|w - s ∇f(p)|² = |w|² - 2 s ⟨∇f, w⟩ + s² ≤ o(s²)`: the equality case of Cauchy–Schwarz in
quantitative form. So `ψ ∘ γ` has derivative `∇f(p)` at `σ₀`, and `γ = ψ⁻¹ ∘ (ψ ∘ γ)` has
derivative `∇f(γ σ₀)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **The quantitative equality case of Cauchy–Schwarz along a calibrated curve.** Let `B` be a
positive definite symmetric form on a finite-dimensional space, `B(V, V) = 1`, `Φ` differentiable
at `0` with derivative `B(V, ·)`. If a curve `u` with `u σ₀ = 0` satisfies
`B(u t, u t) ≤ (t - σ₀)²` and `Φ (u t) = Φ 0 + (t - σ₀)` near `σ₀`, then `u' (σ₀) = V`. -/
theorem hasDerivAt_of_calibratedQuadratic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hBs : ∀ v w, B v w = B w v) (hBp : ∀ v, v ≠ 0 → 0 < B v v) {V : F} (hV : B V V = 1)
    {Φ : F → ℝ} (hΦ : HasFDerivAt Φ (B V) 0) {u : ℝ → F} {σ₀ : ℝ} (hu0 : u σ₀ = 0)
    (hlen : ∀ᶠ t in 𝓝 σ₀, B (u t) (u t) ≤ (t - σ₀) ^ 2)
    (hcal : ∀ᶠ t in 𝓝 σ₀, Φ (u t) = Φ 0 + (t - σ₀)) :
    HasDerivAt u V σ₀ := by
  obtain ⟨c, hc, hcoer⟩ := B.isCoercive_of_posDef hBp
  set K : ℝ := c⁻¹ + 1 with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    linarith [inv_pos.2 hc]
  have hK : 0 < K := by linarith
  have hKc1 : K * c = 1 + c := by
    rw [hKdef, add_mul, inv_mul_cancel₀ hc.ne', one_mul]
  have hKc : 1 ≤ K ^ 2 * c := by
    calc (1 : ℝ) ≤ 1 + c := by linarith
      _ ≤ K * (1 + c) := by nlinarith
      _ = K ^ 2 * c := by rw [← hKc1]; ring
  have hnorm : ∀ᶠ t in 𝓝 σ₀, ‖u t‖ ≤ K * |t - σ₀| := by
    filter_upwards [hlen] with t ht
    have h1 : c * ‖u t‖ ^ 2 ≤ (t - σ₀) ^ 2 := by
      have := hcoer (u t)
      nlinarith
    have h2 : ‖u t‖ ^ 2 ≤ (K * |t - σ₀|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hKc (sq_nonneg ‖u t‖),
        mul_le_mul_of_nonneg_left h1 (sq_nonneg K)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hut : Tendsto u (𝓝 σ₀) (𝓝 0) := by
    have h0 : Tendsto (fun t => K * |t - σ₀|) (𝓝 σ₀) (𝓝 0) := by
      have hc0 : Continuous (fun t : ℝ => K * |t - σ₀|) := by fun_prop
      simpa using hc0.tendsto σ₀
    exact squeeze_zero_norm' hnorm h0
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hΦ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδpos : 0 < ε ^ 2 * c / (2 * K) := by positivity
  have hr := Asymptotics.isLittleO_iff.1 hlo hδpos
  filter_upwards [hut.eventually hr, hnorm, hlen, hcal] with t hr' hn hl hc'
  simp only [zero_add] at hr'
  rw [hu0, sub_zero, Real.norm_eq_abs]
  set w := u t
  set s := t - σ₀
  have hkey : s * B V w = s * s - s * (Φ w - Φ 0 - B V w) := by
    rw [hc']
    ring
  have hrabs : |Φ w - Φ 0 - B V w| ≤ ε ^ 2 * c / (2 * K) * (K * |s|) := by
    rw [← Real.norm_eq_abs]
    calc ‖Φ w - Φ 0 - B V w‖ ≤ ε ^ 2 * c / (2 * K) * ‖w‖ := hr'
      _ ≤ ε ^ 2 * c / (2 * K) * (K * |s|) := by gcongr
  have hexp : B (w - s • V) (w - s • V) = B w w - 2 * s * B V w + s ^ 2 := by
    simp only [map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, hBs w V, hV]
    ring
  have hsr : s * (Φ w - Φ 0 - B V w) ≤ |s| * |Φ w - Φ 0 - B V w| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hq : c * ‖w - s • V‖ ^ 2 ≤ c * (ε * |s|) ^ 2 := by
    calc c * ‖w - s • V‖ ^ 2 = c * ‖w - s • V‖ * ‖w - s • V‖ := by ring
      _ ≤ B (w - s • V) (w - s • V) := hcoer _
      _ = B w w - 2 * s * B V w + s ^ 2 := hexp
      _ ≤ 2 * (|s| * |Φ w - Φ 0 - B V w|) := by
        nlinarith [hl, hsr, hkey]
      _ ≤ 2 * (|s| * (ε ^ 2 * c / (2 * K) * (K * |s|))) := by gcongr
      _ = c * (ε * |s|) ^ 2 := by
        field_simp
  have h2 := le_of_mul_le_mul_left hq hc
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- **Child (γ2): calibrated `1`-Lipschitz curves are integral curves of the gradient**
(Bamler III line 7131). On a Riemannian manifold, if `|∇f| = 1` and `γ` is continuous,
`1`-Lipschitz for the Riemannian distance, with `f (γ σ) = f (γ 0) + σ`, then `γ` is an integral
curve of `∇f`. -/
theorem calibratedLineIntegralCurve : CalibratedLineIntegralCurveStatement.{u} := by
  intro d _ M _ _ _ _ g f hf hgrad γ hγ hlip hcal σ₀
  let _ : T2Space (TangentBundle (𝓡 d) M) := inferInstance
  set p := γ σ₀ with hp
  set ψ := normalChartAt (I := 𝓡 d) g p
  have hleft : ∀ q ∈ ψ.source, ψ.symm (ψ q) = q := fun q hq => normalChartAt_left_inv g p hq
  have hsymm0 : ψ.symm 0 = p := normalChartAt_symm_zero g p
  have hu0 : ψ p = 0 := normalChartAt_centre g p
  have hψs : ψ.source ∈ 𝓝 p := ψ.open_source.mem_nhds (normalChartAt_source g p)
  have hγt : Tendsto γ (𝓝 σ₀) (𝓝 p) := hγ.continuousAt.tendsto
  have hγev : ∀ᶠ t in 𝓝 σ₀, γ t ∈ ψ.source := hγt.eventually hψs
  have hdist : ∀ᶠ t in 𝓝 σ₀, riemannianEDistOf g p (γ t) =
      ENNReal.ofReal (Real.sqrt (g.inner p (ψ (γ t)) (ψ (γ t)))) :=
    hγt.eventually (eventually_riemannianEDistOf_eq_normal_norm g p)
  -- the derivative of `ψ⁻¹` at `0`
  have hψs0 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ.symm 0
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ.symm 0 :=
      ψ.symm.mdifferentiableAt one_ne_zero (zero_mem_normalChartAt_target g p)
    have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ.symm 0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
      mfderiv_normalChartAt_symm_zero g p
    have h := hmd.hasMFDerivAt
    rwa [hmf] at h
  -- the derivative of `f ∘ ψ⁻¹` at `0`
  set V := gradientFun g f p
  have hΦ : HasFDerivAt (f ∘ ψ.symm) (g.inner p V) 0 := by
    have hfp : HasMFDerivAt (𝓡 d) 𝓘(ℝ, ℝ) f (ψ.symm 0) (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f p) := by
      rw [hsymm0]
      exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    have h := hasMFDerivAt_iff_hasFDerivAt.1 (hfp.comp 0 hψs0)
    refine h.congr_fderiv ?_
    ext v
    exact (inner_gradientFun g f p v).symm
  have hlen : ∀ᶠ t in 𝓝 σ₀, g.inner p (ψ (γ t)) (ψ (γ t)) ≤ (t - σ₀) ^ 2 := by
    filter_upwards [hdist] with t ht
    have hle : riemannianEDistOf g p (γ t) ≤ ENNReal.ofReal |σ₀ - t| := hlip σ₀ t
    rw [ht, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at hle
    have hQ : 0 ≤ g.inner p (ψ (γ t)) (ψ (γ t)) := metric_inner_self_nonneg g p _
    calc g.inner p (ψ (γ t)) (ψ (γ t)) = Real.sqrt (g.inner p (ψ (γ t)) (ψ (γ t))) ^ 2 :=
          (Real.sq_sqrt hQ).symm
      _ ≤ |σ₀ - t| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      _ = (t - σ₀) ^ 2 := by rw [sq_abs]; ring
  have hcalc : ∀ᶠ t in 𝓝 σ₀, (f ∘ ψ.symm) (ψ (γ t)) = (f ∘ ψ.symm) 0 + (t - σ₀) := by
    filter_upwards [hγev] with t ht
    simp only [Function.comp_apply]
    rw [hleft _ ht, hsymm0, hp, hcal t, hcal σ₀]
    ring
  have hder : HasDerivAt (fun t => ψ (γ t)) V σ₀ :=
    hasDerivAt_of_calibratedQuadratic (F := EuclideanSpace ℝ (Fin d)) (g.inner p) (g.symm p)
      (g.pos p) (hgrad p) hΦ hu0 hlen hcalc
  have hmu : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun t => ψ (γ t)) σ₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight V) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hder.hasFDerivAt
  have hψs0' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ψ.symm (ψ (γ σ₀))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [← hp, hu0]
    exact hψs0
  have hcomp := hψs0'.comp σ₀ hmu
  have heq : γ =ᶠ[𝓝 σ₀] ψ.symm ∘ (fun t => ψ (γ t)) := by
    filter_upwards [hγev] with t ht
    exact (hleft _ ht).symm
  refine (hcomp.congr_of_eventuallyEq heq).congr_mfderiv ?_
  ext
  rfl

end RicciFlow.Bamler.Structure
