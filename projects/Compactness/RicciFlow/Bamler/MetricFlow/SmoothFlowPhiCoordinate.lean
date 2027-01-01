/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowQuantile
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# The heat equation in `Φ`-coordinates for static metrics

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
Property (6), static case; the computation in the proof of [7, Theorem 4.1].

Let `U(r, x)` be the static heat evolution of `Φ ∘ f` (`staticPhiEvolution`). Then
`W = √(r + c) Φ⁻¹(U)` (`staticPhiCoordinate`) satisfies
`∂_r W = Δ W - (W / (2(r + c))) (|∇W|² - 1)` at positive times. This file proves this and the
related identities:
- `hasDerivAt_staticPhiEvolution`: `∂_r U = Δ_g U` at `r > 0`, from DifferentialGeometry's
  spectral heat flow;
- `normGradSqFun_const_mul_quantile`: `|∇(a Φ⁻¹(U))|² = a² ((Φ⁻¹)'(U))² |∇U|²`;
- `laplacian_const_mul_quantile`:
  `Δ(a Φ⁻¹(U)) = a ((Φ⁻¹)'(U) ΔU + (Φ⁻¹)''(U) |∇U|²)`;
- `hasDerivAt_staticPhiCoordinate`, `deriv_staticPhiCoordinate`: the transformed equation;
- `contMDiffOn_staticPhiEvolution_joint`, `contMDiffOn_staticPhiCoordinate_joint`: joint
  smoothness of `U` and `W` at positive times.

The second derivative of the quantile is `(Φ⁻¹)'' = (Φ⁻¹/2) ((Φ⁻¹)')²`, because
`Φ''(z) = -(z/2) Φ'(z)`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

/-- The derivative of the reciprocal Gaussian density: `ψ'(z) = (z/2) ψ(z)`. -/
theorem hasDerivAt_quantileSlope (z : ℝ) :
    HasDerivAt quantileSlope (z / 2 * quantileSlope z) z := by
  have hd : HasDerivAt gaussianDensity (-(z / 2) * gaussianDensity z) z := by
    unfold gaussianDensity
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-(2 * z) / 4) z := by
      simpa using ((hasDerivAt_pow 2 z).neg).div_const 4
    have h2 := (h1.exp).const_mul (Real.sqrt (4 * Real.pi))⁻¹
    convert h2 using 1
    ring
  have h := (hasDerivAt_inv (gaussianDensity_pos z).ne').comp z hd
  have hfun : quantileSlope = (fun y : ℝ => y⁻¹) ∘ gaussianDensity := rfl
  rw [hfun]
  convert h using 1
  have := (gaussianDensity_pos z).ne'
  simp only [Function.comp_apply]
  field_simp

/-- The second derivative of the quantile: `(Φ⁻¹)'' = (Φ⁻¹/2) ((Φ⁻¹)')²` on `(0, 1)`. -/
theorem hasDerivAt_deriv_gaussianQuantileReal {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv gaussianQuantileReal)
      (gaussianQuantileReal p / 2 * quantileSlope (gaussianQuantileReal p) ^ 2) p := by
  have hq := hasDerivAt_gaussianQuantileReal hp
  have hcomp := (hasDerivAt_quantileSlope (gaussianQuantileReal p)).comp p hq
  have heq : deriv gaussianQuantileReal =ᶠ[𝓝 p] quantileSlope ∘ gaussianQuantileReal := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with y hy
    exact deriv_gaussianQuantileReal hy
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [quantileSlope]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- At positive times the `Φ`-evolution is the spectral heat flow of `Φ ∘ f`. -/
theorem staticPhiEvolution_eq_scalarHeatFlow (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (x : M) :
    staticPhiEvolution g s f r x =
      scalarHeatFlow g (continuousToL2 g (continuous_gaussianProfile.comp hf)) r x := by
  rw [staticPhiEvolution, integral_staticHeatKernel_eq_scalarHeatFlow g (by linarith) _ x,
    add_sub_cancel_left]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The Laplacian of a smooth function does not depend on the smoothness proof. -/
theorem laplacian_congr (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ}
    (h₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) (h₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂) (h : f₁ = f₂) (x : M) :
    ΔG (I := I) g ⟨f₁, h₁⟩ x = ΔG (I := I) g ⟨f₂, h₂⟩ x := by
  subst h
  rfl

/-- **The heat equation.** At positive times `∂_r U = Δ_g U`. -/
theorem hasDerivAt_staticPhiEvolution (g : SmoothRiemannianMetric I M) (s : ℝ) {f : M → ℝ}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) (x : M) :
    HasDerivAt (fun r' => staticPhiEvolution g s f r' x)
      (ΔG (I := I) g ⟨staticPhiEvolution g s f r, contMDiff_staticPhiEvolution g s hf hr⟩ x)
      r := by
  set u₀ := continuousToL2 g (continuous_gaussianProfile.comp hf)
  have hheat := scalarHeatFlow_isHeatOnStationary g u₀ (a := r / 2) (b := r + 1)
    (by linarith) (by linarith)
  have heq := hheat.equation r ⟨by linarith, by linarith⟩ x
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarHeatFlow g u₀ r) :=
    scalarHeatFlow_slice_contMDiff g u₀ (a := r / 2) (b := r + 1) (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩
  have hfun : staticPhiEvolution g s f r = scalarHeatFlow g u₀ r :=
    funext (staticPhiEvolution_eq_scalarHeatFlow g s hf hr)
  have hlap : laplacianAt (I := I) (stationaryMetricFamily (I := I) (M := M) g) r
      (scalarHeatFlow g u₀ r) x =
      ΔG (I := I) g ⟨staticPhiEvolution g s f r, contMDiff_staticPhiEvolution g s hf hr⟩ x := by
    rw [laplacian_congr g _ hsm hfun x, ← laplacian_levi_eq g hsm x]
    rfl
  simp only [zero_mul, add_zero, hlap] at heq
  refine heq.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with r' hr'
  exact staticPhiEvolution_eq_scalarHeatFlow g s hf hr' x

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The gradient vector field of a smooth function is differentiable as a section. -/
theorem mdifferentiableAt_gradientFun (g : SmoothRiemannianMetric I M) {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (x : M) :
    MDiffAt (T% fun y : M => gradientFun (I := I) g F y) x :=
  (gradFun_contMDiff_total g hF x).mdifferentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- `|∇(a Φ⁻¹(U))|² = a² ((Φ⁻¹)'(U))² |∇U|²` at a point where `U ∈ (0, 1)`. -/
theorem normGradSqFun_const_mul_quantile (g : SmoothRiemannianMetric I M) (a : ℝ) {U : M → ℝ}
    {x : M} (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) U x) (hx : U x ∈ Ioo (0 : ℝ) 1) :
    normGradSqFun (I := I) g (fun y => a * gaussianQuantileReal (U y)) x =
      a ^ 2 * quantileSlope (gaussianQuantileReal (U x)) ^ 2 * normGradSqFun (I := I) g U x := by
  have hq : DifferentiableAt ℝ gaussianQuantileReal (U x) :=
    (hasDerivAt_gaussianQuantileReal hx).differentiableAt
  have hqU : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => gaussianQuantileReal (U y)) x :=
    hq.comp_mdifferentiableAt hU
  rw [normGradSqFun_const_mul g a hqU]
  have hgrad : gradFun (I := I) g (fun y => gaussianQuantileReal (U y)) x =
      deriv gaussianQuantileReal (U x) • gradFun (I := I) g U x := gradFun_comp g hq hU
  change a ^ 2 * g.inner x (gradFun (I := I) g (fun y => gaussianQuantileReal (U y)) x)
      (gradFun (I := I) g (fun y => gaussianQuantileReal (U y)) x) = _
  rw [hgrad, deriv_gaussianQuantileReal hx]
  simp only [map_smul, smul_apply, smul_eq_mul, normGradSqFun_def]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- The Laplacian of `a Φ⁻¹(U)` for smooth `U` with values in `(0, 1)`:
`Δ(a Φ⁻¹(U)) = a ((Φ⁻¹)'(U) ΔU + (Φ⁻¹)''(U) |∇U|²)`. -/
theorem laplacian_const_mul_quantile (g : SmoothRiemannianMetric I M) (a : ℝ) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) ∞ U) (hmem : ∀ y, U y ∈ Ioo (0 : ℝ) 1)
    (hW : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => a * gaussianQuantileReal (U y)) (x : M) :
    ΔG (I := I) g ⟨fun y => a * gaussianQuantileReal (U y), hW⟩ x =
      a * (quantileSlope (gaussianQuantileReal (U x)) * ΔG (I := I) g ⟨U, hU⟩ x +
        gaussianQuantileReal (U x) / 2 * quantileSlope (gaussianQuantileReal (U x)) ^ 2 *
          normGradSqFun (I := I) g U x) := by
  have hqU : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => gaussianQuantileReal (U y) :=
    contMDiff_gaussianQuantileReal_comp hU hmem
  rw [← laplacian_levi_eq g hW x, ← laplacian_levi_eq g hU x]
  have hsmul : (fun y => a * gaussianQuantileReal (U y)) =
      a • fun y => gaussianQuantileReal (U y) := rfl
  rw [hsmul, laplacian_const_smul _ g a (fun y => (hqU y).mdifferentiableAt (by simp))
    (mdifferentiableAt_gradientFun g hqU x)]
  have hx := hmem x
  rw [laplacian_comp_of_eventually_differentiable _ g
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun z hz =>
      (hasDerivAt_gaussianQuantileReal hz).differentiableAt)
    (hasDerivAt_deriv_gaussianQuantileReal hx).differentiableAt
    (Filter.Eventually.of_forall fun y => (hU y).mdifferentiableAt (by simp))
    (mdifferentiableAt_gradientFun g hU x),
    deriv_gaussianQuantileReal hx, (hasDerivAt_deriv_gaussianQuantileReal hx).deriv]
  rfl

variable [ConnectedSpace M]

/-- The time derivative of the `Φ`-coordinate evolution at positive times. -/
theorem hasDerivAt_staticPhiCoordinate (g : SmoothRiemannianMetric I M) (s : ℝ) {f : M → ℝ}
    (hf : Continuous f) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) (x : M) :
    HasDerivAt (fun r' => staticPhiCoordinate g s f c r' x)
      (gaussianQuantileReal (staticPhiEvolution g s f r x) / (2 * Real.sqrt (r + c)) +
        Real.sqrt (r + c) * (quantileSlope (gaussianQuantileReal (staticPhiEvolution g s f r x)) *
          ΔG (I := I) g ⟨staticPhiEvolution g s f r, contMDiff_staticPhiEvolution g s hf hr⟩ x))
      r := by
  have hrc : r + c ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r' => Real.sqrt (r' + c)) (1 / (2 * Real.sqrt (r + c))) r := by
    simpa using ((hasDerivAt_id r).add_const c).sqrt hrc
  have h2 := (hasDerivAt_gaussianQuantileReal (staticPhiEvolution_mem_Ioo g s hf r x)).comp r
    (hasDerivAt_staticPhiEvolution g s hf hr x)
  have h3 := h1.mul h2
  refine HasDerivAt.congr_deriv (f := fun r' => staticPhiCoordinate g s f c r' x) h3 ?_
  simp only [Function.comp_apply, quantileSlope]
  ring

/-- **The transformed heat equation.** At positive times,
`∂_r W = ΔW - (2(r + c))⁻¹ W (|∇W|² - 1)` for `W = √(r + c) Φ⁻¹(U)`. -/
theorem deriv_staticPhiCoordinate (g : SmoothRiemannianMetric I M) (s : ℝ) {f : M → ℝ}
    (hf : Continuous f) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r)
    (hW : ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiCoordinate g s f c r)) (x : M) :
    deriv (fun r' => staticPhiCoordinate g s f c r' x) r =
      ΔG (I := I) g ⟨staticPhiCoordinate g s f c r, hW⟩ x -
        (2 * (r + c))⁻¹ * (staticPhiCoordinate g s f c r x *
          (normGradSqFun (I := I) g (staticPhiCoordinate g s f c r) x - 1)) := by
  have hU := contMDiff_staticPhiEvolution g s hf hr
  have hmem := staticPhiEvolution_mem_Ioo g s hf r
  have hapos : 0 < Real.sqrt (r + c) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (r + c) ^ 2 = r + c := Real.sq_sqrt (by linarith)
  have hWfun : staticPhiCoordinate g s f c r =
      fun y => Real.sqrt (r + c) * gaussianQuantileReal (staticPhiEvolution g s f r y) := rfl
  have hWs : ContMDiff I 𝓘(ℝ, ℝ) ∞
      fun y => Real.sqrt (r + c) * gaussianQuantileReal (staticPhiEvolution g s f r y) :=
    hWfun ▸ hW
  rw [(hasDerivAt_staticPhiCoordinate g s hf hc hr x).deriv,
    laplacian_congr g hW hWs hWfun x,
    laplacian_const_mul_quantile g (Real.sqrt (r + c)) hU hmem hWs x, hWfun,
    normGradSqFun_const_mul_quantile g (Real.sqrt (r + c)) ((hU x).mdifferentiableAt (by simp))
      (hmem x)]
  rw [show (2 * (r + c))⁻¹ = (2 * Real.sqrt (r + c) ^ 2)⁻¹ by rw [ha2]]
  field_simp
  ring

omit [ConnectedSpace M] in
/-- Joint smoothness of the `Φ`-evolution at positive times. -/
theorem contMDiffOn_staticPhiEvolution_joint (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : Continuous f) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => staticPhiEvolution g s f p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  set u₀ := continuousToL2 g (continuous_gaussianProfile.comp hf)
  intro p hp
  have hr : 0 < p.1 := hp.1
  have hheat := scalarHeatFlow_isHeatOnStationary g u₀ (a := p.1 / 2) (b := p.1 + 1)
    (by linarith) (by linarith)
  have hopen : Ioo (p.1 / 2) (p.1 + 1) ×ˢ (univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlow g u₀ q.1 q.2) p :=
    (hheat.jointSmooth p ⟨⟨by linarith, by linarith⟩, mem_univ _⟩).contMDiffAt hopen
  refine (hat.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [prod_mem_nhds (lt_mem_nhds hr) univ_mem] with q hq
  exact staticPhiEvolution_eq_scalarHeatFlow g s hf hq.1 q.2

/-- Joint smoothness of the `Φ`-coordinate evolution at positive times. -/
theorem contMDiffOn_staticPhiCoordinate_joint (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => staticPhiCoordinate g s f c p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hr : 0 < p.1 := hp.1
  have hopen : Ioi (0 : ℝ) ×ˢ (univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Ioi_mem_nhds hr) univ_mem
  have hU := (contMDiffOn_staticPhiEvolution_joint g s hf p hp).contMDiffAt hopen
  have hmem := staticPhiEvolution_mem_Ioo g s hf p.1 p.2
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => gaussianQuantileReal (staticPhiEvolution g s f q.1 q.2)) p :=
    (contDiffOn_gaussianQuantileReal.contDiffAt
      (Ioo_mem_nhds hmem.1 hmem.2)).comp_contMDiffAt
        (f := fun q : ℝ × M => staticPhiEvolution g s f q.1 q.2) (x := p) hU
  have hsq : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => Real.sqrt (q.1 + c)) p :=
    ((Real.contDiffAt_sqrt (by linarith : p.1 + c ≠ 0)).comp p.1
      (contDiffAt_id.add contDiffAt_const)).comp_contMDiffAt contMDiffAt_fst
  exact (hsq.mul hq).contMDiffWithinAt

end Bamler.SmoothFlow

end
