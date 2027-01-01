/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelWeakTranslationChildren
import RicciFlow.Analysis.Heat.Evolving.BochnerComponents
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity

/-! # The Hessian defect of a heat flow under Ricci flow, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50, proof, TeX lines 5367–5378
(`□ (∇y · ∇u'') = -2 ∇²y · ∇²u''` and the displayed three-line estimate). The frozen child
`RicciFlowHeatHessianDefectStatement E` (`Thm1550KernelWeakTranslationChildren.lean`) is proved
here (`ricciFlowHeatHessianDefect_of_children`) over four named children.

With `U = P_{t₀,·} f`, `A = ⟨∇y, ∇U⟩`, `B = P_{t₀,·}(⟨∇y_{t₀}, ∇f⟩)` and `F = A - B`
(`thm1550HHDDefect`), `ν_r = K(p, T; ·, r) dg_r`:

* `HeatHessianPairGreenStatement` (generic, compact Riemannian): the pairing is
  `∫ e (B - A) dg_{t₁}` (divergence theorem for `e U ∇y`).
* `HeatKernelDuhamelL1Statement` (generic heat kernel; shared with
  `RicciFlowHeatTranslationDefectStatement`): for `F` smooth on the closed slab,
  `∫ |F_{t₁}| dν_{t₁} ≤ ∫ |F_{t₀}| dν_{t₀} + ∫_{t₀}^{t₁} ∫ |□F| dν_r dr`.
* `RicciFlowHeatHessianBochnerStatement` (Ricci flow): `|□F| ≤ μ |∇²y|² + μ⁻¹ |∇²U|²` for every
  `μ > 0` (polarized Bochner identity `□F = -2 ⟨∇²y, ∇²U⟩`).
* `RicciFlowHeatHessianEnergyStatement` (Ricci flow): `∫∫ |∇²U|² dν ≤ ½ G₁²`.

The parent: `F_{t₀} = 0`, so `∫ |F_{t₁}| dν_{t₁} ≤ μ E + μ⁻¹ G₁²/2` for all `μ > 0`, hence
`≤ G₁ √(2E)` (`thm1550HHD_le_of_forall_pos`), and `|∫ e (B - A)| ≤ Λ ∫ |F_{t₁}| dν_{t₁}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The quantities -/

section Quantities

variable [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- The initial datum `⟨∇y_{t₀}, ∇f⟩_{g_{t₀}}` of `B`. -/
def thm1550HHDInitial (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : ℝ → M → ℝ) (f : M → ℝ)
    (t₀ : ℝ) : M → ℝ :=
  fun z => (g t₀).inner z (gradientFun (g t₀) (y t₀) z) (gradientFun (g t₀) f z)

/-- The mixed gradient `A_r = ⟨∇y_r, ∇U_r⟩_{g_r}`, `U = P_{t₀,·} f`. -/
def thm1550HHDMixed (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (y : ℝ → M → ℝ) (f : M → ℝ) (t₀ : ℝ) : ℝ → M → ℝ :=
  fun r x => (g r).inner x (gradientFun (g r) (y r) x)
    (gradientFun (g r) (kernelEvolution g K t₀ f r) x)

/-- The defect `F = A - B`, `B = P_{t₀,·}(⟨∇y_{t₀}, ∇f⟩)`. -/
def thm1550HHDDefect (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (y : ℝ → M → ℝ) (f : M → ℝ) (t₀ : ℝ) : ℝ → M → ℝ :=
  fun r x => thm1550HHDMixed g K y f t₀ r x -
    kernelEvolution g K t₀ (thm1550HHDInitial g y f t₀) r x

end Quantities

/-! ## The children -/

variable (E) in
/-- **Child (generic, compact Riemannian): the pairing by the divergence theorem.**
`thm1550HeatHessianDefectPair g K y e f t₀ t₁ = ∫ e (B - A) dg_{t₁}`.

*Route (80–120 lines).* As `parallelFieldIntegrationByParts`: the field `e U ∇y` on the closed
manifold has `∫ div = 0` (`integral_divergence_eq_zero_of_hasCompactSupport`), and
`div (e U ∇y) = e U Δy + U ⟨∇e, ∇y⟩ + e ⟨∇U, ∇y⟩` (`divergence_g_smoothSmul`,
`tangentSectionAction_mul`, `laplacian_levi_eq`); the `B` terms agree.

*Truth check.* `∫ (⟨∇e, ∇y⟩ + e Δy) U = ∫ div(e U ∇y) - ∫ e ⟨∇U, ∇y⟩ = -∫ e ⟨∇y, ∇U⟩`. On the
flat circle with `e = U = 1`: `∫ Δy = 0` and the right side is `0`. Integrability: all
integrands are continuous on a compact manifold. Verdict: true; generic. -/
def HeatHessianPairGreenStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (y : ℝ → M → ℝ)
    (e f : M → ℝ) (t₀ t₁ : ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y t₁) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K t₀ f t₁) →
    Continuous (kernelEvolution g K t₀ (thm1550HHDInitial g y f t₀) t₁) →
    thm1550HeatHessianDefectPair g K y e f t₀ t₁ =
      ∫ x, e x * -thm1550HHDDefect g K y f t₀ t₁ x ∂sliceVolume g t₁

variable (E) in
/-- **Child (generic heat kernel): the `L¹` Duhamel estimate.** Shared with
`RicciFlowHeatTranslationDefectStatement`. For an evolving heat kernel `K` on `[a, T]` (no Ricci
flow needed), `ν_r = K(p, T; ·, r) dg_r` and `F` smooth on `[t₀, t₁] × M`, `a ≤ t₀ < t₁ < T`:
`∫ |F_{t₁}| dν_{t₁} ≤ ∫ |F_{t₀}| dν_{t₀} + ∫_{t₀}^{t₁} ∫ |∂_r F - Δ_{g_r} F| dν_r dr`.

*Route (200–300 lines).* For fixed `x`, `φ(r) = P_{r,t₁}(F_r)(x)` is continuous on `[t₀, t₁]`
(`continuousOn_conjugate_moving_integral`, `φ(t₁) = F_{t₁}(x)`) with
`φ'(r) = P_{r,t₁}(□F_r)(x)` inside (`kernelEvolution_moving_hasDerivAt`); so
`F_{t₁}(x) = P_{t₀,t₁}F_{t₀}(x) + ∫ P_{r,t₁}(□F_r)(x) dr`, and `|P h| ≤ P |h|` (`positive`).
Integrate against `ν_{t₁}`: Tonelli and the reproduction `∫ P_{r,t₁}h dν_{t₁} = ∫ h dν_r`
(`composition`).

*Truth check.* `F` a heat flow: `□F = 0` and the bound is the contraction
`∫ |P F_{t₀}| dν_{t₁} ≤ ∫ |F_{t₀}| dν_{t₀}`. `F = r` (constant in space): `□F = 1`, both sides
`|t₁| ≤ |t₀| + (t₁ - t₀)`. Junk: `t₁ < T` keeps `ν_{t₁}` a kernel measure; the endpoints are
null for the time integral. Verdict: true; generic. -/
def HeatKernelDuhamelL1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a T : ℝ) (p : M),
    MetricFamilyLocallySmoothOn g a T → IsEvolvingHeatKernel g a T K →
    ∀ (F : ℝ → M → ℝ) (t₀ t₁ : ℝ), a ≤ t₀ → t₀ < t₁ → t₁ < T →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (Icc t₀ t₁ ×ˢ univ) →
    ∫⁻ x, ENNReal.ofReal |F t₁ x| ∂conjugateKernelMeasure g K T p t₁ ≤
      ∫⁻ x, ENNReal.ofReal |F t₀ x| ∂conjugateKernelMeasure g K T p t₀ +
        ∫⁻ r in Ioo t₀ t₁, ∫⁻ x, ENNReal.ofReal |deriv (fun q => F q x) r -
          sliceLaplacian g r (F r) x| ∂conjugateKernelMeasure g K T p r

variable (E) in
/-- **Child (Ricci flow): the polarized Bochner bound.** For a Ricci flow, a smooth heat solution
`y` on `[t₀, t₁]` and smooth `f`: at interior times, for every `μ > 0`,
`|□F| ≤ μ |∇²y|² + μ⁻¹ |∇²U|²`, `F = thm1550HHDDefect`.

*Route (250–350 lines).* `□B = 0` (`solvesContinuousData`). For `u± = y ± U` (heat solutions)
`□|∇u±|² = -2 |∇²u±|²` (`heat_gradient_sq_evolution`; the metric term cancels the Ricci term by
`IsRicciFlowOn.equation`); `A = ¼ (|∇u₊|² - |∇u₋|²)` (`gradientFun_add`), so
`□A = -½ (|∇²u₊|² - |∇²u₋|²) = -2 ⟨∇²y, ∇²U⟩` (additivity of `hessTensorAt`, bilinearity of
`inner0S`), and `2 |⟨a, b⟩| ≤ μ |a|² + μ⁻¹ |b|²`.

*Truth check.* Flat torus, `y = U` a fixed harmonic function: `∇²y` may be nonzero but
`□|∇y|² = -2|∇²y|²` is the classical Bochner formula on a flat manifold; `μ = 1` gives
`2|∇²y|² ≤ 2|∇²y|²`. Verdict: true. -/
def RicciFlowHeatHessianBochnerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ),
    RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J → IsEvolvingHeatKernel g a T K →
    ∀ (y : ℝ → M → ℝ) (f : M → ℝ) (t₀ t₁ : ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry y) (Icc t₀ t₁ ×ˢ univ) →
    (∀ t ∈ Icc t₀ t₁, ∀ x, HasDerivWithinAt (fun s => y s x) (sliceLaplacian g t (y t) x)
      (Icc t₀ t₁) t) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → a ≤ t₀ → t₀ < t₁ → t₁ < T →
    ∀ r ∈ Ioo t₀ t₁, ∀ μ : ℝ, 0 < μ → ∀ x,
      |deriv (fun q => thm1550HHDDefect g K y f t₀ q x) r -
          sliceLaplacian g r (thm1550HHDDefect g K y f t₀ r) x| ≤
        μ * normSq0S (g r) x 2 (hessTensorAt (g r) (y r) x) +
          μ⁻¹ * normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x)

variable (E) in
/-- **Child (Ricci flow): the Hessian energy of a heat flow.** For a Ricci flow and smooth `f`
with `|∇f|_{g_{t₀}} ≤ G₁`: `∫_{t₀}^{t₁} ∫ |∇²U|² dν_r dr ≤ ½ G₁²`, `U = P_{t₀,·} f`.

*Route (150–250 lines).* `kernelEvolution_gradient_deficit` at the pole with `t = T`:
`P_{t₀,T}(|∇f|²)(p) - |∇U_T|²(p) = ∫_{t₀}^{T} P_{r,T}(2 |∇²U|² + defect)(p) dr`, the defect
`∂_r g(∇U, ∇U) + 2 Ric(∇U, ∇U)` vanishes for a Ricci flow (`IsRicciFlowOn.equation`), and
`P_{t₀,T}(|∇f|²)(p) ≤ G₁²` (`mass`); restrict to `[t₀, t₁]`.

*Truth check.* Constant `f`: `0 ≤ ½ G₁²`. Linear `f` on a flat torus is not global; a static
flat flow and an eigenfunction `f` give the classical energy identity. Verdict: true. -/
def RicciFlowHeatHessianEnergyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (K : KernelFunction M) (a T : ℝ)
    (p : M), RicciFlow.Geometry.Flow.IsRicciFlowOn g J → Icc a T ⊆ J →
    IsEvolvingHeatKernel g a T K →
    ∀ (f : M → ℝ) (G₁ t₀ t₁ : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → a ≤ t₀ → t₀ ≤ t₁ → t₁ < T →
    (∀ z, (g t₀).inner z (gradientFun (g t₀) f z) (gradientFun (g t₀) f z) ≤ G₁ ^ 2) →
    ∫⁻ r in Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
        (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x))
        ∂conjugateKernelMeasure g K T p r ≤ ENNReal.ofReal (G₁ ^ 2 / 2)

/-! ## Elementary facts -/

/-- **Optimizing `μ`.** If `X ≤ μ α + μ⁻¹ β` for every `μ > 0`, with `α, β ≥ 0`, then
`X ≤ 2 √α √β`. -/
theorem thm1550HHD_le_of_forall_pos {X α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ μ : ℝ, 0 < μ → X ≤ μ * α + μ⁻¹ * β) :
    X ≤ 2 * Real.sqrt α * Real.sqrt β := by
  set sa := Real.sqrt α with hsa
  set sb := Real.sqrt β with hsb
  have hsa0 : 0 ≤ sa := Real.sqrt_nonneg α
  have hsb0 : 0 ≤ sb := Real.sqrt_nonneg β
  have hα' : α = sa ^ 2 := (Real.sq_sqrt hα).symm
  have hβ' : β = sb ^ 2 := (Real.sq_sqrt hβ).symm
  have key : ∀ δ : ℝ, 0 < δ → X ≤ 2 * sa * sb + δ * (sa + sb) := by
    intro δ hδ
    have h1 : 0 < sa + δ := by linarith
    have h2 : 0 < sb + δ := by linarith
    have hμ : 0 < (sb + δ) / (sa + δ) := div_pos h2 h1
    have hX := h _ hμ
    rw [inv_div] at hX
    have e1 : (sb + δ) / (sa + δ) * α ≤ (sb + δ) * sa := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1, hα']
      nlinarith [mul_nonneg (mul_nonneg h2.le hsa0) hδ.le]
    have e2 : (sa + δ) / (sb + δ) * β ≤ (sa + δ) * sb := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2, hβ']
      nlinarith [mul_nonneg (mul_nonneg h1.le hsb0) hδ.le]
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < ε / (sa + sb + 1) := div_pos hε (by linarith)
  refine (key _ hd).trans ?_
  have : ε / (sa + sb + 1) * (sa + sb) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- A Ricci flow on `J ⊇ [a, T]` is locally smooth on the closed slab `[a, T]`. -/
theorem thm1550HHD_metricSmooth {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {J : Set ℝ} {a T : ℝ}
    (hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hJ : Icc a T ⊆ J) :
    MetricFamilyLocallySmoothOn g a T := by
  intro z hz
  obtain ⟨U, hU, l, hl, hlg⟩ := hRF.metric_local_extension z ⟨hJ hz.1, hz.2⟩
  exact ⟨U, hU, l, hl, fun w hw hw' => hlg w hw ⟨hJ hw'.1, hw'.2⟩⟩

/-- `⟨∇y, ∇f⟩` is smooth for smooth `y`, `f`. -/
theorem thm1550HHD_contMDiff_inner_grad {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {y f : M → ℝ}
    (hy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ y) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun p =>
      g.inner p (gradientFun g y p) (gradientFun g f p) := by
  let gy : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯ :=
    gradG (I := 𝓘(ℝ, E)) g ⟨y, hy⟩
  refine (tangentSectionAction_contMDiff (I := 𝓘(ℝ, E)) gy hf).congr fun p => ?_
  exact (tangentSectionAction_eq_inner_grad_g (I := 𝓘(ℝ, E)) g ⟨f, hf⟩ gy p).symm

/-! ## The parent -/

/-- **`RicciFlowHeatHessianDefectStatement` over its four children.** -/
theorem ricciFlowHeatHessianDefect_of_children
    (hGr : HeatHessianPairGreenStatement.{u} E) (hDu : HeatKernelDuhamelL1Statement.{u} E)
    (hBo : RicciFlowHeatHessianBochnerStatement.{u} E)
    (hEn : RicciFlowHeatHessianEnergyStatement.{u} E) :
    RicciFlowHeatHessianDefectStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T p hRF hJ hK y e f Λ G₁ t₀ t₁ hy hyh he hf hΛ hG₁ hat₀ h01
    ht₁T hdom hgrad hfin
  have : BorelSpace M := ⟨rfl⟩
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have ht₀ : t₀ ∈ Ico a T := ⟨hat₀, h01.trans ht₁T⟩
  have hsub : Icc t₀ t₁ ×ˢ (univ : Set M) ⊆ Icc t₀ T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht₁T.le) subset_rfl
  have hgs := hg.contMDiffOn.mono (fun z (hz : z ∈ Icc t₀ t₁ ×ˢ (univ : Set M)) =>
    (⟨⟨hat₀.trans hz.1.1, hz.1.2.trans ht₁T.le⟩, hz.2⟩ : z ∈ Icc a T ×ˢ (univ : Set M)))
  -- slices of the smooth functions
  have hslice : ∀ {u : ℝ → M → ℝ}, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc t₀ t₁ ×ˢ univ) → ∀ r ∈ Icc t₀ t₁,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u r) := fun hu r hr =>
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun x => ⟨hr, mem_univ x⟩
  have hU := (hK.smoothInitial t₀ ht₀ f hf).mono hsub
  have hIn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (thm1550HHDInitial g y f t₀) :=
    thm1550HHD_contMDiff_inner_grad (g t₀) (hslice hy t₀ (left_mem_Icc.2 h01.le)) hf
  have hB := (hK.smoothInitial t₀ ht₀ _ hIn).mono hsub
  have hA := gradient_pairing_contMDiffOn_family g hgs y (kernelEvolution g K t₀ f) hy hU
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (thm1550HHDDefect g K y f t₀)) (Icc t₀ t₁ ×ˢ univ) := hA.sub hB
  have ht₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 h01.le
  have hFc : Continuous (thm1550HHDDefect g K y f t₀ t₁) := (hslice hF t₁ ht₁).continuous
  -- step 1: the pairing is `-∫ e F_{t₁} dg_{t₁}`
  have hpair := hGr M g K y e f t₀ t₁ he (hslice hy t₁ ht₁) (hslice hU t₁ ht₁)
    (hslice hB t₁ ht₁).continuous
  -- step 2: the Duhamel estimate, `F_{t₀} = 0`
  have hF0 : ∀ x, thm1550HHDDefect g K y f t₀ t₀ x = 0 := by
    intro x
    have hU0 : kernelEvolution g K t₀ f t₀ = f := funext (kernelEvolution_self g K t₀ f)
    simp only [thm1550HHDDefect, thm1550HHDMixed, thm1550HHDInitial, hU0,
      kernelEvolution_self, sub_self]
  have hduh := hDu M g K a T p hg hK _ t₀ t₁ hat₀ h01 ht₁T hF
  simp only [hF0, abs_zero, ENNReal.ofReal_zero, lintegral_zero, zero_add] at hduh
  -- step 3: the polarized Bochner bound and the two energies
  have hbo := hBo M g J K a T hRF hJ hK y f t₀ t₁ hy hyh hf hat₀ h01 ht₁T
  have hen := hEn M g J K a T p hRF hJ hK f G₁ t₀ t₁ hf hat₀ h01.le ht₁T hgrad
  set Ey : ℝ≥0∞ := ∫⁻ t in Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
    (normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x)) ∂conjugateKernelMeasure g K T p t with hEy
  set EU : ℝ≥0∞ := ∫⁻ t in Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
    (normSq0S (g t) x 2 (hessTensorAt (g t) (kernelEvolution g K t₀ f t) x))
    ∂conjugateKernelMeasure g K T p t with hEU
  set X : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |thm1550HHDDefect g K y f t₀ t₁ x|
    ∂conjugateKernelMeasure g K T p t₁ with hX
  have hHy := RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq g
    (uniqueDiffOn_Icc h01) hgs hy
  have hHU := RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq g
    (uniqueDiffOn_Icc h01) hgs hU
  have hsl : ∀ {Φ : ℝ × M → ℝ}, ContinuousOn Φ (Icc t₀ t₁ ×ˢ univ) → ∀ t ∈ Icc t₀ t₁,
      Continuous fun x => Φ (t, x) := fun hΦ t ht =>
    hΦ.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  have hHyc : ∀ t ∈ Icc t₀ t₁, Continuous fun x =>
      normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x) := fun t ht => hsl hHy.continuousOn t ht
  -- measurability of the Hessian energy of `y` in time
  have hmeas : AEMeasurable (fun t => ∫⁻ x, ENNReal.ofReal
      (normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x)) ∂conjugateKernelMeasure g K T p t)
      (volume.restrict (Ioo t₀ t₁)) := by
    have hc := hK.continuousOn_conjugate_moving_integral hg (hat₀.trans_lt (h01.trans ht₁T))
      le_rfl p (J := Icc t₀ t₁) (fun r hr => ⟨hat₀.trans hr.1, hr.2.trans ht₁T.le⟩)
      (fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x)) hHy.continuousOn
    have heq : ∀ t ∈ Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
        (normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x)) ∂conjugateKernelMeasure g K T p t =
        ENNReal.ofReal (∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x)
          ∂conjugateKernelMeasure g K T p t) := by
      intro t ht
      have : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
        hK.isProbabilityMeasure_conjugate (hat₀.trans ht.1) (ht.2.trans ht₁T.le) le_rfl p
      have hct := hHyc t ht
      rw [ofReal_integral_eq_lintegral_ofReal
        (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun x => normSq0S_nonneg _ _ _ _)]
    have hm : AEMeasurable (fun t => ENNReal.ofReal
        (∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x) ∂conjugateKernelMeasure g K T p t))
        (volume.restrict (Ioo t₀ t₁)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (heq t (Ioo_subset_Icc_self ht)).symm
  have hXμ : ∀ μ : ℝ, 0 < μ →
      X.toReal ≤ μ * Ey.toReal + μ⁻¹ * (G₁ ^ 2 / 2) := by
    intro μ hμ
    have hle : X ≤ ENNReal.ofReal μ * Ey + ENNReal.ofReal μ⁻¹ * EU := by
      refine hduh.trans ?_
      calc ∫⁻ r in Ioo t₀ t₁, ∫⁻ x, ENNReal.ofReal |deriv (fun q =>
              thm1550HHDDefect g K y f t₀ q x) r -
              sliceLaplacian g r (thm1550HHDDefect g K y f t₀ r) x|
              ∂conjugateKernelMeasure g K T p r
          ≤ ∫⁻ r in Ioo t₀ t₁, (ENNReal.ofReal μ * ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (y r) x)) ∂conjugateKernelMeasure g K T p r +
            ENNReal.ofReal μ⁻¹ * ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x))
              ∂conjugateKernelMeasure g K T p r) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            have hrc : r ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hr
            have hc1 := hHyc r hrc
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_add_left (f := fun x => ENNReal.ofReal μ *
                ENNReal.ofReal (normSq0S (g r) x 2 (hessTensorAt (g r) (y r) x)))
                ((ENNReal.measurable_ofReal.comp hc1.measurable).const_mul _)]
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul hμ.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hμ.le),
              ← ENNReal.ofReal_add (mul_nonneg hμ.le (normSq0S_nonneg _ _ _ _))
                (mul_nonneg (inv_nonneg.2 hμ.le) (normSq0S_nonneg _ _ _ _))]
            exact ENNReal.ofReal_le_ofReal (hbo r hr μ hμ x)
        _ = ENNReal.ofReal μ * (∫⁻ r in Ioo t₀ t₁, ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (y r) x)) ∂conjugateKernelMeasure g K T p r) +
            ENNReal.ofReal μ⁻¹ * (∫⁻ r in Ioo t₀ t₁, ∫⁻ x, ENNReal.ofReal
              (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x))
              ∂conjugateKernelMeasure g K T p r) := by
            rw [lintegral_add_left' (hmeas.const_mul _), lintegral_const_mul' _ _
              ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal μ * Ey + ENNReal.ofReal μ⁻¹ * EU := by
            gcongr
            · exact lintegral_mono_set Ioo_subset_Icc_self
            · exact lintegral_mono_set Ioo_subset_Icc_self
    have hEUle : EU ≤ ENNReal.ofReal (G₁ ^ 2 / 2) := hen
    have hfinU : EU ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEUle
    have hle' : X ≤ ENNReal.ofReal μ * Ey + ENNReal.ofReal μ⁻¹ * ENNReal.ofReal (G₁ ^ 2 / 2) :=
      hle.trans (by gcongr)
    have hrhs : ENNReal.ofReal μ * Ey + ENNReal.ofReal μ⁻¹ * ENNReal.ofReal (G₁ ^ 2 / 2) =
        ENNReal.ofReal (μ * Ey.toReal + μ⁻¹ * (G₁ ^ 2 / 2)) := by
      rw [ENNReal.ofReal_add (mul_nonneg hμ.le ENNReal.toReal_nonneg)
          (mul_nonneg (inv_nonneg.2 hμ.le) (by positivity)),
        ENNReal.ofReal_mul hμ.le, ENNReal.ofReal_mul (inv_nonneg.2 hμ.le),
        ENNReal.ofReal_toReal hfin]
    rw [hrhs] at hle'
    have hXt : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle'
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle'
    rwa [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hμ.le ENNReal.toReal_nonneg)
      (mul_nonneg (inv_nonneg.2 hμ.le) (by positivity)))] at this
  have hXb : X.toReal ≤ G₁ * Real.sqrt (2 * Ey.toReal) := by
    refine (thm1550HHD_le_of_forall_pos ENNReal.toReal_nonneg (by positivity) hXμ).trans
      (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Ey.toReal, Real.sqrt_div (sq_nonneg G₁) 2,
      Real.sqrt_sq hG₁]
    have h2p : 0 < Real.sqrt 2 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  -- step 4: `|∫ e F_{t₁} dg| ≤ Λ ∫ |F_{t₁}| dν_{t₁}`
  have hKint : Integrable (fun x => K p T x t₁ * |thm1550HHDDefect g K y f t₀ t₁ x|)
      (sliceVolume g t₁) :=
    hK.integrableEarlier t₁ T (hat₀.trans h01.le) ht₁T le_rfl p _ hFc.abs
  have hXeq : X.toReal = ∫ x, K p T x t₁ * |thm1550HHDDefect g K y f t₀ t₁ x|
      ∂sliceVolume g t₁ := by
    have hKpos : ∀ x, 0 < K p T x t₁ := fun x =>
      hK.positive t₁ T (hat₀.trans h01.le) ht₁T le_rfl p x
    have hKm : AEMeasurable (fun x => ENNReal.ofReal (K p T x t₁)) (sliceVolume g t₁) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hK.integrableEarlier t₁ T (hat₀.trans h01.le) ht₁T le_rfl p (fun _ => 1)
          continuous_const).aemeasurable.congr (Eventually.of_forall fun x => mul_one _))
    have h1 : X = ENNReal.ofReal (∫ x, K p T x t₁ * |thm1550HHDDefect g K y f t₀ t₁ x|
        ∂sliceVolume g t₁) := by
      rw [ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun x => mul_nonneg (hKpos x).le (abs_nonneg _))]
      change ∫⁻ x, ENNReal.ofReal |thm1550HHDDefect g K y f t₀ t₁ x|
        ∂conjugateKernelMeasure g K T p t₁ = _
      rw [conjugateKernelMeasure_of_lt g K ht₁T p,
        lintegral_withDensity_eq_lintegral_mul₀ hKm
          (g := fun x => ENNReal.ofReal |thm1550HHDDefect g K y f t₀ t₁ x|)
          (ENNReal.measurable_ofReal.comp hFc.abs.measurable).aemeasurable]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (hKpos x).le]
    rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun x =>
      mul_nonneg (hKpos x).le (abs_nonneg _))]
  rw [hpair]
  have hint2 : |∫ x, e x * -thm1550HHDDefect g K y f t₀ t₁ x ∂sliceVolume g t₁| ≤
      Λ * X.toReal := by
    rw [hXeq, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hKint.const_mul Λ) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom x) (abs_nonneg _)
  calc _ ≤ Λ * X.toReal := hint2
    _ ≤ Λ * (G₁ * Real.sqrt (2 * Ey.toReal)) := mul_le_mul_of_nonneg_left hXb hΛ
    _ = _ := by rw [hEy]; ring

end RicciFlow.Bamler.Structure
