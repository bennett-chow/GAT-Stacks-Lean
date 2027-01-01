/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RadialEscapeNullSplit

/-! # Box 2.18, (Dn-2a): volume scaling of the homothety flow, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770
(`∇²f = g/2`, l.767). The target is (Dn-2a) `HomothetyFlowVolumeStatement`
(`Box218RadialEscapeNullSplit.lean`). Write `W = -2∇f` (`coneRadialHomothetyField`),
`D_τ` (`homothetyFlowDomain`) for the starting points whose integral curve of `W` exists on
`[0, τ]`, and `Φ_τ` (`homothetyFlowMap`) for the time-`τ` map, defined by choice on `D_τ`.

* (Hv-1, child, generic ODE) `HomothetyFlowCurveUniqueStatement`: two integral curves of `W`
  on `[0, τ]` that agree at one time agree on `[0, τ]`.
* (Hv-2, child, generic Riemannian, SHARED with (HD-2) `ConeRadialFlowLocalHalfStatement`)
  `HomothetyFlowConformalStatement`: `D_τ` is open and `Φ_τ^* g = e^{-2τ} g` on `D_τ`.
* (Hv-3, child, generic measure theory) `RiemannianVolumeConformalImageStatement`: an injective
  map with `Φ^* g = λ² g` on an open `U` has `λⁿ vol B ≤ vol (Φ B)` for `B ⊆ U`.
* (Glue, PROVED here: `homothetyFlowVolume_of_children`) the set of the statement is `S ⊆ D_τ`
  with `Φ_τ S ⊆ A` (Hv-1 at `t₀ = 0`), `Φ_τ` is injective on `D_τ` (Hv-1 at `t₀ = τ`), so
  `e^{-nτ} vol S ≤ vol (Φ_τ S) ≤ vol A` by (Hv-2), (Hv-3) with `λ = e^{-τ}`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Definitions -/

section Defs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **The domain `D_τ` of the time-`τ` homothety flow**: the starting points `a` with an integral
curve of `W = -2∇f` from `a` on `[0, τ]`. -/
def homothetyFlowDomain (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (τ : ℝ) : Set M :=
  {a | ∃ γ : ℝ → M, γ 0 = a ∧
    IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 τ)}

open Classical in
/-- **The time-`τ` homothety flow map `Φ_τ`**: `γ τ` for a chosen integral curve `γ` of
`W = -2∇f` from `a` on `[0, τ]` when `a ∈ D_τ` (well defined by (Hv-1)), and `a` otherwise. -/
def homothetyFlowMap (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (τ : ℝ) (a : M) : M :=
  if h : ∃ γ : ℝ → M, γ 0 = a ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 τ) then
    h.choose τ
  else a

end Defs

/-! ## Children -/

/-- **Child (Hv-1): uniqueness of homothety flow lines on `[0, τ]`.** On a Hausdorff manifold
with a Riemannian metric `g` and a smooth `f`, two integral curves of `W = -2∇f` on `[0, τ]`
that agree at one time `t₀ ∈ [0, τ]` agree on `[0, τ]`.
*Why true:* `W` is a smooth vector field (`g` and `f` smooth), hence locally Lipschitz in charts.
On `Ioo 0 τ` the curves are integral curves in Mathlib's sense, so
`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless` applies for `t₀ ∈ Ioo 0 τ`; the
endpoints follow by continuity within `Icc` and `T2Space`. For `t₀ ∈ {0, τ}` use one-sided
uniqueness in a chart (`ODE_solution_unique_of_mem_Icc_right/left`, Gronwall) to get agreement
on a short interval `[t₀, t₀ + δ)` (resp. `(t₀ - δ, t₀]`), then the interior case.
Used at `t₀ = 0` (well-definedness of `Φ_τ`) and at `t₀ = τ` (injectivity of `Φ_τ`).
*Size:* 80–150 lines (smoothness of `gradientFun` as a section; chart transfer as in
`ParametricLinearFieldFlowProof.isMIntegralCurveOn_extChartAt_symm_comp`). -/
def HomothetyFlowCurveUniqueStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (τ : ℝ) (γ₁ γ₂ : ℝ → M),
    IsMIntegralCurveOn (I := 𝓡 n) γ₁ (coneRadialHomothetyField g f) (Icc 0 τ) →
    IsMIntegralCurveOn (I := 𝓡 n) γ₂ (coneRadialHomothetyField g f) (Icc 0 τ) →
    ∀ t₀ ∈ Icc 0 τ, γ₁ t₀ = γ₂ t₀ → EqOn γ₁ γ₂ (Icc 0 τ)

/-- **Child (Hv-2): the homothety flow is conformal with factor `e^{-2τ}` (shared with (HD-2)).**
On a Hausdorff Riemannian `n`-manifold with `∇²f = g/2` and `τ ≥ 0`, the domain `D_τ` is open,
and at every `a ∈ D_τ` the time-`τ` map `Φ_τ` is differentiable with
`g(dΦ_τ v, dΦ_τ w) = e^{-2τ} g(v, w)`.
*Source:* behind l.770 (`∇²f = g/2`, l.767); the same fact at `τ = log 2` gives (HD-2)
`ConeRadialFlowLocalHalfStatement` (`Φ_{log 2}^* g = g/4`, so `Φ_{log 2}` halves `C¹` lengths).
*Why true:* `D_τ` is open and `Φ_τ` is smooth on it (smooth dependence on initial data for the
smooth field `W`; `Φ_τ` agrees near `a` with the local flow by (Hv-1)). For `v, w ∈ T_a M` let
`J_v(t) = dΦ_t v`, a field along `γ_a` with `∇_t J_v = ∇_{J_v} W = -2∇²f(J_v) = -J_v`, so
`d/dt g(J_v, J_w) = -2 g(J_v, J_w)` and `g(J_v(τ), J_w(τ)) = e^{-2τ} g(v, w)`. Equivalently,
`𝓛_W g = -4∇²f = -2g` and `d/dt Φ_t^* g = Φ_t^* 𝓛_W g = -2 Φ_t^* g`.
*Model:* on a metric cone `f = r²/4`, `W = -r∂_r` and `Φ_τ` is the dilation by `e^{-τ}`.
*Size:* 200–300 lines; split next into (Hv-2a) openness of `D_τ` and smoothness of `Φ_τ`
(`TimeDependentFlowSmooth`, J-local flows), (Hv-2b) the Jacobi-field ODE
`d/dt g(dΦ_t v, dΦ_t w) = -2 g(dΦ_t v, dΦ_t w)` from `∇W = -Id`, (Hv-2c) the linear ODE. -/
def HomothetyFlowConformalStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∀ τ : ℝ, 0 ≤ τ →
      IsOpen (homothetyFlowDomain g f τ) ∧
      ∀ a ∈ homothetyFlowDomain g f τ,
        MDifferentiableAt (𝓡 n) (𝓡 n) (homothetyFlowMap g f τ) a ∧
        ∀ v w : TangentSpace (𝓡 n) a,
          g.inner (homothetyFlowMap g f τ a)
              (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f τ) a v)
              (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f τ) a w) =
            Real.exp (-2 * τ) * g.inner a v w

/-- **Child (Hv-3): volume under a conformal injective map.** On a Riemannian `n`-manifold
(Hausdorff, σ-compact), let `U` be open, `Φ : M → M` injective on `U`, differentiable at every
point of `U` with `Φ^* g = λ² g` there (`λ > 0`). Then `λⁿ vol B ≤ vol (Φ B)` for every
`B ⊆ U` (outer measure).
*Why true:* in charts `Φ` is differentiable and injective on `U`, and its Jacobian determinant
relative to the Riemannian densities is `λⁿ` (`dΦ` is `λ` times a linear isometry
`(T_a M, g_a) → (T_{Φ a} M, g_{Φ a})`), so the change of variables formula
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, chart-wise via `chartDensity` and
`chartDensity_pullback_eq_abs_det_jacobian`) gives `vol (Φ B') = λⁿ vol B'` for Borel `B' ⊆ U`.
For arbitrary `B ⊆ U` take a measurable hull `C ⊇ Φ B` and `B' = U ∩ Φ⁻¹ C ⊇ B` (Borel since
`Φ` is continuous on the open `U`); then `λⁿ vol B ≤ λⁿ vol B' = vol (Φ B') ≤ vol C = vol (Φ B)`.
*Compare:* `riemannianVolumeMeasure_image_le_of_locally_lipschitz` (Thm1560RowBallSharpProof)
is the opposite inequality for continuous maps; `ParamDensityTransfer` has the Jacobian formula.
*Size:* 120–200 lines; split into the chart-wise Borel case and the hull argument. -/
def RiemannianVolumeConformalImageStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ), 0 < lam →
    ∀ (U : Set M) (Φ : M → M), IsOpen U → InjOn Φ U →
    (∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w) →
    ∀ B ⊆ U, ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B ≤
      riemannianVolumeMeasure (𝓡 n) M g (Φ '' B)

/-! ## Glue -/

section Glue

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- With (Hv-1), the flow map is the endpoint of any integral curve on `[0, τ]` from `a`. -/
theorem homothetyFlowMap_eq_of_isMIntegralCurveOn (huniq : HomothetyFlowCurveUniqueStatement)
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ → M} (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 τ)) :
    homothetyFlowMap g f τ (γ 0) = γ τ := by
  have hD : ∃ γ' : ℝ → M, γ' 0 = γ 0 ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ' (coneRadialHomothetyField g f) (Icc 0 τ) :=
    ⟨γ, rfl, hγ⟩
  unfold homothetyFlowMap
  rw [dite_eq_left hD]
  exact huniq M g f τ _ γ hD.choose_spec.2 hγ 0 ⟨le_rfl, hτ⟩ hD.choose_spec.1
    ⟨hτ, le_rfl⟩

/-- With (Hv-1), the time-`τ` map is injective on `D_τ` (backward uniqueness from `t₀ = τ`). -/
theorem homothetyFlowMap_injOn (huniq : HomothetyFlowCurveUniqueStatement)
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ) :
    InjOn (homothetyFlowMap g f τ) (homothetyFlowDomain g f τ) := by
  rintro a ⟨γa, rfl, hγa⟩ b ⟨γb, rfl, hγb⟩ hab
  rw [homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hτ hγa,
    homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hτ hγb] at hab
  exact huniq M g f τ γa γb hγa hγb τ ⟨hτ, le_rfl⟩ hab ⟨le_rfl, hτ⟩

end Glue

/-- **(Dn-2a) from its children.** `S = {a : ∃ γ, …, γ τ ∈ A} ⊆ D_τ`, `Φ_τ S ⊆ A`, and
(Hv-3) with `λ = e^{-τ}`, `U = D_τ` gives `e^{-nτ} vol S ≤ vol (Φ_τ S) ≤ vol A`. -/
theorem homothetyFlowVolume_of_children (huniq : HomothetyFlowCurveUniqueStatement)
    (hconf : HomothetyFlowConformalStatement)
    (hcv : RiemannianVolumeConformalImageStatement) :
    HomothetyFlowVolumeStatement := by
  intro n M _ _ _ _ _ g f hhess τ hτ A
  set S : Set M := {a | ∃ γ : ℝ → M, γ 0 = a ∧
    IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 τ) ∧ γ τ ∈ A}
  obtain ⟨hDo, hD⟩ := hconf M g f hhess τ hτ
  have hSD : S ⊆ homothetyFlowDomain g f τ := fun a ⟨γ, h0, hγ, _⟩ => ⟨γ, h0, hγ⟩
  have himg : homothetyFlowMap g f τ '' S ⊆ A := by
    rintro _ ⟨a, ⟨γ, rfl, hγ, hA⟩, rfl⟩
    rw [homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hτ hγ]
    exact hA
  have hvol := hcv M g (Real.exp (-τ)) (Real.exp_pos _) _ _ hDo
    (homothetyFlowMap_injOn huniq g f hτ) (fun a ha => by
      refine ⟨(hD a ha).1, fun v w => ?_⟩
      rw [(hD a ha).2 v w, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring) S hSD
  have hexp : ENNReal.ofReal (Real.exp (n * τ)) * ENNReal.ofReal (Real.exp (-τ) ^ n) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add,
      show (n : ℝ) * τ + n * -τ = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  calc riemannianVolumeMeasure (𝓡 n) M g S
      = ENNReal.ofReal (Real.exp (n * τ)) *
          (ENNReal.ofReal (Real.exp (-τ) ^ n) * riemannianVolumeMeasure (𝓡 n) M g S) := by
        rw [← mul_assoc, hexp, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (n * τ)) *
          riemannianVolumeMeasure (𝓡 n) M g (homothetyFlowMap g f τ '' S) := by
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp (n * τ)) * riemannianVolumeMeasure (𝓡 n) M g A := by
        gcongr

end RicciFlow.Bamler.Structure
