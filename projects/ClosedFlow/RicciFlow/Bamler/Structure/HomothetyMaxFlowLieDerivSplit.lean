/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowJacobiInnerSplit

/-! # Box 2.18, (Jc-L): the Lie derivative of `g` along `W = -2∇f`, over its children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Target: (Jc-L) `HomothetyMaxFlowLieDerivStatement` (`HomothetyFlowJacobiInnerSplit.lean`).
Write `W = -2∇f`, `Ψ_σ` for its maximal flow, `e` for the extended chart at `y`, `x̃ = e y`,
`W̃(x) = T_{e⁻¹x → y}(W(e⁻¹x))` for `W` in the chart at `y`, `G(x)(a, b) = g(T a, T b)` at `e⁻¹x`
(`T` the coordinate change from the chart at `y`) and `J_v(σ) = T_{Ψ_σ y → y}(dΨ_σ v)`.

* (L1, child) `HomothetyChartVariationalStatement`: `J_v'(0) = DW̃(x̃) v`.
* (L2, PROVED here) `homothetyChartMetric_eventuallyEq` (`k(σ) = G(e Ψ_σ y)(J_v σ, J_w σ)`
  near `0`), `hasDerivAt_extChart_homothetyMaxFlow` (`(e Ψ_σ y)'(0) = W̃(x̃)`),
  `homothetyChartJacobi_zero` (`J_v(0) = v`), `homothetyChartMetric_self` (`G(x̃) = g_y`) and the
  product rule `hasDerivAt_bilin_apply`.
* (L2m, child) `HomothetyChartMetricDiffStatement`: `G` is differentiable at `x̃`.
* (L3, child) `HomothetyChartLieIdentityStatement`:
  `DG(x̃)[W̃(x̃)](v, w) + g(DW̃ v, w) + g(v, DW̃ w) = -2(∇²f(v, w) + ∇²f(w, v))`.
* (Glue, PROVED here) `homothetyMaxFlowLieDeriv_of_children`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Chart objects -/

section Defs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- `J_v(σ)`: the flowed vector `dΨ_σ v`, written in the chart at `y`. -/
def homothetyChartJacobi (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (y : M)
    (v : TangentSpace (𝓡 n) y) (σ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  tangentCoordChange (𝓡 n) (maximalIntegralCurve (coneRadialHomothetyField g f) y σ) y
    (maximalIntegralCurve (coneRadialHomothetyField g f) y σ)
    (mfderiv (𝓡 n) (𝓡 n) (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y v)

/-- `W̃`: the homothety field `W = -2∇f` in the chart at `y`. -/
def homothetyChartField (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (y : M)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) y).symm x) y ((extChartAt (𝓡 n) y).symm x)
    (coneRadialHomothetyField g f ((extChartAt (𝓡 n) y).symm x))

/-- `G`: the metric in the chart at `y`, as a bilinear form on the model space. -/
def homothetyChartMetric (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (g.inner ((extChartAt (𝓡 n) y).symm x)).bilinearComp
    (tangentCoordChange (𝓡 n) y ((extChartAt (𝓡 n) y).symm x) ((extChartAt (𝓡 n) y).symm x))
    (tangentCoordChange (𝓡 n) y ((extChartAt (𝓡 n) y).symm x) ((extChartAt (𝓡 n) y).symm x))

theorem homothetyChartMetric_apply (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    (x a b : EuclideanSpace ℝ (Fin n)) :
    homothetyChartMetric g y x a b = g.inner ((extChartAt (𝓡 n) y).symm x)
      (tangentCoordChange (𝓡 n) y ((extChartAt (𝓡 n) y).symm x) ((extChartAt (𝓡 n) y).symm x) a)
      (tangentCoordChange (𝓡 n) y ((extChartAt (𝓡 n) y).symm x) ((extChartAt (𝓡 n) y).symm x) b) :=
  rfl

end Defs

/-! ## Children -/

/-- **Child (L1): the variational equation at `σ = 0`.** `J_v'(0) = DW̃(x̃) v`.
*Why true:* for `σ` near `0`, `Ψ_σ y` lies in the chart at `y` and the chain rule gives
`J_v(σ) = D(e ∘ Ψ_σ ∘ e⁻¹)(x̃) v` (`tangentCoordChange_comp`, `range (𝓡 n) = univ`). The chart flow
`Ψ̃(σ, x) = e(Ψ_σ(e⁻¹ x))` is `C²` near `(0, x̃)` (`TauCeti.contMDiffOn_maximalIntegralCurve`,
`isOpen_maximalIntegralCurveFlowDomain`) with `∂_σ Ψ̃ = W̃ ∘ Ψ̃` and `Ψ̃(0, ·) = id` near `x̃`;
symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`) gives
`∂_σ D_xΨ̃ = D_x ∂_σ Ψ̃ = DW̃(Ψ̃) D_xΨ̃`, which at `σ = 0` is `DW̃(x̃)`.
*Size:* 120–180 lines. -/
def HomothetyChartVariationalStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (v : TangentSpace (𝓡 n) y),
    HasDerivAt (homothetyChartJacobi g f y v)
      (fderiv ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) v) 0

/-- **Child (L2m): the chart metric is differentiable at the centre.**
*Why true:* `x ↦ g(T a, T b)` at `e⁻¹x` is the metric tensor in the chart at `y`, smooth on the
open chart target (smoothness of `g` as a section; the coordinate change is smooth there,
`contMDiffOn_tangentCoordChange`-type lemmas; compare `chartGramOnE_contDiffOn` and
`chartGramBilin_eq_innerJinv`, which give the same form in the model basis).
*Size:* 40–80 lines. -/
def HomothetyChartMetricDiffStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (y : M),
    DifferentiableAt ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y)

/-- **Child (L3): the coordinate Lie-derivative identity.**
`DG(x̃)[W̃(x̃)](v, w) + g(DW̃(x̃) v, w) + g(v, DW̃(x̃) w) = -2(∇²f(v, w) + ∇²f(w, v))`.
*Why true:* in the chart at `y` the left side is `(𝓛_W g)_{ij} vⁱ wʲ` with
`(𝓛_W g)_{ij} = W^k ∂_k G_{ij} + G_{kj} ∂_i W^k + G_{ik} ∂_j W^k`, and `G(x̃) = g_y` since the
coordinate change at `y` is the identity. With `W^k = -2 G^{kl} ∂_l f`,
`∂_i W^k = -2 (∂_i G^{kl}) ∂_l f - 2 G^{kl} ∂_i∂_l f` and `∂_i G^{kl} = -G^{ka} ∂_i G_{ab} G^{bl}`;
Koszul `Γ_{kij} = ½(∂_i G_{jk} + ∂_j G_{ik} - ∂_k G_{ij})` turns the sum into
`-2(2 ∂_i∂_j f - 2 Γ^k_{ij} ∂_k f) = -2(H_{ij} + H_{ji})`, `H = chartHessianTensor`, and
`hessFun_tangentCoordChange_eq_sum` (J509) identifies `Σ vⁱ wʲ H_{ij}(y)` with `∇²f(v, w)`.
*Size:* 120–200 lines (index algebra; gradient in the chart). -/
def HomothetyChartLieIdentityStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (v w : TangentSpace (𝓡 n) y),
    fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y)
        (homothetyChartField g f y (extChartAt (𝓡 n) y y)) v w +
      g.inner y (fderiv ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) v) w +
      g.inner y v (fderiv ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) w) =
    -2 * (hessFun (I := 𝓡 n) g f y v w + hessFun (I := 𝓡 n) g f y w v)

/-! ## (L2): the chain rule in the chart at `y` -/

/-- Product rule for a bilinear-form-valued function evaluated on two curves. -/
theorem hasDerivAt_bilin_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → F →L[ℝ] F →L[ℝ] ℝ} {G' : F →L[ℝ] F →L[ℝ] ℝ} {J₁ J₂ : ℝ → F} {a b : F} {s : ℝ}
    (hG : HasDerivAt G G' s) (h₁ : HasDerivAt J₁ a s) (h₂ : HasDerivAt J₂ b s) :
    HasDerivAt (fun σ => G σ (J₁ σ) (J₂ σ))
      (G' (J₁ s) (J₂ s) + G s a (J₂ s) + G s (J₁ s) b) s := by
  have h := (hG.clm_apply h₁).clm_apply h₂
  convert h using 1

section L2

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [T2Space M] in
/-- `0` lies in the maximal interval of `W` through any point. -/
theorem zero_mem_homothetyMaxFlowInterval (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (x : M) :
    (0 : ℝ) ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) x := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact zero_mem_maximalIntegralCurveInterval hv.contMDiffAt

omit [T2Space M] in
/-- The maximal flow of `W` at time `0` is the identity. -/
theorem homothetyMaxFlow_zero (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯)
    (x : M) : maximalIntegralCurve (coneRadialHomothetyField g f) x 0 = x :=
  maximalIntegralCurve_zero (zero_mem_homothetyMaxFlowInterval g f x)

/-- The maximal integral curve of `W` through `y` is an integral curve at `σ = 0`. -/
theorem isMIntegralCurveAt_homothetyMaxFlow_zero (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    IsMIntegralCurveAt (maximalIntegralCurve (coneRadialHomothetyField g f) y)
      (coneRadialHomothetyField g f) 0 := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact (isMIntegralCurveOn_maximalIntegralCurve hv).isMIntegralCurveAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds (zero_mem_homothetyMaxFlowInterval g f y))

omit [T2Space M] in
/-- `J_v(0) = v`. -/
theorem homothetyChartJacobi_zero (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯)
    (y : M) (v : TangentSpace (𝓡 n) y) : homothetyChartJacobi g f y v 0 = v := by
  have hid : (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x 0) = id :=
    funext (homothetyMaxFlow_zero g f)
  unfold homothetyChartJacobi
  rw [hid, mfderiv_id, homothetyMaxFlow_zero g f y]
  exact tangentCoordChange_self (mem_extChartAt_source y)

omit [T2Space M] in
/-- `G(x̃) = g_y`. -/
theorem homothetyChartMetric_self (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    (a b : EuclideanSpace ℝ (Fin n)) :
    homothetyChartMetric g y (extChartAt (𝓡 n) y y) a b = g.inner y a b := by
  rw [homothetyChartMetric_apply, extChartAt_to_inv,
    tangentCoordChange_self (mem_extChartAt_source y),
    tangentCoordChange_self (mem_extChartAt_source y)]

omit [T2Space M] in
/-- `G(x̃) = g_y`, as bilinear forms. -/
theorem homothetyChartMetric_self_eq (g : SmoothRiemannianMetric (𝓡 n) M) (y : M) :
    @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (homothetyChartMetric g y (extChartAt (𝓡 n) y y)) (g.inner y) := by
  ext a b
  exact homothetyChartMetric_self g y a b

/-- **(L2) velocity.** `(e Ψ_σ y)'(0) = W̃(x̃)`. -/
theorem hasDerivAt_extChart_homothetyMaxFlow (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    HasDerivAt (fun σ => extChartAt (𝓡 n) y
        (maximalIntegralCurve (coneRadialHomothetyField g f) y σ))
      (homothetyChartField g f y (extChartAt (𝓡 n) y y)) 0 := by
  have h := (isMIntegralCurveAt_homothetyMaxFlow_zero g f y).eventually_hasDerivAt.self_of_nhds
  rw [homothetyMaxFlow_zero g f y] at h
  unfold homothetyChartField
  rw [extChartAt_to_inv]
  exact h

/-- **(L2) chart representation.** Near `σ = 0`, `k(σ) = G(e Ψ_σ y)(J_v σ, J_w σ)`. -/
theorem homothetyChartMetric_eventuallyEq (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) (v w : TangentSpace (𝓡 n) y) :
    (fun σ => homothetyChartMetric g y
        (extChartAt (𝓡 n) y (maximalIntegralCurve (coneRadialHomothetyField g f) y σ))
        (homothetyChartJacobi g f y v σ) (homothetyChartJacobi g f y w σ)) =ᶠ[𝓝 0]
      fun σ => g.inner (maximalIntegralCurve (coneRadialHomothetyField g f) y σ)
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y v)
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y w) := by
  have hc := (isMIntegralCurveAt_homothetyMaxFlow_zero g f y).continuousAt
  have hsrc : ∀ᶠ σ in 𝓝 (0 : ℝ),
      maximalIntegralCurve (coneRadialHomothetyField g f) y σ ∈ (extChartAt (𝓡 n) y).source := by
    apply hc.preimage_mem_nhds
    rw [homothetyMaxFlow_zero g f y]
    exact extChartAt_source_mem_nhds y
  filter_upwards [hsrc] with σ hσ
  set p := maximalIntegralCurve (coneRadialHomothetyField g f) y σ
  have hback : ∀ u : EuclideanSpace ℝ (Fin n),
      tangentCoordChange (𝓡 n) y p p (tangentCoordChange (𝓡 n) p y p u) = u := by
    intro u
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hσ⟩, mem_extChartAt_source p⟩]
    exact tangentCoordChange_self (mem_extChartAt_source p)
  rw [homothetyChartMetric_apply, (extChartAt (𝓡 n) y).left_inv hσ]
  unfold homothetyChartJacobi
  exact congrArg₂ (fun a b => g.inner p a b) (hback _) (hback _)

end L2

/-! ## Glue -/

/-- **(Jc-L) from its children.** By (L2), `k(σ) = G(e Ψ_σ y)(J_v σ, J_w σ)` near `0`, so the
product rule, (L2m), (L1), `J(0) = id` and `G(x̃) = g_y` give
`k'(0) = DG(x̃)[W̃(x̃)](v, w) + g(DW̃ v, w) + g(v, DW̃ w)`, which (L3) identifies. -/
theorem homothetyMaxFlowLieDeriv_of_children (h1 : HomothetyChartVariationalStatement)
    (hm : HomothetyChartMetricDiffStatement) (h3 : HomothetyChartLieIdentityStatement) :
    HomothetyMaxFlowLieDerivStatement := by
  intro n M _ _ _ _ g f y v w
  have hG := (hm M g y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_extChart_homothetyMaxFlow g f y) (by rw [homothetyMaxFlow_zero])
  have hk := hasDerivAt_bilin_apply hG (h1 M g f y v) (h1 M g f y w)
  simp only [Function.comp_apply, homothetyChartJacobi_zero, homothetyMaxFlow_zero] at hk
  rw [homothetyChartMetric_self_eq] at hk
  rw [← h3 M g f y v w]
  exact hk.congr_of_eventuallyEq (homothetyChartMetric_eventuallyEq g f y v w).symm

end RicciFlow.Bamler.Structure
