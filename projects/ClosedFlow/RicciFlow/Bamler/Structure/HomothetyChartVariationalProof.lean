/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyMaxFlowLieDerivSplit
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

/-! # Box 2.18, (L2m) PROVED and (L1) over one chart-calculus child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Targets: the children (L2m) `HomothetyChartMetricDiffStatement` and (L1)
`HomothetyChartVariationalStatement` of `homothetyMaxFlowLieDeriv_of_children`
(`HomothetyMaxFlowLieDerivSplit.lean`). Notation as there: `e` the extended chart at `y`,
`x̃ = e y`, `Ψ_σ` the maximal flow of `W = -2∇f`, `W̃` the field in the chart, `G` the chart metric.

* (L2m, PROVED) `homothetyChartMetricDiff`: for fixed `a, b`, `x ↦ G(x)(a, b)` is
  `g(V_a, V_b) ∘ e⁻¹` with `V_a = T_y⁻¹(·) a` a smooth section on the base set of the tangent
  trivialization at `y`; finite dimension (`contDiffOn_clm_apply`) gives `G ∈ C^∞` on the open
  chart target.
* (generic, PROVED) `hasDerivAt_of_contDiffAt_two_of_partial`: for `Φ : E × ℝ → F` that is `C²` at
  `(x, 0)`, if `J(σ) = D_u Φ(x, σ) v` near `0` and `∂_σ Φ(u, 0) = W(u)` near `x`, then
  `J'(0) = DW(x) v` (symmetry of second derivatives).
* (L1, child) `HomothetyChartFlowCalculusStatement`: the chart flow
  `Ψ̃(u, σ) = e(Ψ_σ(e⁻¹ u))` is `C²` at `(x̃, 0)`, `J_v(σ) = D_u Ψ̃(x̃, σ) v` near `0`, and
  `∂_σ Ψ̃(u, 0) = W̃(u)` near `x̃`.
* (L1, glue PROVED) `homothetyChartVariational_of_flowCalculus`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## (L2m): the chart metric is smooth on the chart target -/

section L2m

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The section `p ↦ T_y⁻¹(p) a` of the tangent bundle is smooth on the trivialization base set. -/
theorem contMDiffOn_trivializationAt_symmL_section (y : M) (a : EuclideanSpace ℝ (Fin n)) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (E := TangentSpace (𝓡 n)) p
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y).symmL ℝ p a))
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y).baseSet := by
  refine ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y)
    |>.contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)
      (s := fun p => (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y).symmL
        ℝ p a)).mpr ?_
  refine (contMDiffOn_const (c := a)).congr ?_
  intro p hp
  have h := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y).apply_mk_symm hp a
  rw [Trivialization.symmL_apply _ hp]
  exact congrArg Prod.snd h

/-- For fixed `a, b`, `x ↦ G(x)(a, b)` is smooth on the chart target. -/
theorem homothetyChartMetric_apply_contDiffOn (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ (fun x => homothetyChartMetric g y x a b) (extChartAt (𝓡 n) y).target := by
  set T := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
  have hg : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun q => TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ)
        p (g.inner p))
      T.baseSet :=
    g.contMDiff.contMDiffOn
  have happ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : M => (⟨p, g.inner p (T.symmL ℝ p a) (T.symmL ℝ p b)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ)))
      T.baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n))
      (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ) (b := id) hg
      (contMDiffOn_trivializationAt_symmL_section y a)
      (contMDiffOn_trivializationAt_symmL_section y b)
  have hbase : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
      (fun p : M => g.inner p (T.symmL ℝ p a) (T.symmL ℝ p b)) T.baseSet := by
    intro p hp
    have hpx := happ p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at hpx
    exact hpx.2
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) y).symm
      (extChartAt (𝓡 n) y).target := contMDiffOn_extChartAt_symm y
  have hmaps : (extChartAt (𝓡 n) y).target ⊆ (extChartAt (𝓡 n) y).symm ⁻¹' T.baseSet := by
    intro x hx
    have hs := (extChartAt (𝓡 n) y).map_target hx
    rw [extChartAt_source] at hs
    exact hs
  have hcomp := (hbase.comp hsymm hmaps).contDiffOn
  refine hcomp.congr ?_
  intro x hx
  have hs : (extChartAt (𝓡 n) y).symm x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    have := (extChartAt (𝓡 n) y).map_target hx
    rwa [extChartAt_source] at this
  have hc : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y).symmL ℝ
      ((extChartAt (𝓡 n) y).symm x) = tangentCoordChange (𝓡 n) y ((extChartAt (𝓡 n) y).symm x)
        ((extChartAt (𝓡 n) y).symm x) :=
    TangentBundle.symmL_trivializationAt_eq_core hs
  rw [homothetyChartMetric_apply, Function.comp_apply]
  exact congrArg₂ (fun A B => g.inner ((extChartAt (𝓡 n) y).symm x) A B)
    (congrArg (fun L => L a) hc.symm) (congrArg (fun L => L b) hc.symm)

/-- The chart metric is smooth on the chart target. -/
theorem homothetyChartMetric_contDiffOn (g : SmoothRiemannianMetric (𝓡 n) M) (y : M) :
    ContDiffOn ℝ ∞ (homothetyChartMetric g y) (extChartAt (𝓡 n) y).target :=
  contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b =>
    homothetyChartMetric_apply_contDiffOn g y a b

end L2m

/-- **(L2m) `HomothetyChartMetricDiffStatement`, PROVED.** -/
theorem homothetyChartMetricDiff : HomothetyChartMetricDiffStatement := by
  intro n M _ _ _ _ g y
  exact ((homothetyChartMetric_contDiffOn g y).contDiffAt
    (extChartAt_target_mem_nhds y)).differentiableAt (by simp)

/-! ## (L1): symmetry of second derivatives -/

/-- **Mixed partials.** If `Φ : E × ℝ → F` is `C²` at `(x, 0)`, `J(σ) = D_u Φ(x, σ) v` near `0` and
`∂_σ Φ(u, 0) = W(u)` near `x`, then `J'(0) = DW(x) v`. -/
theorem hasDerivAt_of_contDiffAt_two_of_partial {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E × ℝ → F} {W : E → F} {J : ℝ → F} {x v : E}
    (hΦ : ContDiffAt ℝ 2 Φ (x, 0))
    (hJ : ∀ᶠ σ in 𝓝 (0 : ℝ), J σ = fderiv ℝ (fun u => Φ (u, σ)) x v)
    (hW : ∀ᶠ u in 𝓝 x, HasDerivAt (fun σ => Φ (u, σ)) (W u) 0) :
    HasDerivAt J (fderiv ℝ W x v) 0 := by
  set Φ'' := fderiv ℝ (fderiv ℝ Φ) (x, 0) with hΦ''
  have hsymm : IsSymmSndFDerivAt ℝ Φ (x, 0) := hΦ.isSymmSndFDerivAt (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ Φ) Φ'' (x, 0) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), DifferentiableAt ℝ Φ p :=
    (hΦ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  -- the line `σ ↦ (x, σ)`
  have hline : HasDerivAt (fun σ : ℝ => (x, σ)) ((0 : E), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0)
  have htline : Tendsto (fun σ : ℝ => (x, σ)) (𝓝 0) (𝓝 (x, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 (x, 0) rfl
  -- `J(σ) = DΦ(x, σ)(v, 0)` near `0`
  have hJ' : ∀ᶠ σ in 𝓝 (0 : ℝ), J σ = fderiv ℝ Φ (x, σ) (v, 0) := by
    filter_upwards [hJ, htline.eventually hev] with σ hσ hdiff
    rw [hσ]
    have hc : HasFDerivAt (fun u => Φ (u, σ))
        ((fderiv ℝ Φ (x, σ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x σ)
    rw [hc.fderiv]
    rfl
  -- `σ ↦ DΦ(x, σ)(v, 0)` has derivative `Φ''(0, 1)(v, 0)`
  have hk : HasDerivAt (fun σ => fderiv ℝ Φ (x, σ) (v, 0)) (Φ'' ((0 : E), (1 : ℝ)) (v, 0)) 0 := by
    exact (ContinuousLinearMap.apply ℝ F ((v, 0) : E × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd2.comp_hasDerivAt (0 : ℝ) hline)
  -- `W(u) = DΦ(u, 0)(0, 1)` near `x`
  have hlineu : Tendsto (fun u : E => (u, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto' x (x, 0) rfl
  have hWeq : W =ᶠ[𝓝 x] fun u => fderiv ℝ Φ (u, 0) ((0 : E), (1 : ℝ)) := by
    filter_upwards [hW, hlineu.eventually hev] with u hu hdiff
    have hc : HasDerivAt (fun σ => Φ (u, σ)) (fderiv ℝ Φ (u, 0) ((0 : E), (1 : ℝ))) 0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id 0))
    exact hu.unique hc
  -- so `DW(x) v = Φ''(v, 0)(0, 1)`
  have hWd : HasFDerivAt (fun u => fderiv ℝ Φ (u, 0) ((0 : E), (1 : ℝ)))
      ((fderiv ℝ Φ (x, 0)).comp (0 : E →L[ℝ] E × ℝ) +
        (Φ''.comp (ContinuousLinearMap.inl ℝ E ℝ)).flip ((0 : E), (1 : ℝ))) x :=
    (hd2.comp x (hasFDerivAt_prodMk_left x (0 : ℝ))).clm_apply
      (hasFDerivAt_const ((0 : E), (1 : ℝ)) x)
  have hWv : fderiv ℝ W x v = Φ'' ((0 : E), (1 : ℝ)) (v, 0) := by
    rw [(hWd.congr_of_eventuallyEq hWeq).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.inl_apply, zero_add]
    exact hsymm.eq (v, 0) ((0 : E), (1 : ℝ))
  rw [hWv]
  exact hk.congr_of_eventuallyEq hJ'

section Flow

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- `Ψ̃(u, σ) = e(Ψ_σ(e⁻¹ u))`: the maximal flow of `W` in the chart at `y`. -/
def homothetyChartFlow (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (y : M)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) :=
  extChartAt (𝓡 n) y
    (maximalIntegralCurve (coneRadialHomothetyField g f) ((extChartAt (𝓡 n) y).symm q.1) q.2)

end Flow

/-- **Child of (L1): calculus of the chart flow.** With `Ψ̃(u, σ) = e(Ψ_σ(e⁻¹ u))`:
(a) `Ψ̃` is `C²` at `(x̃, 0)`; (b) `J_v(σ) = D_u Ψ̃(x̃, σ) v` for `σ` near `0`;
(c) `∂_σ Ψ̃(u, 0) = W̃(u)` for `u` near `x̃`.
*Why true:* (a) the maximal flow `(x, σ) ↦ Ψ_σ x` is `C^∞` on its open domain
(`TauCeti.contMDiffOn_maximalIntegralCurve`, `TauCeti.isOpen_maximalIntegralCurveFlowDomain`), which
contains `(y, 0)`, and `e`, `e⁻¹` are smooth near `y`, `x̃`. (b) For `σ` near `0`, `(y, σ)` lies in
the open domain, so `Ψ_σ` is differentiable at `y` and `Ψ_σ y` lies in the chart source at `y`;
then `T_{Ψ_σ y → y} = mfderiv e (Ψ_σ y)` (`hasMFDerivAt_extChartAt`) and the chain rule give
`J_v(σ) = mfderiv (e ∘ Ψ_σ) y v = D(e ∘ Ψ_σ ∘ e⁻¹)(x̃) v` (`range (𝓡 n) = univ`). (c) For `u` in the
chart target, `σ ↦ Ψ_σ(e⁻¹ u)` is an integral curve at `0` through `e⁻¹ u`; composing with `e`
(`mfderiv e (e⁻¹ u) = T_{e⁻¹u → y}`) gives velocity `T_{e⁻¹u → y} W(e⁻¹ u) = W̃(u)`.
*Size:* 80–150 lines (manifold/chart chain rules; beware `tangentSpaceCast` in `mfderiv`). -/
def HomothetyChartFlowCalculusStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (v : TangentSpace (𝓡 n) y),
    ContDiffAt ℝ 2 (homothetyChartFlow g f y) (extChartAt (𝓡 n) y y, 0) ∧
    (∀ᶠ σ in 𝓝 (0 : ℝ), homothetyChartJacobi g f y v σ =
        fderiv ℝ (fun u => homothetyChartFlow g f y (u, σ)) (extChartAt (𝓡 n) y y) v) ∧
    (∀ᶠ u in 𝓝 (extChartAt (𝓡 n) y y),
        HasDerivAt (fun σ => homothetyChartFlow g f y (u, σ)) (homothetyChartField g f y u) 0)

/-- **(L1) from its child**, by `hasDerivAt_of_contDiffAt_two_of_partial`. -/
theorem homothetyChartVariational_of_flowCalculus (h : HomothetyChartFlowCalculusStatement) :
    HomothetyChartVariationalStatement := by
  intro n M _ _ _ _ g f y v
  obtain ⟨hA, hB, hC⟩ := h M g f y v
  exact hasDerivAt_of_contDiffAt_two_of_partial hA hB hC

end RicciFlow.Bamler.Structure
