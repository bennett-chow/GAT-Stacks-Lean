/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyMaxFlowLieDerivSplit

/-! # Box 2.18, (L3): the coordinate Lie-derivative identity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Target: (L3) `HomothetyChartLieIdentityStatement` (`HomothetyMaxFlowLieDerivSplit.lean`).

Write `e` for the extended chart at `y`, `x̃ = e y`, `G`, `W̃` for the metric and `W = -2∇f` in
the chart at `y` and `F = f ∘ e⁻¹`.

* (Dual) `homothetyChartField_dual`: near `x̃`, `G(x)(W̃(x), u) = -2 DF(x) u`
  (`W = -2∇f` and `g(∇f, ·) = df`).
* (Diff) `homothetyChartField_contDiffAt`: `W̃` is smooth at `x̃` (a smooth section read in the
  trivialization at `y`).
* (Deriv) `hcli_dual_deriv`: differentiating (Dual), `G(DW̃ v, u) = -2 D²F(v, u) - DG[v](W̃, u)`.
* (Hess) `hcli_hessFun_eq_formula`: `∇²f(a, c) = D²F(a, c) + ¼(DG[a](W̃, c) + DG[c](W̃, a)
  - DG[W̃](a, c))`, from `chartHessianTensor = ∂ᵢ∂ⱼF - Γᵏᵢⱼ ∂ₖF`, Koszul's formula and
  `Gᵏˡ ∂ₖF = -½ W̃ˡ` (from (Dual) at `x̃`).
* (L3) `homothetyChartLieIdentity_of_metricDiff`: the identity, over (L2m)
  `HomothetyChartMetricDiffStatement` (the differentiability of `G` at `x̃`, a named child of the
  (Jc-L) split) alone.
* (Jc-L) `homothetyMaxFlowLieDeriv_of_variational_metricDiff`: (Jc-L) over (L1) and (L2m).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Generic linear algebra and calculus on a normed space -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expansion of a linear functional in a basis. -/
theorem hcli_sum_repr_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (L : E →L[ℝ] ℝ)
    (u : E) : ∑ l, b.repr u l * L (b l) = L u := by
  conv_rhs => rw [← b.sum_repr u]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Expansion of a bilinear form in a basis. -/
theorem hcli_sum_repr_mul_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ∑ i, ∑ j, b.repr v i * b.repr w j * Q (b i) (b j) = Q v w := by
  have h : ∀ i, ∑ j, b.repr v i * b.repr w j * Q (b i) (b j) = b.repr v i * Q (b i) w := by
    intro i
    rw [← hcli_sum_repr_mul b (Q (b i)) w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  simpa using hcli_sum_repr_mul b (Q.flip w) v

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of a bilinear-form-valued function evaluated at fixed vectors. -/
theorem hcli_fderiv_apply₂ {G : E → F →L[ℝ] F →L[ℝ] ℝ} {x₀ : E}
    (hG : DifferentiableAt ℝ G x₀) (a b : F) (v : E) :
    fderiv ℝ (fun x => G x a b) x₀ v = fderiv ℝ G x₀ v a b := by
  have h := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const a x₀)).clm_apply
    (hasFDerivAt_const b x₀)
  rw [h.fderiv]
  simp

/-- The derivative of a family of symmetric bilinear forms is symmetric. -/
theorem hcli_fderiv_symm {G : E → F →L[ℝ] F →L[ℝ] ℝ} {x₀ : E}
    (hG : DifferentiableAt ℝ G x₀) (hsym : ∀ x a b, G x a b = G x b a) (v : E) (a b : F) :
    fderiv ℝ G x₀ v a b = fderiv ℝ G x₀ v b a := by
  rw [← hcli_fderiv_apply₂ hG a b v, ← hcli_fderiv_apply₂ hG b a v]
  have h : (fun x => G x a b) = fun x => G x b a := funext fun x => hsym x a b
  rw [h]

/-- **(Deriv)** Differentiating `G(x)(W(x), u) = -2 DΦ(x) u` in the direction `v`. -/
theorem hcli_dual_deriv {G : E → E →L[ℝ] E →L[ℝ] ℝ} {W : E → E} {Φ : E → ℝ} {x₀ : E}
    (hG : DifferentiableAt ℝ G x₀) (hW : DifferentiableAt ℝ W x₀)
    (hΦ : DifferentiableAt ℝ (fderiv ℝ Φ) x₀)
    (hdual : ∀ᶠ x in 𝓝 x₀, ∀ u, G x (W x) u = -2 * fderiv ℝ Φ x u) (v u : E) :
    G x₀ (fderiv ℝ W x₀ v) u =
      -2 * fderiv ℝ (fderiv ℝ Φ) x₀ v u - fderiv ℝ G x₀ v (W x₀) u := by
  have h1 := (hG.hasFDerivAt.clm_apply hW.hasFDerivAt).clm_apply (hasFDerivAt_const u x₀)
  have h2 := (hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const u x₀)).const_mul (-2 : ℝ)
  have heq : (fun x => G x (W x) u) =ᶠ[𝓝 x₀] fun x => -2 * fderiv ℝ Φ x u := by
    filter_upwards [hdual] with x hx
    exact hx u
  have h4 := congrArg (fun L => L v) (h1.unique (h2.congr_of_eventuallyEq heq))
  simp at h4
  linarith

end Generic

/-! ## The chart at `y` -/

section Chart

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The coordinate change from the chart at `α` sends the model basis to the chart frame. -/
theorem hcli_tangentCoordChange_basis {α p : M}
    (hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    tangentCoordChange (𝓡 n) α p p (chartModelBasis (EuclideanSpace ℝ (Fin n)) i) =
      chartBasisVecFiber (I := 𝓡 n) α i p := by
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt_eq_core hp]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- The chart target is a neighbourhood of the centre. -/
theorem hcli_target_mem_nhds (y : M) :
    (extChartAt (𝓡 n) y).target ∈ 𝓝 (extChartAt (𝓡 n) y y) :=
  (isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)

/-- The Gram entries of the DG library are the entries of `G` in the model basis. -/
theorem hcli_chartGramOnE_eq (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) y).target)
    (l j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    chartGramOnE (I := 𝓡 n) g y l j z =
      homothetyChartMetric g y z (chartModelBasis (EuclideanSpace ℝ (Fin n)) l)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
  have hp : (extChartAt (𝓡 n) y).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    have h := (extChartAt (𝓡 n) y).map_target hz
    rwa [extChartAt_source] at h
  rw [chartGramOnE_def, chartGramMatrix_apply, homothetyChartMetric_apply]
  exact congrArg₂ (fun a c => g.inner ((extChartAt (𝓡 n) y).symm z) a c)
    (hcli_tangentCoordChange_basis hp l).symm (hcli_tangentCoordChange_basis hp j).symm

/-- Partial derivatives of the Gram entries are entries of `DG`. -/
theorem hcli_partialDeriv_chartGramOnE (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    (hG : DifferentiableAt ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y))
    (i l j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    partialDeriv i (chartGramOnE (I := 𝓡 n) g y l j) (extChartAt (𝓡 n) y y) =
      fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) i)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) l)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
  have hev : chartGramOnE (I := 𝓡 n) g y l j =ᶠ[𝓝 (extChartAt (𝓡 n) y y)]
      fun z => homothetyChartMetric g y z (chartModelBasis (EuclideanSpace ℝ (Fin n)) l)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
    filter_upwards [hcli_target_mem_nhds y] with z hz
    exact hcli_chartGramOnE_eq g y hz l j
  unfold partialDeriv
  rw [hev.fderiv_eq, hcli_fderiv_apply₂ hG]

/-- **(Diff)** `W̃` is smooth at the centre of the chart. -/
theorem homothetyChartField_contDiffAt (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    ContDiffAt ℝ ∞ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) := by
  have hs : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p => (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
        ⟨p, coneRadialHomothetyField g f p⟩).2) y :=
    (Bundle.contMDiffAt_section y).1 (contMDiff_coneRadialHomothetyField g f y)
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (extChartAt (𝓡 n) y).symm (extChartAt (𝓡 n) y y) :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt (hcli_target_mem_nhds y)
  have hc := hs.comp_of_eq hsymm (extChartAt_to_inv y)
  exact contMDiffAt_iff_contDiffAt.1 hc

/-- **(Dual)** Near the centre, `G(x)(W̃(x), u) = -2 DF(x) u`. -/
theorem homothetyChartField_dual (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M) :
    ∀ᶠ x in 𝓝 (extChartAt (𝓡 n) y y), ∀ u : EuclideanSpace ℝ (Fin n),
      homothetyChartMetric g y x (homothetyChartField g f y x) u =
        -2 * fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)) x u := by
  filter_upwards [hcli_target_mem_nhds y] with x hx u
  set p := (extChartAt (𝓡 n) y).symm x with hpdef
  have hpsrc : p ∈ (extChartAt (𝓡 n) y).source := (extChartAt (𝓡 n) y).map_target hx
  have hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    rwa [extChartAt_source] at hpsrc
  have hback : ∀ a : EuclideanSpace ℝ (Fin n),
      tangentCoordChange (𝓡 n) y p p (tangentCoordChange (𝓡 n) p y p a) = a := by
    intro a
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hpsrc⟩, mem_extChartAt_source p⟩]
    exact tangentCoordChange_self (mem_extChartAt_source p)
  have hint : extChartAt (𝓡 n) y p ∈ interior (extChartAt (𝓡 n) y).target := by
    rw [(isOpen_extChartAt_target y).interior_eq]
    exact (extChartAt (𝓡 n) y).map_source hpsrc
  have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (f : M → ℝ) p :=
    (f.contMDiff p).mdifferentiableAt (by simp)
  have hmf : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f : M → ℝ) p (tangentCoordChange (𝓡 n) y p p u) =
      fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)) x u := by
    have hT : tangentCoordChange (𝓡 n) y p p u =
        ∑ i, (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr u i •
          chartBasisVecFiber (I := 𝓡 n) y i p := by
      conv_lhs => rw [← (chartModelBasis (EuclideanSpace ℝ (Fin n))).sum_repr u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hcli_tangentCoordChange_basis hp]
      rfl
    have hsum : ∀ i, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f : M → ℝ) p
        (chartBasisVecFiber (I := 𝓡 n) y i p) =
          fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)) x
            (chartModelBasis (EuclideanSpace ℝ (Fin n)) i) := by
      intro i
      rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt y hfd hp hint,
        (extChartAt (𝓡 n) y).right_inv hx]
      rfl
    rw [hT, map_sum]
    simp_rw [map_smul, hsum]
    exact hcli_sum_repr_mul (chartModelBasis (EuclideanSpace ℝ (Fin n)))
      (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)) x) u
  have h1 : homothetyChartMetric g y x (homothetyChartField g f y x) u =
      g.inner p (coneRadialHomothetyField g f p) (tangentCoordChange (𝓡 n) y p p u) := by
    rw [homothetyChartMetric_apply]
    exact congrArg (fun a => g.inner p a (tangentCoordChange (𝓡 n) y p p u))
      (hback (coneRadialHomothetyField g f p))
  rw [h1, coneRadialHomothetyField, map_smul]
  change -(2 : ℝ) * g.inner p (gradientFun (I := 𝓡 n) g f p) (tangentCoordChange (𝓡 n) y p p u) = _
  have hi := inner_gradientFun (I := 𝓡 n) g (f : M → ℝ) p (tangentCoordChange (𝓡 n) y p p u)
  rw [← hmf]
  exact congrArg (fun r => -(2 : ℝ) * r) hi

/-- `∇²f` at `y` in the model basis of the chart at `y`. -/
theorem hcli_hessFun_eq_sum (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (y : M)
    (a c : EuclideanSpace ℝ (Fin n)) :
    hessFun (I := 𝓡 n) g f y a c =
      ∑ i, ∑ j, (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr a i *
        (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr c j *
          chartHessianTensor (I := 𝓡 n) g y f i j y := by
  simp only [hessFun, centeredChartTangentBasis_repr,
    centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- Second chart partials are entries of `D²F`. -/
theorem hcli_chartIteratedPartialDeriv_eq (f : M → ℝ) (y : M)
    (hF : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y f)) (extChartAt (𝓡 n) y y))
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    chartIteratedPartialDeriv (I := 𝓡 n) y f i j (extChartAt (𝓡 n) y y) =
      fderiv ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y f)) (extChartAt (𝓡 n) y y)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) i)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
  rw [chartIteratedPartialDeriv_def]
  unfold partialDeriv
  have h := hF.hasFDerivAt.clm_apply
    (hasFDerivAt_const (chartModelBasis (EuclideanSpace ℝ (Fin n)) j) (extChartAt (𝓡 n) y y))
  rw [h.fderiv]
  simp

/-- **(Hess)** The Hessian at `y` in terms of `D²F`, `DG` and `W̃`. -/
theorem hcli_hessFun_eq_formula (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (hG : DifferentiableAt ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y))
    (hF : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)))
      (extChartAt (𝓡 n) y y))
    (a c : EuclideanSpace ℝ (Fin n)) :
    hessFun (I := 𝓡 n) g f y a c =
      fderiv ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ))) (extChartAt (𝓡 n) y y) a c +
        (1 / 4) * (fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y) a
            (homothetyChartField g f y (extChartAt (𝓡 n) y y)) c +
          fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y) c
            (homothetyChartField g f y (extChartAt (𝓡 n) y y)) a -
          fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y)
            (homothetyChartField g f y (extChartAt (𝓡 n) y y)) a c) := by
  set b := chartModelBasis (EuclideanSpace ℝ (Fin n)) with hb
  set x₀ := extChartAt (𝓡 n) y y with hx₀
  set F := scalarOnE (I := 𝓡 n) y (f : M → ℝ) with hFdef
  set D := fderiv ℝ (homothetyChartMetric g y) x₀ with hD
  set Wv := homothetyChartField g f y x₀ with hWv
  set D2 := fderiv ℝ (fderiv ℝ F) x₀ with hD2
  have hsy : (extChartAt (𝓡 n) y).symm x₀ = y := extChartAt_to_inv y
  have hbase : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) y).baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  have hGm : ∀ m k, chartGramMatrix (I := 𝓡 n) g y y m k =
      homothetyChartMetric g y x₀ (b m) (b k) := by
    intro m k
    have h := hcli_chartGramOnE_eq g y (mem_extChartAt_target y) m k
    rw [chartGramOnE_def, hsy] at h
    exact h
  have hP : ∀ k, partialDeriv k F x₀ =
      -(1 / 2) * ∑ m, b.repr Wv m * chartGramMatrix (I := 𝓡 n) g y y m k := by
    intro k
    have hd : homothetyChartMetric g y x₀ Wv (b k) = -2 * fderiv ℝ F x₀ (b k) :=
      (homothetyChartField_dual g f y).self_of_nhds (b k)
    have hexp : homothetyChartMetric g y x₀ Wv (b k) =
        ∑ m, b.repr Wv m * homothetyChartMetric g y x₀ (b m) (b k) := by
      simpa using (hcli_sum_repr_mul b ((homothetyChartMetric g y x₀).flip (b k)) Wv).symm
    simp_rw [hGm]
    unfold partialDeriv
    rw [← hexp]
    linarith
  have hinv : ∀ m l, ∑ k, chartGramMatrix (I := 𝓡 n) g y y m k *
      chartInvGramMatrix (I := 𝓡 n) g y y k l = if m = l then 1 else 0 := by
    intro m l
    have h := congrFun (congrFun (chartGramMatrix_mul_chartInvGramMatrix (I := 𝓡 n) g y hbase) m) l
    rw [Matrix.mul_apply] at h
    rw [h, Matrix.one_apply]
  have hc : ∀ l, ∑ k, chartInvGramMatrix (I := 𝓡 n) g y y k l * partialDeriv k F x₀ =
      -(1 / 2) * b.repr Wv l := by
    intro l
    simp_rw [hP]
    have hswap : ∑ k, chartInvGramMatrix (I := 𝓡 n) g y y k l *
        (-(1 / 2) * ∑ m, b.repr Wv m * chartGramMatrix (I := 𝓡 n) g y y m k) =
        -(1 / 2) * ∑ m, b.repr Wv m * ∑ k, chartGramMatrix (I := 𝓡 n) g y y m k *
          chartInvGramMatrix (I := 𝓡 n) g y y k l := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    simp only [hinv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hB : ∀ i j, ∑ l, b.repr Wv l * (D (b i) (b l) (b j) + D (b j) (b l) (b i) -
      D (b l) (b i) (b j)) = D (b i) Wv (b j) + D (b j) Wv (b i) - D Wv (b i) (b j) := by
    intro i j
    have e1 := hcli_sum_repr_mul b ((D (b i)).flip (b j)) Wv
    have e2 := hcli_sum_repr_mul b ((D (b j)).flip (b i)) Wv
    have e3 := hcli_sum_repr_mul b ((D.flip (b i)).flip (b j)) Wv
    simp only [ContinuousLinearMap.flip_apply] at e1 e2 e3
    rw [← e1, ← e2, ← e3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hpd : ∀ i l j, partialDeriv i (chartGramOnE (I := 𝓡 n) g y l j) x₀ =
      D (b i) (b l) (b j) := fun i l j => hcli_partialDeriv_chartGramOnE g y hG i l j
  have hIt : ∀ i j, chartIteratedPartialDeriv (I := 𝓡 n) y (f : M → ℝ) i j x₀ =
      D2 (b i) (b j) := fun i j => hcli_chartIteratedPartialDeriv_eq _ y hF i j
  have hΓ : ∀ i j, ∑ k, chartChristoffel (I := 𝓡 n) g y i j k x₀ * partialDeriv k F x₀ =
      -(1 / 4) * (D (b i) Wv (b j) + D (b j) Wv (b i) - D Wv (b i) (b j)) := by
    intro i j
    simp only [chartChristoffel_def, hsy, hpd]
    rw [← hB i j]
    have hswap : ∑ k, (1 / 2 * ∑ l, chartInvGramMatrix (I := 𝓡 n) g y y k l *
        (D (b i) (b l) (b j) + D (b j) (b l) (b i) - D (b l) (b i) (b j))) *
          partialDeriv k F x₀ =
        ∑ l, (1 / 2) * (D (b i) (b l) (b j) + D (b j) (b l) (b i) - D (b l) (b i) (b j)) *
          ∑ k, chartInvGramMatrix (I := 𝓡 n) g y y k l * partialDeriv k F x₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc l]
    ring
  have hH : ∀ i j, chartHessianTensor (I := 𝓡 n) g y f i j y =
      D2 (b i) (b j) + (1 / 4) * (D (b i) Wv (b j) + D (b j) Wv (b i) - D Wv (b i) (b j)) := by
    intro i j
    have h := chartHessianTensor_def (I := 𝓡 n) g y (f : M → ℝ) i j y
    rw [← hx₀] at h
    rw [h, hIt, hΓ i j]
    ring
  have s1 := hcli_sum_repr_mul_mul b D2 a c
  have s2 := hcli_sum_repr_mul_mul b (D.flip Wv) a c
  have s3 := hcli_sum_repr_mul_mul b (D.flip Wv).flip a c
  have s4 := hcli_sum_repr_mul_mul b (D Wv) a c
  simp only [ContinuousLinearMap.flip_apply] at s2 s3
  have key : ∀ i j, b.repr a i * b.repr c j * (D2 (b i) (b j) +
      1 / 4 * (D (b i) Wv (b j) + D (b j) Wv (b i) - D Wv (b i) (b j))) =
      b.repr a i * b.repr c j * D2 (b i) (b j) +
        1 / 4 * (b.repr a i * b.repr c j * D (b i) Wv (b j)) +
        1 / 4 * (b.repr a i * b.repr c j * D (b j) Wv (b i)) -
        1 / 4 * (b.repr a i * b.repr c j * D Wv (b i) (b j)) := by
    intro i j
    ring
  rw [hcli_hessFun_eq_sum, ← hb]
  simp_rw [hH, key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [s1, s2, s3, s4]
  ring

end Chart

/-! ## (L3) -/

/-- **(L3) over (L2m).** `DG[W̃](v, w) + g(DW̃ v, w) + g(v, DW̃ w) = -2(∇²f(v, w) + ∇²f(w, v))`:
by (Deriv), `g(DW̃ v, w) = -2 D²F(v, w) - DG[v](W̃, w)` and symmetrically; by (Hess) and the
symmetry of `DG[W̃]` both sides equal
`-2 D²F(v, w) - 2 D²F(w, v) + DG[W̃](v, w) - DG[v](W̃, w) - DG[w](W̃, v)`. -/
theorem homothetyChartLieIdentity_of_metricDiff (hm : HomothetyChartMetricDiffStatement) :
    HomothetyChartLieIdentityStatement := by
  intro n M _ _ _ _ g f y v w
  have hG : DifferentiableAt ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y) := hm M g y
  have hW : DifferentiableAt ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) :=
    (homothetyChartField_contDiffAt g f y).differentiableAt (by simp)
  have hFc : ContDiffAt ℝ ∞ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)) (extChartAt (𝓡 n) y y) :=
    (scalarOnE_contDiffOn (I := 𝓡 n) y f.contMDiff).contDiffAt (hcli_target_mem_nhds y)
  have hF : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ)))
      (extChartAt (𝓡 n) y y) :=
    (hFc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsym : ∀ x a c, homothetyChartMetric g y x a c = homothetyChartMetric g y x c a := by
    intro x a c
    rw [homothetyChartMetric_apply, homothetyChartMetric_apply]
    exact g.symm _ _ _
  have hG0 : ∀ a c, g.inner y a c = homothetyChartMetric g y (extChartAt (𝓡 n) y y) a c :=
    fun a c => (homothetyChartMetric_self g y a c).symm
  have hdv := hcli_dual_deriv hG hW hF (homothetyChartField_dual g f y) v w
  have hdw := hcli_dual_deriv hG hW hF (homothetyChartField_dual g f y) w v
  have e1 : g.inner y (fderiv ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) v) w =
      -2 * fderiv ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ))) (extChartAt (𝓡 n) y y) v w -
        fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y) v
          (homothetyChartField g f y (extChartAt (𝓡 n) y y)) w := by
    exact (hG0 _ _).trans hdv
  have e2 : g.inner y v (fderiv ℝ (homothetyChartField g f y) (extChartAt (𝓡 n) y y) w) =
      -2 * fderiv ℝ (fderiv ℝ (scalarOnE (I := 𝓡 n) y (f : M → ℝ))) (extChartAt (𝓡 n) y y) w v -
        fderiv ℝ (homothetyChartMetric g y) (extChartAt (𝓡 n) y y) w
          (homothetyChartField g f y (extChartAt (𝓡 n) y y)) v := by
    exact ((hG0 _ _).trans (hsym _ _ _)).trans hdw
  have e3 := hcli_fderiv_symm hG hsym (homothetyChartField g f y (extChartAt (𝓡 n) y y)) w v
  rw [hcli_hessFun_eq_formula g f y hG hF v w, hcli_hessFun_eq_formula g f y hG hF w v, e1, e2, e3]
  ring

/-- **(Jc-L) over (L1) and (L2m)**: (L3) is proved over (L2m). -/
theorem homothetyMaxFlowLieDeriv_of_variational_metricDiff
    (h1 : HomothetyChartVariationalStatement) (hm : HomothetyChartMetricDiffStatement) :
    HomothetyMaxFlowLieDerivStatement :=
  homothetyMaxFlowLieDeriv_of_children h1 hm (homothetyChartLieIdentity_of_metricDiff hm)

end RicciFlow.Bamler.Structure
