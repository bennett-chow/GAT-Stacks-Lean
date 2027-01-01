/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Graph parametrization of an almost coisometric zero set, any dimensions

Dimension-free form of `FiberChartOfAmbientChartEuclid` (which is `ℝ⁴ → ℝ²`). Let `V`, `W`,
`P` be finite-dimensional real inner product spaces with `dim V = dim W + dim P`. If
`F : V → W` has derivative within `θ ≤ 1/100` of a coisometry `Lc` on the ball of radius `ρ`,
then:

* `exists_local_inverse_gen`: with an orthonormal coordinate `K : V → P` on `ker Lc`, the map
  `v ↦ (F v, K v)` restricts to a homeomorphism from `ball 0 ρ` onto an open set containing
  the closed ball of radius `(1/4 - θ)(9ρ/10)` about `(F 0, 0)`, with smooth inverse. This
  is the form with the level as a parameter (each level `b` gives the graph
  `v ↦ e.symm (b, v)`).
* `exists_graph_param_gen`: if `F 0 = 0`, the zero set near `0` is parametrized by a smooth
  injective `γ : P → V` on the ball of radius `ρ/10`, with `‖e‖² ≤ ‖dγ e‖² ≤ (3/2)‖e‖²`,
  which captures every zero of norm at most `(26/25)(ρ/20)` by a parameter in the ball of
  radius `ρ/20`.

The proof is the quantitative inverse function theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Function
open scoped ContDiff NNReal

namespace RicciFlow.Analysis.Manifold.Coarea.FiberChartGraphParamGen

variable {V W P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- An orthonormal complement of a coisometry `Lc : V → W`, valued in any space `P` of
dimension `dim V - dim W`. -/
theorem exists_coisometry_complement_gen
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ P)
    (Lc : V →L[ℝ] W) (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖) :
    ∃ K : V →L[ℝ] P, ∀ w, ‖w‖ ^ 2 = ‖Lc w‖ ^ 2 + ‖K w‖ ^ 2 := by
  have hLA : Lc ∘L ContinuousLinearMap.adjoint Lc = 1 := by
    have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      (ContinuousLinearMap.adjoint Lc)).mp hLc
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  have hLA' : ∀ u, Lc (ContinuousLinearMap.adjoint Lc u) = u := fun u => by
    simpa using DFunLike.congr_fun hLA u
  let S := LinearMap.ker (Lc : V →ₗ[ℝ] W)
  have hrange : LinearMap.range (Lc : V →ₗ[ℝ] W) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    exact ⟨ContinuousLinearMap.adjoint Lc u, hLA' u⟩
  have hS : Module.finrank ℝ S = Module.finrank ℝ P := by
    have h := LinearMap.finrank_range_add_finrank_ker (Lc : V →ₗ[ℝ] W)
    rw [hrange, finrank_top] at h
    change Module.finrank ℝ W + Module.finrank ℝ S = Module.finrank ℝ V at h
    omega
  let bS : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  let bP : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (finCongr hS.symm)
  let ι : S ≃ₗᵢ[ℝ] P := bS.repr.trans bP.repr.symm
  let Pr : V →L[ℝ] V := 1 - ContinuousLinearMap.adjoint Lc ∘L Lc
  have hPapp : ∀ w, Pr w = w - ContinuousLinearMap.adjoint Lc (Lc w) := fun w => rfl
  have hP : ∀ w, Pr w ∈ S := by
    intro w
    change Lc (Pr w) = 0
    rw [hPapp, map_sub, hLA', sub_self]
  refine ⟨(ι.toContinuousLinearEquiv : S →L[ℝ] P) ∘L Pr.codRestrict S hP, fun w => ?_⟩
  have hKw : ‖((ι.toContinuousLinearEquiv : S →L[ℝ] P) ∘L Pr.codRestrict S hP) w‖ =
      ‖w - ContinuousLinearMap.adjoint Lc (Lc w)‖ := by
    change ‖ι (Pr.codRestrict S hP w)‖ = _
    rw [LinearIsometryEquiv.norm_map, ← hPapp]
    rfl
  rw [hKw, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, hLc]
  ring

/-- A linear map between spaces of equal finite dimension with a positive lower bound is a
linear equivalence. -/
theorem exists_equiv_of_lower_bound_gen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (T : E →L[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hT : ∀ w, c * ‖w‖ ≤ ‖T w‖) : ∃ T' : E ≃L[ℝ] F, (T' : E →L[ℝ] F) = T := by
  have hinj : Injective T := by
    intro a a' h
    have h1 : c * ‖a - a'‖ ≤ ‖T (a - a')‖ := hT _
    rw [map_sub, h, sub_self, norm_zero] at h1
    have h2 : ‖a - a'‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  refine ⟨(LinearMap.linearEquivOfInjective (T : E →ₗ[ℝ] F) hinj hdim).toContinuousLinearEquiv,
    ?_⟩
  ext w
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
/-- A perturbation of `(Lc, K)` by at most `θ ≤ 1/100` in the first slot is bounded below by
`1/4` in the sup norm. -/
theorem prod_lower_bound_gen {Lc T : V →L[ℝ] W} {K : V →L[ℝ] P}
    (hK : ∀ w, ‖w‖ ^ 2 = ‖Lc w‖ ^ 2 + ‖K w‖ ^ 2) {θ : ℝ} (hθ : θ ≤ 1 / 100)
    (hT : ‖T - Lc‖ ≤ θ) (w : V) :
    (1 / 4 : ℝ) * ‖w‖ ≤ ‖(T.prod K) w‖ := by
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  have hw := hK w
  have hTw : ‖Lc w‖ - θ * ‖w‖ ≤ ‖T w‖ := by
    have h1 : ‖(T - Lc) w‖ ≤ θ * ‖w‖ := (T - Lc).le_of_opNorm_le hT w
    rw [sub_apply] at h1
    have h2 := norm_sub_norm_le (Lc w) (Lc w - T w)
    rw [sub_sub_cancel] at h2
    rw [← norm_neg (T w - Lc w), neg_sub] at h1
    linarith
  by_cases hb : (1 / 4 : ℝ) * ‖w‖ ≤ ‖K w‖
  · exact hb.trans (le_max_right _ _)
  · replace hb := not_le.mp hb
    have ha : ‖w‖ / 2 ≤ ‖Lc w‖ := by
      nlinarith [norm_nonneg w, norm_nonneg (K w), norm_nonneg (Lc w)]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [norm_nonneg w]

/-- **Local inverse of `(F, K)`, with the level as a parameter.** For `F : V → W` whose
derivative is within `θ ≤ 1/100` of a coisometry `Lc` on `ball 0 ρ`, and an orthonormal
complement `K` of `Lc`, the map `v ↦ (F v, K v)` is a partial homeomorphism with source
`ball 0 ρ`, its target contains the closed ball of radius `(1/4 - θ)(9ρ/10)` about
`(F 0, 0)`, its inverse is smooth on the target, and at every target point the derivative of
the inverse is the inverse of `(dF, K)`. -/
theorem exists_local_inverse_gen [Nontrivial P]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ P)
    {F : V → W} {Lc : V →L[ℝ] W} {K : V →L[ℝ] P}
    (hK : ∀ w, ‖w‖ ^ 2 = ‖Lc w‖ ^ 2 + ‖K w‖ ^ 2)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (0 : ℝ) (1 / 100))
    (hF : ContDiffOn ℝ ∞ F (ball 0 ρ))
    (hderiv : ∀ v ∈ ball (0 : V) ρ, ‖fderiv ℝ F v - Lc‖ ≤ θ) :
    ∃ e : OpenPartialHomeomorph V (W × P), e.source = ball 0 ρ ∧
      (∀ v, e v = (F v, K v)) ∧
      closedBall (F 0, (0 : P)) ((1 / 4 - θ) * (9 * ρ / 10)) ⊆ e.target ∧
      ∀ q ∈ e.target, ∃ D : V ≃L[ℝ] W × P,
        (D : V →L[ℝ] W × P) = (fderiv ℝ F (e.symm q)).prod K ∧
        HasFDerivAt e.symm (D.symm : W × P →L[ℝ] V) q ∧ ContDiffAt ℝ ∞ e.symm q := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    have := Module.finrank_pos (R := ℝ) (M := P)
    omega)
  let H : V → W × P := fun v => (F v, K v)
  have hFd : ∀ p ∈ ball (0 : V) ρ, DifferentiableAt ℝ F p := fun p hp =>
    (hF.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hp)
  have hHd : ∀ p ∈ ball (0 : V) ρ, HasFDerivAt H ((fderiv ℝ F p).prod K) p := fun p hp =>
    (hFd p hp).hasFDerivAt.prodMk K.hasFDerivAt
  have hHc : ∀ p ∈ ball (0 : V) ρ, ContDiffAt ℝ ∞ H p := fun p hp =>
    (hF.contDiffAt (isOpen_ball.mem_nhds hp)).prodMk K.contDiff.contDiffAt
  have hdim' : Module.finrank ℝ V = Module.finrank ℝ (W × P) := by
    rw [Module.finrank_prod, hdim]
  have hDequiv : ∀ p ∈ ball (0 : V) ρ, ∃ D : V ≃L[ℝ] W × P,
      (D : V →L[ℝ] W × P) = (fderiv ℝ F p).prod K := fun p hp =>
    exists_equiv_of_lower_bound_gen hdim' _ (by norm_num : (0 : ℝ) < 1 / 4)
      (prod_lower_bound_gen hK hθ1 (hderiv p hp))
  obtain ⟨f', hf'⟩ := exists_equiv_of_lower_bound_gen hdim' (Lc.prod K)
    (by norm_num : (0 : ℝ) < 1 / 4) (prod_lower_bound_gen hK hθ1 (by simpa using hθ0))
  have hpos : 0 < ‖(f'.symm : W × P →L[ℝ] V)‖ := f'.norm_symm_pos
  have hN : ‖(f'.symm : W × P →L[ℝ] V)‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    have h := prod_lower_bound_gen hK hθ1 (T := Lc) (by simpa using hθ0) (f'.symm q)
    rw [← hf', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [ContinuousLinearEquiv.coe_coe]
    linarith
  have hinvN : (1 / 4 : ℝ) ≤ ‖(f'.symm : W × P →L[ℝ] V)‖⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hpos hN
  let c : ℝ≥0 := ⟨θ, hθ0⟩
  have hc : c < ‖(f'.symm : W × P →L[ℝ] V)‖₊⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnnorm]
    change θ < _
    linarith
  have hbound : ∀ p ∈ ball (0 : V) ρ, ‖fderiv ℝ H p - Lc.prod K‖ ≤ θ := by
    intro p hp
    rw [(hHd p hp).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hθ0 fun w => ?_
    rw [sub_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.prod_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := (fderiv ℝ F p - Lc).le_of_opNorm_le (hderiv p hp) w
      simpa using h1
    · simp only [Prod.snd_sub, sub_self, norm_zero]
      positivity
  have hA : ApproximatesLinearOn H (f' : V →L[ℝ] W × P) (ball 0 ρ) c := by
    intro x hx y hy
    rw [hf']
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' (f := H) (φ := Lc.prod K)
      (fun p hp => (hHd p hp).differentiableAt) hbound (convex_ball 0 ρ) hy hx
  let e := hA.toOpenPartialHomeomorph H (ball 0 ρ) (Or.inr hc) isOpen_ball
  have htarget := hA.closedBall_subset_target (Or.inr hc) isOpen_ball (b := 0)
    (ε := 9 * ρ / 10) (by linarith) (closedBall_subset_ball (by linarith))
  refine ⟨e, rfl, fun v => rfl, ?_, ?_⟩
  · intro q hq
    apply htarget
    have hH0 : H 0 = (F 0, (0 : P)) := by simp [H]
    rw [hH0]
    refine closedBall_subset_closedBall ?_ hq
    have hX : (1 / 4 : ℝ) - θ ≤
        ((‖(f'.symm : W × P →L[ℝ] V)‖₊⁻¹ : ℝ≥0) : ℝ) - (c : ℝ) := by
      rw [NNReal.coe_inv, coe_nnnorm]
      change _ ≤ _ - θ
      linarith
    exact mul_le_mul_of_nonneg_right hX (by linarith)
  · intro q hq
    have hsrc : e.symm q ∈ ball (0 : V) ρ := e.map_target hq
    obtain ⟨D, hD⟩ := hDequiv (e.symm q) hsrc
    have hHD : HasFDerivAt e (D : V →L[ℝ] W × P) (e.symm q) := by
      rw [hD]
      exact hHd _ hsrc
    exact ⟨D, hD, e.hasFDerivAt_symm hq hHD, e.contDiffAt_symm hq hHD (hHc _ hsrc)⟩

/-- **Graph parametrization of an almost coisometric zero set**, any dimensions. If
`dim V = dim W + dim P`, `F : V → W` is smooth on `ball 0 ρ` with `F 0 = 0` and derivative
within `θ ≤ 1/100` of a coisometry `Lc`, there is a smooth `γ : P → V` with `γ 0 = 0`,
injective on `ball 0 (ρ/10)`, mapping it into `ball 0 ρ ∩ {F = 0}`, with
`‖e‖² ≤ ‖dγ e‖² ≤ (3/2)‖e‖²` there, whose image of `ball 0 (ρ/20)` contains every zero of
`F` of norm at most `(26/25)(ρ/20)`. -/
theorem exists_graph_param_gen [Nontrivial P]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ P)
    {F : V → W} {Lc : V →L[ℝ] W}
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (0 : ℝ) (1 / 100))
    (hF : ContDiffOn ℝ ∞ F (ball 0 ρ)) (hF0 : F 0 = 0)
    (hderiv : ∀ v ∈ ball (0 : V) ρ, ‖fderiv ℝ F v - Lc‖ ≤ θ) :
    ∃ γ : P → V,
      γ 0 = 0 ∧ ContDiffOn ℝ ∞ γ (ball 0 (ρ / 10)) ∧ InjOn γ (ball 0 (ρ / 10)) ∧
      (∀ v ∈ ball (0 : P) (ρ / 10), γ v ∈ ball 0 ρ ∧ F (γ v) = 0) ∧
      (∀ v ∈ ball (0 : P) (ρ / 10), ∀ e,
        ‖e‖ ^ 2 ≤ ‖fderiv ℝ γ v e‖ ^ 2 ∧ ‖fderiv ℝ γ v e‖ ^ 2 ≤ 3 / 2 * ‖e‖ ^ 2) ∧
      (∀ w : V, ‖w‖ ≤ 26 / 25 * (ρ / 20) → F w = 0 →
        ∃ v ∈ ball (0 : P) (ρ / 20), γ v = w) := by
  obtain ⟨K, hK⟩ := exists_coisometry_complement_gen hdim Lc hLc
  have hKle : ∀ w, ‖K w‖ ≤ ‖w‖ := fun w => by
    have h := hK w
    nlinarith [norm_nonneg (K w), norm_nonneg w, sq_nonneg ‖Lc w‖]
  obtain ⟨e, hsrc, happ, htarget, hsymm⟩ :=
    exists_local_inverse_gen hdim hK hρ hθ hF hderiv
  obtain ⟨hθ0, hθ1⟩ := hθ
  let a : P → W × P := fun v => (0, (21 / 20 : ℝ) • v)
  have hamem : ∀ v ∈ ball (0 : P) (ρ / 10), a v ∈ e.target := by
    intro v hv
    apply htarget
    rw [hF0, mem_closedBall, dist_eq_norm, Prod.norm_def]
    rw [mem_ball, dist_zero_right] at hv
    have hv' : ‖(21 / 20 : ℝ) • v‖ = 21 / 20 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp only [a, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_zero, hv']
    have hR : 21 / 20 * ‖v‖ ≤ (1 / 4 - θ) * (9 * ρ / 10) := by nlinarith
    exact max_le (le_trans (by positivity) hR) hR
  let γ : P → V := fun v => e.symm (a v)
  have hγsrc : ∀ v ∈ ball (0 : P) (ρ / 10), γ v ∈ ball 0 ρ := fun v hv => by
    rw [← hsrc]
    exact e.map_target (hamem v hv)
  have hγH : ∀ v ∈ ball (0 : P) (ρ / 10), e (γ v) = a v := fun v hv =>
    e.right_inv (hamem v hv)
  have hγF : ∀ v ∈ ball (0 : P) (ρ / 10), F (γ v) = 0 := fun v hv => by
    have h := congrArg Prod.fst (hγH v hv)
    rwa [happ] at h
  have hγK : ∀ v ∈ ball (0 : P) (ρ / 10), K (γ v) = (21 / 20 : ℝ) • v := fun v hv => by
    have h := congrArg Prod.snd (hγH v hv)
    rwa [happ] at h
  have h0src : (0 : V) ∈ e.source := by
    rw [hsrc]
    exact mem_ball_self hρ
  have hγ0 : γ 0 = 0 := by
    have ha0 : a 0 = e 0 := by
      rw [happ, hF0, map_zero]
      change ((0 : W), (21 / 20 : ℝ) • (0 : P)) = _
      rw [smul_zero]
    change e.symm (a 0) = 0
    rw [ha0]
    exact e.left_inv h0src
  have hda : ∀ v : P, HasFDerivAt a ((0 : P →L[ℝ] W).prod
      ((21 / 20 : ℝ) • ContinuousLinearMap.id ℝ P)) v := fun v =>
    (hasFDerivAt_const (0 : W) v).prodMk ((hasFDerivAt_id v).const_smul (21 / 20 : ℝ))
  have hγderiv : ∀ v ∈ ball (0 : P) (ρ / 10), ∃ D : V ≃L[ℝ] W × P,
      (D : V →L[ℝ] W × P) = (fderiv ℝ F (γ v)).prod K ∧
      HasFDerivAt γ ((D.symm : W × P →L[ℝ] V).comp ((0 : P →L[ℝ] W).prod
        ((21 / 20 : ℝ) • ContinuousLinearMap.id ℝ P))) v ∧ ContDiffAt ℝ ∞ γ v := by
    intro v hv
    obtain ⟨D, hD, hsd, hcd⟩ := hsymm (a v) (hamem v hv)
    refine ⟨D, hD, hsd.comp v (hda v), ?_⟩
    exact hcd.comp v (contDiffAt_const.prodMk (contDiffAt_id.const_smul _))
  have hbounds : ∀ v ∈ ball (0 : P) (ρ / 10), ∀ u : P,
      ‖u‖ ^ 2 ≤ ‖fderiv ℝ γ v u‖ ^ 2 ∧ ‖fderiv ℝ γ v u‖ ^ 2 ≤ 3 / 2 * ‖u‖ ^ 2 := by
    intro v hv u
    obtain ⟨D, hD, hγd, -⟩ := hγderiv v hv
    rw [hγd.fderiv]
    set w := ((D.symm : W × P →L[ℝ] V).comp ((0 : P →L[ℝ] W).prod
        ((21 / 20 : ℝ) • ContinuousLinearMap.id ℝ P))) u with hw
    have hDw : D w = (0, (21 / 20 : ℝ) • u) := by
      rw [hw]
      simp
    have hDw' : ((fderiv ℝ F (γ v)).prod K) w = (0, (21 / 20 : ℝ) • u) := by
      rw [← hD, ContinuousLinearEquiv.coe_coe]
      exact hDw
    rw [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hDw'
    obtain ⟨hdF, hKw⟩ := hDw'
    have hLw : ‖Lc w‖ ≤ θ * ‖w‖ := by
      have h1 := (fderiv ℝ F (γ v) - Lc).le_of_opNorm_le (hderiv _ (hγsrc v hv)) w
      rw [sub_apply, hdF, zero_sub, norm_neg] at h1
      exact h1
    have hKn : ‖K w‖ = 21 / 20 * ‖u‖ := by
      rw [hKw, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpy := hK w
    rw [hKn] at hpy
    have hLw2 : ‖Lc w‖ ^ 2 ≤ θ ^ 2 * ‖w‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hLw 2
      rw [mul_pow] at h2
      exact h2
    have hθ2 : θ ^ 2 ≤ 1 / 10000 := by nlinarith
    constructor
    · nlinarith [sq_nonneg ‖Lc w‖, sq_nonneg ‖u‖]
    · nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖u‖,
        mul_le_mul_of_nonneg_right hθ2 (sq_nonneg ‖w‖)]
  have hinj : InjOn γ (ball 0 (ρ / 10)) := by
    intro v hv v' hv' h
    have h1 := hγK v hv
    rw [h, hγK v' hv'] at h1
    exact (smul_right_injective P (by norm_num : (21 / 20 : ℝ) ≠ 0) h1).symm
  have hcover : ∀ w : V, ‖w‖ ≤ 26 / 25 * (ρ / 20) → F w = 0 →
      ∃ v ∈ ball (0 : P) (ρ / 20), γ v = w := by
    intro w hw hFw
    have hwball : w ∈ e.source := by
      rw [hsrc, mem_ball, dist_zero_right]
      linarith
    refine ⟨(20 / 21 : ℝ) • K w, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := hKle w
      nlinarith
    · have hav : a ((20 / 21 : ℝ) • K w) = e w := by
        rw [happ]
        change ((0 : W), (21 / 20 : ℝ) • (20 / 21 : ℝ) • K w) = (F w, K w)
        rw [hFw, smul_smul]
        norm_num
      change e.symm (a _) = w
      rw [hav]
      exact e.left_inv hwball
  refine ⟨γ, hγ0, fun v hv => ?_, hinj, fun v hv => ⟨hγsrc v hv, hγF v hv⟩, hbounds, hcover⟩
  obtain ⟨_, _, _, h⟩ := hγderiv v hv
  exact h.contDiffWithinAt

end RicciFlow.Analysis.Manifold.Coarea.FiberChartGraphParamGen
