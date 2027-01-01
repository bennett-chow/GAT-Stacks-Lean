/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelTranslation
import RicciFlow.Analysis.Manifold.LocalFlowMetricPairing

/-! # Radial flows of parallel coordinates are translations

Dimension-`n` port (Lane C) of `ConeLimitParallelRadial`: `𝓡 4`, `Fin 4`, `4 - k` become
`𝓡 n`, `Fin n`, `n - k`; declarations carry the suffix `Gen` (namespace `ParallelRadialGen`).

`parallelRadialFlowTranslation` proves `ParallelRadialFlowTranslationStatementGen' k`
(`ConeLimitParallelTranslation.lean`) by the Jacobi-field argument.

* `∇² yₐ = 0` gives `∇(∇yₐ) = 0` (`hessFun_eq_cov_local`), so every `Z_c = Σ cₐ ∇yₐ` is
  parallel, and along any smooth curve `D (Σ cₐ(r) ∇yₐ) = Σ cₐ'(r) ∇yₐ`.
* Isometry: for `K(τ) = dΦ(·, τ s) v` the symmetry `D_τ ∂_r = D_r ∂_τ` gives
  `D_τ K = ∇_K Z_s = 0`, so `g(K_v, K_w)` is constant on `[0, 1]`.
* Differential in `s`: for `J(τ) = ∂ᵤ Φ(p, τ (s + u σ))|_{u = 0}` the same symmetry gives
  `D_τ J = Z_σ`, so `V = J - τ Z_σ` is parallel with `V(0) = 0`; `|V|²` is constant, so
  `V(1) = 0`, which is `dΦ_s σ = Z_σ`.

The two-parameter variations must be smooth on all of `ℝ × ℝ`, so the parameters are
composed with smooth clamps (`exists_smooth_clamp`) equal to the identity near `[0, 1]`
(resp. near `0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open RicciFlow.Analysis.Manifold.LocalFlowMetricPairing
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace RicciFlow.Bamler.Structure.ParallelRadialGen

/-- A smooth map `ℝ → ℝ` with values in `ball c R` that is the identity on `ball c r`. -/
theorem exists_smooth_clamp (c r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, |θ x - c| < R) ∧ ∀ x, |x - c| < r → θ x = x := by
  let b : ContDiffBump c := ⟨r, R, hr, hrR⟩
  refine ⟨fun x => c + b x * (x - c), ?_, ?_, ?_⟩
  · exact contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  · intro x
    simp only [add_sub_cancel_left, abs_mul]
    by_cases hb : b x = 0
    · rw [hb]; simp; linarith
    · have hx : x ∈ Metric.ball c R := by rw [← b.support_eq]; exact hb
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have h0 : 0 ≤ b x := b.nonneg
      have h1 : b x ≤ 1 := b.le_one
      rw [abs_of_nonneg h0]
      nlinarith [abs_nonneg (x - c)]
  · intro x hx
    have h1 : b x = 1 :=
      b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hx.le)
    simp [h1]

/-- The clamp is the identity on a neighbourhood of each point of `ball c r`. -/
theorem clamp_eventuallyEq {θ : ℝ → ℝ} {c r : ℝ} (hθ : ∀ x, |x - c| < r → θ x = x) {x : ℝ}
    (hx : |x - c| < r) : θ =ᶠ[𝓝 x] id := by
  have ho : IsOpen {y : ℝ | |y - c| < r} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact hθ y hy

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Along a family `Φ` with `∂ₛ Φ(x, t) = X(Φ(x, t))` at one time `t`,
`D_s dΦₛ v = ∇_{dΦₜ v} X` at `t` (the one-time form of `covDerivAlong_localFlow`). -/
theorem covDerivAlong_localFlow_at (g : SmoothRiemannianMetric I M)
    (X : ∀ y : M, TangentSpace I y) (hX : ∀ y : M, MDiffAt (T% X) y)
    (Φ : M → ℝ → M) {U : Set M} (hU : IsOpen U)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (U ×ˢ univ))
    {t : ℝ} (hΦ : ∀ x ∈ U, HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ x t))))
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    covDerivAlong (I := I) g (fun s : ℝ => Φ x s)
        (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x v) t =
      (LeviCivita (I := I) g) X (Φ x t) (mfderiv I I (fun x' => Φ x' t) x v) := by
  classical
  obtain ⟨cc, hcc, hcc0, hccU, hccv⟩ := exists_chartLine_into (I := I) hU hx v
  subst hcc0
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  have hjAt : ∀ y ∈ U, ∀ s : ℝ,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (y, s) :=
    fun y hy s => hjoint.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ s⟩)
  have hdiffΦ : ∀ u : ℝ, ∀ y ∈ U, MDifferentiableAt I I (fun x' => Φ x' u) y := by
    intro u y hy
    have h : ContMDiffAt I I ∞ (fun x' => Φ x' u) y :=
      (hjAt y hy u).comp y (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h.mdifferentiableAt (by simp)
  set Gg : ℝ → ℝ → M := fun s r => Φ (cc r) s with hGg_def
  have hGsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => Gg p.1 p.2) :=
    hjoint.comp_contMDiff ((hcc.comp contMDiff_snd).prodMk contMDiff_fst)
      (fun p => ⟨hccU p.2, mem_univ _⟩)
  have hGg_var : IsSmoothVariation (I := I) Gg := hGsm.of_le h8le
  have hcc_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I cc 0 :=
    hcc.contMDiffAt.mdifferentiableAt (by simp)
  have hchain : ∀ u : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Φ (cc w) u) 0 (1 : ℝ) =
      mfderiv I I (fun x' => Φ x' u) (cc 0) v := by
    intro u
    have hg : MDifferentiableAt I I (fun x' => Φ x' u) (cc 0) := hdiffΦ u (cc 0) hx
    have hcompeq : (fun w : ℝ => Φ (cc w) u) = (fun x' => Φ x' u) ∘ cc := rfl
    rw [hcompeq, mfderiv_comp 0 hg hcc_mdiff]
    exact congrArg (mfderiv I I (fun x' => Φ x' u) (cc 0)) hccv
  have hsec : ∀ r : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ) =
      X (Φ (cc r) t) := by
    intro r
    change mfderiv 𝓘(ℝ, ℝ) I (Φ (cc r)) t (1 : ℝ) = _
    rw [(hΦ (cc r) (hccU r)).mfderiv]
    exact one_smul ℝ _
  have hcomm_t := congrFun (commute_ds_dt_intrinsic_shifted (I := I) g Gg hGg_var 0) t
  have hL : covDerivAlong (I := I) g (fun s' : ℝ => Gg s' 0)
        (fun s' : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg s' w) 0 (1 : ℝ)) t
      = covDerivAlong (I := I) g (fun s' : ℝ => Φ (cc 0) s')
        (fun s' : ℝ => mfderiv I I (fun x' => Φ x' s') (cc 0) v) t := by
    refine covDerivAlong_locality' (I := I) g _ _ _ _ t rfl ?_ ?_
    · exact (hGsm.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt
    · refine Filter.Eventually.of_forall fun s' => ?_
      change (TotalSpace.mk' E (Φ (cc 0) s')
          (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Φ (cc w) s') 0 (1 : ℝ)) : TangentBundle I M) = _
      rw [hchain s']
  have hR : covDerivAlong (I := I) g (fun r : ℝ => Gg t r)
        (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ)) 0
      = (LeviCivita (I := I) g) X (Φ (cc 0) t)
        (mfderiv I I (fun x' => Φ x' t) (cc 0) v) := by
    have hγsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => Φ (cc r) t) :=
      hjoint.comp_contMDiff (hcc.prodMk contMDiff_const) (fun r => ⟨hccU r, mem_univ _⟩)
    have hstep : covDerivAlong (I := I) g (fun r : ℝ => Gg t r)
          (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ)) 0
        = covDerivAlong (I := I) g (fun r : ℝ => Φ (cc r) t)
          (fun r : ℝ => X (Φ (cc r) t)) 0 := by
      refine covDerivAlong_locality' (I := I) g _ _ _ _ 0 rfl ?_ ?_
      · exact hγsm.continuous.continuousAt
      · refine Filter.Eventually.of_forall fun r => ?_
        change (TotalSpace.mk' E (Φ (cc r) t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ)) : TangentBundle I M) = _
        rw [hsec r]
    rw [hstep, covDerivAlong_restrict_eq_leviCivita (I := I) g (fun r : ℝ => Φ (cc r) t)
      X 0 hγsm (hX _)]
    rw [hchain t]
  exact hL.symm.trans (hcomm_t.trans hR)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The chart representative of the variation field `τ ↦ ∂ᵤ f(τ, u)|_{u = 0}` along
`τ ↦ f(τ, 0)` is differentiable at every `τ₀`. -/
theorem variation_field_chartRep_differentiableAt (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (τ₀ : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) (fun τ => f τ 0)
      (fun τ => mfderiv 𝓘(ℝ, ℝ) I (fun w => f τ w) 0 (1 : ℝ)) τ₀) τ₀ := by
  set fsh : ℝ → ℝ → M := fun a b => f (τ₀ + a) b with hfsh
  have hfsh_var : IsSmoothVariation (I := I) fsh :=
    (hf : ContMDiff _ _ _ _).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hd := slice_longitudinalField_transverse_chartRep_differentiableAt (I := I) fsh
    hfsh_var 0
  have hrep : chartRepAt (I := I) (fun a => fsh a 0)
      (fun a => mfderiv 𝓘(ℝ, ℝ) I (fun w => fsh a w) 0 (1 : ℝ)) 0 =
      fun a => chartRepAt (I := I) (fun τ => f τ 0)
        (fun τ => mfderiv 𝓘(ℝ, ℝ) I (fun w => f τ w) 0 (1 : ℝ)) τ₀ (τ₀ + a) := by
    funext a
    rw [chartRepAt_apply, chartRepAt_apply]
    simp only [fsh, add_zero]
  rw [hrep] at hd
  have hsub : DifferentiableAt ℝ (fun x : ℝ => x - τ₀) τ₀ := differentiableAt_id.sub_const τ₀
  have hd' : DifferentiableAt ℝ (fun a => chartRepAt (I := I) (fun τ => f τ 0)
      (fun τ => mfderiv 𝓘(ℝ, ℝ) I (fun w => f τ w) 0 (1 : ℝ)) τ₀ (τ₀ + a))
      ((fun x : ℝ => x - τ₀) τ₀) := by
    simpa using hd
  have hc := hd'.comp (f := fun x : ℝ => x - τ₀) τ₀ hsub
  convert hc using 1
  funext x
  simp only [Function.comp_apply, add_sub_cancel]

end Generic

section Four

variable {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : ℕ}

/-- A function with vanishing Hessian has parallel gradient. -/
theorem leviCivita_gradient_eq_zero (g : SmoothRiemannianMetric (𝓡 n) N) {f : N → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : N} (hx : hessTensorAt g f x = 0)
    (v : TangentSpace (𝓡 n) x) :
    (LeviCivita (I := 𝓡 n) g) (fun y => gradientFun g f y) x v = 0 := by
  set w : TangentSpace (𝓡 n) x :=
    (LeviCivita (I := 𝓡 n) g).toFun (fun b => gradFun (I := 𝓡 n) g f b) x v with hw
  have h := hessFun_eq_cov_local (I := 𝓡 n) g isOpen_univ hf.contMDiffOn (mem_univ x) v w
  have h0 := hessTensorAt_apply g f x v w
  rw [hx] at h0
  have hww : g.inner x w w = 0 := by
    rw [← h, ← h0]
    rfl
  change w = 0
  by_contra hne
  exact (g.pos x w hne).ne' hww

/-- Euclidean space `ℝⁿ`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

omit [T2Space N] in
/-- Finite combinations of smooth fields are smooth. -/
theorem contMDiff_comb (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N))) (c : 𝔼 k) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, ∑ a, c a • X a y⟩ : TangentBundle (𝓡 n) N)) :=
  ContMDiff.sum_section (t := fun a y => c a • X a y)
    (fun a _ => (hXs a).const_smul_section (a := c a))

/-- Along any smooth curve, `D (Σ cₐ(r) Xₐ) = Σ cₐ'(r) Xₐ` for parallel fields `Xₐ`. -/
theorem covDerivAlong_parallel_sum (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (c : Fin k → ℝ → ℝ) {t : ℝ}
    (hc : ∀ a, DifferentiableAt ℝ (c a) t) :
    covDerivAlong (I := 𝓡 n) g γ (fun r => ∑ a, c a r • X a (γ r)) t =
      ∑ a, deriv (c a) t • X a (γ t) :=
  covDerivAlong_expand g γ Finset.univ c (fun a r => X a (γ r)) t (fun a _ => hc a)
    (fun a _ => chartRepAt_restrict_differentiableAt (hγ.of_le (by simp)) (X a) (hXs a) t)
    (fun a _ => by
      rw [covDerivAlong_restrict_eq_leviCivita g γ (X a) t hγ
        ((hXs a).mdifferentiableAt (by simp)), hLC])

omit [T2Space N] in
/-- The chart representative of `Σ cₐ(r) Xₐ(γ r)` is differentiable. -/
theorem chartRepAt_parallel_sum_differentiableAt
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (c : Fin k → ℝ → ℝ) {t : ℝ}
    (hc : ∀ a, DifferentiableAt ℝ (c a) t) :
    DifferentiableAt ℝ (chartRepAt (I := 𝓡 n) γ (fun r => ∑ a, c a r • X a (γ r)) t) t := by
  rw [chartRepAt_sum Finset.univ γ (fun a r => c a r • X a (γ r)) t]
  refine DifferentiableAt.fun_sum fun a _ => ?_
  rw [chartRepAt_smulFun γ (c a) (fun r => X a (γ r)) t]
  exact (hc a).smul (chartRepAt_restrict_differentiableAt (hγ.of_le (by simp)) (X a) (hXs a) t)

/-- Constant combinations of parallel fields are parallel. -/
theorem leviCivita_comb_eq_zero (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    (c : 𝔼 k) (y : N) (v : TangentSpace (𝓡 n) y) :
    (LeviCivita (I := 𝓡 n) g) (fun z => ∑ a, c a • X a z) y v = 0 := by
  obtain ⟨cc, hcc, hcc0, -, hccv⟩ :=
    exists_chartLine_into (I := 𝓡 n) isOpen_univ (mem_univ y) v
  subst hcc0
  have hZ := ((contMDiff_comb X hXs c) (cc 0)).mdifferentiableAt (by simp)
  rw [← hccv, ← covDerivAlong_restrict_eq_leviCivita g cc _ 0 hcc hZ]
  have h := covDerivAlong_parallel_sum g X hXs hLC hcc (fun a _ => c a) (t := 0)
    (fun a => differentiableAt_const _)
  simpa using h

/-- The radial clamp: identity near `[0, 1]`, and `θ(τ) x ∈ B(0, ε)` whenever
`‖x‖ ≤ (ε + ‖s‖) / 2`. -/
theorem exists_radial_clamp {ε : ℝ} (hε : 0 < ε) {s : 𝔼 k} (hs : ‖s‖ < ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ τ ∈ Icc (0 : ℝ) 1, θ =ᶠ[𝓝 τ] id) ∧ θ 0 = 0 ∧
      θ 1 = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ (ε + ‖s‖) / 2 →
        ∀ τ, θ τ • x ∈ Metric.ball 0 ε := by
  set δ : ℝ := (ε - ‖s‖) / (2 * ε) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  obtain ⟨θ, hθs, hθR, hθid⟩ :=
    exists_smooth_clamp (1 / 2) (1 / 2 + δ / 2) (1 / 2 + δ) (by linarith) (by linarith)
  have hin : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - 1 / 2| < 1 / 2 + δ / 2 := fun τ hτ =>
    abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨θ, hθs, fun τ hτ => clamp_eventuallyEq hθid (hin τ hτ),
    hθid 0 (hin 0 ⟨le_rfl, zero_le_one⟩), hθid 1 (hin 1 ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro x hx τ
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
  have h1 : |θ τ| < 1 + δ := by
    have h2 := hθR τ
    have h3 := abs_sub_abs_le_abs_sub (θ τ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
    linarith
  have hkey : (1 + δ) * ((ε + ‖s‖) / 2) = ε - (ε - ‖s‖) ^ 2 / (4 * ε) := by
    rw [hδ]; field_simp; ring
  have hpos : 0 < (ε - ‖s‖) ^ 2 / (4 * ε) := div_pos (pow_pos (by linarith) 2) (by linarith)
  calc |θ τ| * ‖x‖ ≤ (1 + δ) * ‖x‖ := by gcongr
    _ ≤ (1 + δ) * ((ε + ‖s‖) / 2) := by gcongr
    _ < ε := by rw [hkey]; linarith

/-- **Isometry.** `Φ(·, s)` preserves `g` on tangent vectors. -/
theorem radial_isometry (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {W : Set N} (hW : IsOpen W) {ε : ℝ} (hε : 0 < ε) (Φ : N → 𝔼 k → N)
    (hΦs : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) (𝓡 n) ∞
      (fun p : N × 𝔼 k => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε))
    (hΦ0 : ∀ p ∈ W, Φ p 0 = p)
    (hrad : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔼 k) ε, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun τ : ℝ => Φ p (τ • s)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • X a (Φ p (τ • s)))))
    {p : N} (hp : p ∈ W) {s : 𝔼 k} (hs : s ∈ Metric.ball 0 ε)
    (v w : TangentSpace (𝓡 n) p) :
    g.inner (Φ p s) (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p v)
      (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p w) = g.inner p v w := by
  have hs' : ‖s‖ < ε := mem_ball_zero_iff.1 hs
  obtain ⟨θ, hθs, hθid, hθ0, hθ1, hθb⟩ := exists_radial_clamp hε hs'
  have hsb : ‖s‖ ≤ (ε + ‖s‖) / 2 := by linarith
  set F : N → ℝ → N := fun q τ => Φ q (θ τ • s) with hF
  have hFs : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun z : N × ℝ => F z.1 z.2)
      (W ×ˢ univ) := by
    have hin : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) ∞
        (fun z : N × ℝ => (z.1, θ z.2 • s)) :=
      contMDiff_fst.prodMk ((hθs.smul contDiff_const).contMDiff.comp contMDiff_snd)
    exact hΦs.comp hin.contMDiffOn (fun z hz => ⟨hz.1, hθb s hsb z.2⟩)
  have hFd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (F q) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((fun y => ∑ a, s a • X a y) (F q τ))) := by
    intro τ hτ q hq
    have heq : F q =ᶠ[𝓝 τ] fun τ' => Φ q (τ' • s) := by
      filter_upwards [hθid τ hτ] with τ' h
      simp only [F, h, id]
    have hpt : F q τ = Φ q (τ • s) := heq.eq_of_nhds
    rw [hpt]
    exact (hrad q hq s hs τ hτ).congr_of_eventuallyEq heq
  have hD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : TangentSpace (𝓡 n) p,
      covDerivAlong (I := 𝓡 n) g (fun τ' => F p τ')
        (fun τ' => mfderiv (𝓡 n) (𝓡 n) (fun x' => F x' τ') p u) τ = 0 := by
    intro τ hτ u
    rw [covDerivAlong_localFlow_at g (fun y => ∑ a, s a • X a y)
      (fun y => ((contMDiff_comb X hXs s) y).mdifferentiableAt (by simp)) F hW hFs
      (hFd τ hτ) hp u]
    exact leviCivita_comb_eq_zero g X hXs hLC s _ _
  set h : ℝ → ℝ := fun τ => g.inner (F p τ) (mfderiv (𝓡 n) (𝓡 n) (fun x' => F x' τ) p v)
    (mfderiv (𝓡 n) (𝓡 n) (fun x' => F x' τ) p w) with hh
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 τ := by
    intro τ hτ
    have hjAt : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun z : N × ℝ => F z.1 z.2)
        (p, τ) := hFs.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hp, mem_univ τ⟩)
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun s : ℝ => F p s) τ :=
      hjAt.comp τ (contMDiffAt_const.prodMk contMDiffAt_id)
    have hchart : DifferentiableAt ℝ
        (chartCurve (I := 𝓡 n) (F p τ) (fun s : ℝ => F p s)) τ := by
      have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) ∞
          ((extChartAt (𝓡 n) (F p τ)) ∘ (fun s : ℝ => F p s)) τ :=
        (contMDiffAt_extChartAt (I := 𝓡 n) (x := F p τ)).comp τ hγ_at
      exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by simp)
    have hmc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := 𝓡 n) g
      (fun s : ℝ => F p s) (fun s => mfderiv (𝓡 n) (𝓡 n) (fun x' => F x' s) p v)
      (fun s => mfderiv (𝓡 n) (𝓡 n) (fun x' => F x' s) p w) τ hγ_at.continuousAt hchart
      (differentiableAt_chartRepAt_localFlow F hW hFs hp τ v)
      (differentiableAt_chartRepAt_localFlow F hW hFs hp τ w)
    rw [hD τ hτ v, hD τ hτ w] at hmc
    simpa using hmc
  have hconst := constant_of_has_deriv_right_zero (f := h) (a := 0) (b := 1)
    (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hderiv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1
    ⟨zero_le_one, le_rfl⟩
  have h1 : h 1 = g.inner (Φ p s) (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p v)
      (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p w) := by
    have hF1 : (fun x' => F x' 1) = fun q => Φ q s := by
      funext q
      simp only [F, hθ1, one_smul]
    have hF1' : F p 1 = Φ p s := by simp only [F, hθ1, one_smul]
    rw [hh]
    dsimp only
    rw [hF1, hF1']
  have h0 : h 0 = g.inner p v w := by
    have hid : (fun x' => F x' 0) =ᶠ[𝓝 p] id := by
      filter_upwards [hW.mem_nhds hp] with q hq
      simp only [F, hθ0, zero_smul, id]
      exact hΦ0 q hq
    have hp0 : F p 0 = p := hid.eq_of_nhds
    rw [hh]
    dsimp only
    rw [hid.mfderiv_eq, mfderiv_id, hp0]
    rfl
  rw [← h1, hconst, h0]

omit [T2Space N] in
/-- A field with `D V = 0` on `[0, 1]` and `V(0) = 0` has `V(1) = 0` (`|V|²` is constant). -/
theorem parallel_eq_zero_of_eq_zero (g : SmoothRiemannianMetric (𝓡 n) N) {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (V : (τ : ℝ) → TangentSpace (𝓡 n) (γ τ))
    (hVd : ∀ τ, DifferentiableAt ℝ (chartRepAt (I := 𝓡 n) γ V τ) τ)
    (hDV : ∀ τ ∈ Icc (0 : ℝ) 1, covDerivAlong (I := 𝓡 n) g γ V τ = 0) (hV0 : V 0 = 0) :
    V 1 = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun τ => g.inner (γ τ) (V τ) (V τ) := ⟨_, rfl⟩
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 τ := by
    intro τ hτ
    have hchart : DifferentiableAt ℝ (chartCurve (I := 𝓡 n) (γ τ) γ) τ := by
      have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) ∞ ((extChartAt (𝓡 n) (γ τ)) ∘ γ) τ :=
        (contMDiffAt_extChartAt (I := 𝓡 n) (x := γ τ)).comp τ hγ.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by simp)
    have hmc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := 𝓡 n) g
      γ V V τ hγ.continuous.continuousAt hchart (hVd τ) (hVd τ)
    rw [hDV τ hτ] at hmc
    simp only [map_zero, zero_apply, add_zero] at hmc
    rw [hh]
    exact hmc
  have hconst := constant_of_has_deriv_right_zero (f := h) (a := 0) (b := 1)
    (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hderiv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1
    ⟨zero_le_one, le_rfl⟩
  have hh0 : h 0 = 0 := by
    rw [hh]
    change g.inner (γ 0) (V 0) (V 0) = 0
    rw [hV0, map_zero]
  by_contra hne
  have hpos := g.pos (γ 1) (V 1) hne
  have h1 : h 1 = 0 := by rw [hconst, hh0]
  rw [hh] at h1
  exact hpos.ne' h1

/-- **Jacobi equation.** If `∂_τ f(τ, u) = Σ bₐ(u) Xₐ` for `τ ∈ [0, 1]`, with `bₐ'(0) = σₐ`,
then `J(τ) = ∂ᵤ f(τ, 0)` has `D_τ J = Σ σₐ Xₐ` on `[0, 1]`. -/
theorem jacobi_covDeriv (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {f : ℝ → ℝ → N} (hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => f z.1 z.2))
    (b : Fin k → ℝ → ℝ) (σ : 𝔼 k) (hb : ∀ a, HasDerivAt (b a) (σ a) 0)
    (hfield : ∀ τ ∈ Icc (0 : ℝ) 1,
      (fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f w u) τ (1 : ℝ)) =
        fun u => ∑ a, b a u • X a (f τ u)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, covDerivAlong (I := 𝓡 n) g (fun τ' => f τ' 0)
      (fun τ' => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f τ' w) 0 (1 : ℝ)) τ =
        ∑ a, σ a • X a (f τ 0) := by
  intro τ hτ
  have hvar : IsSmoothVariation (I := 𝓡 n) f := hfs.of_le (by simp)
  have hslice : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u => f τ u) :=
    hfs.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomm := congrFun (commute_ds_dt_intrinsic_shifted (I := 𝓡 n) g f hvar 0) τ
  refine hcomm.trans ?_
  rw [hfield τ hτ]
  have hP := covDerivAlong_parallel_sum g X hXs hLC hslice b (t := 0)
    (fun a => (hb a).differentiableAt)
  refine hP.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hb a).deriv]

/-- **The Jacobi field at the endpoint.** Under `jacobi_covDeriv`'s hypotheses and
`J(0) = 0`, `J(1) = Σ σₐ Xₐ(f(1, 0))`. -/
theorem jacobi_endpoint (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {f : ℝ → ℝ → N} (hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => f z.1 z.2))
    (b : Fin k → ℝ → ℝ) (σ : 𝔼 k) (hb : ∀ a, HasDerivAt (b a) (σ a) 0)
    (hfield : ∀ τ ∈ Icc (0 : ℝ) 1,
      (fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f w u) τ (1 : ℝ)) =
        fun u => ∑ a, b a u • X a (f τ u))
    (hJ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f 0 w) 0 (1 : ℝ) = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f 1 w) 0 (1 : ℝ) = ∑ a, σ a • X a (f 1 0) := by
  have hvar : IsSmoothVariation (I := 𝓡 n) f := hfs.of_le (by simp)
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun τ => f τ 0) :=
    hfs.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨J, hJ⟩ : ∃ J : (τ : ℝ) → TangentSpace (𝓡 n) (f τ 0),
      J = fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f τ w) 0 (1 : ℝ) := ⟨_, rfl⟩
  have hDJ : ∀ τ ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := 𝓡 n) g (fun τ' => f τ' 0) J τ = ∑ a, σ a • X a (f τ 0) := by
    rw [hJ]
    exact jacobi_covDeriv g X hXs hLC hfs b σ hb hfield
  have hJdiff : ∀ τ, DifferentiableAt ℝ (chartRepAt (I := 𝓡 n) (fun τ' => f τ' 0) J τ) τ := by
    intro τ
    rw [hJ]
    exact variation_field_chartRep_differentiableAt f hvar τ
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℝ → ℝ, c = fun a τ => -τ * σ a := ⟨_, rfl⟩
  have hcd' : ∀ a τ, HasDerivAt (c a) (-σ a) τ := fun a τ => by
    rw [hc]
    simpa using ((hasDerivAt_id τ).neg.mul_const (σ a))
  have hcd : ∀ a τ, DifferentiableAt ℝ (c a) τ := fun a τ => (hcd' a τ).differentiableAt
  have hSdiff := fun τ => chartRepAt_parallel_sum_differentiableAt X hXs hcurve c (hcd · τ)
  obtain ⟨V, hV⟩ : ∃ V : (τ : ℝ) → TangentSpace (𝓡 n) (f τ 0),
      V = fun τ => J τ + ∑ a, c a τ • X a (f τ 0) := ⟨_, rfl⟩
  have hVdiff : ∀ τ, DifferentiableAt ℝ (chartRepAt (I := 𝓡 n) (fun τ' => f τ' 0) V τ) τ := by
    intro τ
    rw [hV, chartRepAt_add]
    exact (hJdiff τ).add (hSdiff τ)
  have hDV : ∀ τ ∈ Icc (0 : ℝ) 1, covDerivAlong (I := 𝓡 n) g (fun τ' => f τ' 0) V τ = 0 := by
    intro τ hτ
    rw [hV, covDerivAlong_add g _ _ _ τ (hJdiff τ) (hSdiff τ), hDJ τ hτ,
      covDerivAlong_parallel_sum g X hXs hLC hcurve c (hcd · τ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(hcd' a τ).deriv, neg_smul, add_neg_cancel]
  have hV0 : V 0 = 0 := by
    rw [hV]
    change J 0 + ∑ a, c a 0 • X a (f 0 0) = 0
    rw [hJ, hc]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => f 0 w) 0 (1 : ℝ) +
      ∑ a, (-0 * σ a) • X a (f 0 0) = 0
    rw [hJ0]
    simp only [neg_zero, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
  have hV1 := parallel_eq_zero_of_eq_zero g hcurve V hVdiff hDV hV0
  have h2 : J 1 + ∑ a, c a 1 • X a (f 1 0) = 0 := by
    rw [hV] at hV1
    exact hV1
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [hJ, hc] at h3
  refine h3.trans ?_
  simp only [neg_mul, one_mul, neg_smul, Finset.sum_neg_distrib, neg_neg]

/-- The transverse clamp: `ψ(0) = 0`, `ψ'(0) = 1`, and `‖s + ψ(u) σ‖ ≤ (ε + ‖s‖) / 2`. -/
theorem exists_transverse_clamp {ε : ℝ} {s : 𝔼 k} (hs : ‖s‖ < ε) (σ : 𝔼 k) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ HasDerivAt ψ 1 0 ∧
      ∀ u, ‖s + ψ u • σ‖ ≤ (ε + ‖s‖) / 2 := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (ε - ‖s‖) / 2 / (‖σ‖ + 1) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact div_pos (by linarith) (by positivity)
  obtain ⟨ψ, hψs, hψR, hψid⟩ := exists_smooth_clamp 0 (R / 2) R (by linarith) (by linarith)
  have hψ0' : |(0 : ℝ) - 0| < R / 2 := by simp; linarith
  refine ⟨ψ, hψs, hψid 0 hψ0',
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (clamp_eventuallyEq hψid hψ0'), ?_⟩
  intro u
  have h1 : |ψ u| < R := by simpa using hψR u
  have h2 : |ψ u| * ‖σ‖ ≤ R * (‖σ‖ + 1) := by
    nlinarith [abs_nonneg (ψ u), norm_nonneg σ]
  have h3 : R * (‖σ‖ + 1) = (ε - ‖s‖) / 2 := by
    rw [hR]; field_simp
  calc ‖s + ψ u • σ‖ ≤ ‖s‖ + |ψ u| * ‖σ‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (ε + ‖s‖) / 2 := by linarith

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The `τ`-derivative of the clamped two-parameter family. -/
theorem radial_field (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    {W : Set N} {ε : ℝ} (Φ : N → 𝔼 k → N)
    (hrad : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔼 k) ε, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun τ : ℝ => Φ p (τ • s)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • X a (Φ p (τ • s)))))
    {p : N} (hp : p ∈ W) (s σ : 𝔼 k) {θ ψ : ℝ → ℝ}
    (hθid : ∀ τ ∈ Icc (0 : ℝ) 1, θ =ᶠ[𝓝 τ] id)
    (hsuB : ∀ u, s + ψ u • σ ∈ Metric.ball (0 : 𝔼 k) ε) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ w • (s + ψ u • σ))) τ (1 : ℝ) =
      ∑ a, (s a + ψ u * σ a) • X a (Φ p (θ τ • (s + ψ u • σ))) := by
  have heq : (fun w => Φ p (θ w • (s + ψ u • σ))) =ᶠ[𝓝 τ]
      fun w => Φ p (w • (s + ψ u • σ)) := by
    filter_upwards [hθid τ hτ] with w h
    rw [h, id]
  have hpt : Φ p (θ τ • (s + ψ u • σ)) = Φ p (τ • (s + ψ u • σ)) := heq.eq_of_nhds
  rw [((hrad p hp _ (hsuB u) τ hτ).congr_of_eventuallyEq_abuse heq).mfderiv, hpt]
  change (1 : ℝ) • (∑ a, (s + ψ u • σ) a • X a (Φ p (τ • (s + ψ u • σ)))) = _
  rw [one_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The chain rule at the endpoint `τ = 1`. -/
theorem radial_chain {Φ : N → 𝔼 k → N} {p : N} {s : 𝔼 k} (σ : 𝔼 k) {θ ψ : ℝ → ℝ}
    (hΦp : MDifferentiableAt 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s) (hθ1 : θ 1 = 1) (hψ0 : ψ 0 = 0)
    (hψd : HasDerivAt ψ 1 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ 1 • (s + ψ w • σ))) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s σ := by
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 k) (fun w => s + ψ w • σ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight σ) := by
    have h3 := (hψd.smul_const σ).const_add s
    rw [one_smul] at h3
    exact hasMFDerivAt_iff_hasFDerivAt.2 h3.hasFDerivAt
  have hL0 : (fun w => s + ψ w • σ) 0 = s := by
    change s + ψ 0 • σ = s
    rw [hψ0, zero_smul, add_zero]
  have hΦp' : HasMFDerivAt 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) ((fun w => s + ψ w • σ) 0)
      (mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s) := by
    rw [hL0]
    exact hΦp.hasMFDerivAt
  have hcomp := hΦp'.comp 0 hL
  have hfun : (fun w => Φ p (θ 1 • (s + ψ w • σ))) = Φ p ∘ (fun w => s + ψ w • σ) := by
    funext w
    rw [hθ1, one_smul, Function.comp_apply]
  rw [hfun, hcomp.mfderiv]
  change mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s ((1 : ℝ) • σ) = _
  rw [one_smul]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- Smoothness of the clamped two-parameter family. -/
theorem radial_family_smooth {W : Set N} {ε : ℝ} {Φ : N → 𝔼 k → N}
    (hΦs : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) (𝓡 n) ∞
      (fun p : N × 𝔼 k => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε))
    {p : N} (hp : p ∈ W) {s : 𝔼 k} (σ : 𝔼 k) {θ ψ : ℝ → ℝ} (hθs : ContDiff ℝ ∞ θ)
    (hψs : ContDiff ℝ ∞ ψ)
    (hθb : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ (ε + ‖s‖) / 2 →
      ∀ τ, θ τ • x ∈ Metric.ball 0 ε)
    (hsu : ∀ u, ‖s + ψ u • σ‖ ≤ (ε + ‖s‖) / 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => Φ p (θ z.1 • (s + ψ z.2 • σ))) := by
  have hin : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) ∞
      (fun z : ℝ × ℝ => (p, θ z.1 • (s + ψ z.2 • σ))) :=
    contMDiff_const.prodMk ((hθs.contMDiff.comp contMDiff_fst).smul
      (contMDiff_const.add ((hψs.contMDiff.comp contMDiff_snd).smul contMDiff_const)))
  exact hΦs.comp_contMDiff hin (fun z => ⟨hp, hθb _ (hsu z.2) z.1⟩)

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- At `τ = 0` the clamped family is constant in `u`. -/
theorem radial_J0 {Φ : N → 𝔼 k → N} {p : N} (s σ : 𝔼 k) {θ ψ : ℝ → ℝ} (hθ0 : θ 0 = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ 0 • (s + ψ w • σ))) 0 (1 : ℝ) = 0 := by
  have hcst : (fun w => Φ p (θ 0 • (s + ψ w • σ))) = fun _ => Φ p 0 := by
    funext w
    rw [hθ0, zero_smul]
  rw [hcst, mfderiv_const]
  rfl

/-- `jacobi_endpoint` for the clamped radial family. -/
theorem radial_endpoint (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {Φ : N → 𝔼 k → N} {p : N} {s σ : 𝔼 k} {θ ψ : ℝ → ℝ}
    (hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => Φ p (θ z.1 • (s + ψ z.2 • σ))))
    (hb : ∀ a, HasDerivAt (fun u => s a + ψ u * σ a) (σ a) 0)
    (hfield : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ w • (s + ψ u • σ))) τ (1 : ℝ) =
        ∑ a, (s a + ψ u * σ a) • X a (Φ p (θ τ • (s + ψ u • σ))))
    (hJ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ 0 • (s + ψ w • σ))) 0 (1 : ℝ) = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun w => Φ p (θ 1 • (s + ψ w • σ))) 0 (1 : ℝ) =
      ∑ a, σ a • X a (Φ p (θ 1 • (s + ψ 0 • σ))) :=
  jacobi_endpoint g X hXs hLC (f := fun τ u => Φ p (θ τ • (s + ψ u • σ))) hfs
    (fun a u => s a + ψ u * σ a) σ hb (fun τ hτ => funext fun u => hfield τ hτ u) hJ0

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The slice `Φ(p, ·)` is differentiable on the ball. -/
theorem mdifferentiableAt_slice {W : Set N} (hW : IsOpen W) {ε : ℝ} {Φ : N → 𝔼 k → N}
    (hΦs : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) (𝓡 n) ∞
      (fun p : N × 𝔼 k => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε))
    {p : N} (hp : p ∈ W) {s : 𝔼 k} (hs : s ∈ Metric.ball 0 ε) :
    MDifferentiableAt 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s := by
  have hmem : W ×ˢ Metric.ball (0 : 𝔼 k) ε ∈ 𝓝 (p, s) :=
    (hW.prod Metric.isOpen_ball).mem_nhds (Set.mk_mem_prod hp hs)
  have h1 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) (𝓡 n) ∞
      (fun z : N × 𝔼 k => Φ z.1 z.2) (p, s) := hΦs.contMDiffAt hmem
  have h2 : ContMDiffAt 𝓘(ℝ, 𝔼 k) ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) ∞
      (fun x : 𝔼 k => (p, x)) s := contMDiffAt_const.prodMk contMDiffAt_id
  have h3 : ContMDiffAt 𝓘(ℝ, 𝔼 k) (𝓡 n) ∞ (Φ p) s := h1.comp s h2
  exact h3.mdifferentiableAt (by simp)

/-- **Differential in the parameter.** `∂ₛΦ(p, s) σ = Σ σₐ Xₐ(Φ(p, s))`. -/
theorem radial_differential (g : SmoothRiemannianMetric (𝓡 n) N)
    (X : Fin k → (y : N) → TangentSpace (𝓡 n) y)
    (hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n)) 1
      (fun y => (⟨y, X a y⟩ : TangentBundle (𝓡 n) N)))
    (hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y), (LeviCivita (I := 𝓡 n) g) (X a) y v = 0)
    {W : Set N} (hW : IsOpen W) {ε : ℝ} (hε : 0 < ε) (Φ : N → 𝔼 k → N)
    (hΦs : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, 𝔼 k)) (𝓡 n) ∞
      (fun p : N × 𝔼 k => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε))
    (hrad : ∀ p ∈ W, ∀ s ∈ Metric.ball (0 : 𝔼 k) ε, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun τ : ℝ => Φ p (τ • s)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • X a (Φ p (τ • s)))))
    {p : N} (hp : p ∈ W) {s : 𝔼 k} (hs : s ∈ Metric.ball 0 ε) (σ : 𝔼 k) :
    mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 n) (Φ p) s σ = ∑ a, σ a • X a (Φ p s) := by
  have hs' : ‖s‖ < ε := mem_ball_zero_iff.1 hs
  obtain ⟨θ, hθs, hθid, hθ0, hθ1, hθb⟩ := exists_radial_clamp hε hs'
  obtain ⟨ψ, hψs, hψ0, hψd, hsu⟩ := exists_transverse_clamp hs' σ
  have hsuB : ∀ u, s + ψ u • σ ∈ Metric.ball (0 : 𝔼 k) ε := fun u =>
    mem_ball_zero_iff.2 (by linarith [hsu u])
  have hfs := radial_family_smooth (n := n) hΦs hp σ hθs hψs hθb hsu
  have hb : ∀ a, HasDerivAt (fun u => s a + ψ u * σ a) (σ a) 0 := fun a => by
    simpa using (hψd.mul_const (σ a)).const_add (s a)
  have hJ0 := radial_J0 (n := n) (Φ := Φ) (p := p) s σ (ψ := ψ) hθ0
  have hend := radial_endpoint g X hXs hLC hfs hb
    (fun τ hτ u => radial_field X Φ hrad hp s σ hθid hsuB τ hτ u) hJ0
  have hΦp := mdifferentiableAt_slice (n := n) hW hΦs hp hs
  have hf10 : Φ p (θ 1 • (s + ψ 0 • σ)) = Φ p s := by
    rw [hθ1, hψ0, one_smul, zero_smul, add_zero]
  rw [← radial_chain σ hΦp hθ1 hψ0 hψd]
  rw [hend, hf10]

end Four

/-- **`ParallelRadialFlowTranslationStatementGen'`**, proved. -/
theorem parallelRadialFlowTranslation (n k : ℕ) :
    ParallelRadialFlowTranslationStatementGen'.{u} n k := by
  intro N _ _ _ _ _ g coordinate hy hpar W hW ε hε Φ hΦs hΦ0 hrad
  have hXs : ∀ a, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 1
      (fun y => (⟨y, gradientFun g (coordinate a) y⟩ : TangentBundle (𝓡 n) N)) :=
    fun a y => (gradientFun_contMDiffAt g ((hy a).contMDiffAt)).of_le (by simp)
  have hLC : ∀ a (y : N) (v : TangentSpace (𝓡 n) y),
      (LeviCivita (I := 𝓡 n) g) (fun y => gradientFun g (coordinate a) y) y v = 0 :=
    fun a y v => leviCivita_gradient_eq_zero g (hy a) (hpar y a a).1 v
  exact ⟨fun p hp s hs σ => radial_differential g _ hXs hLC hW hε Φ hΦs hrad hp hs σ,
    fun p hp s hs v w => radial_isometry g _ hXs hLC hW hε Φ hΦs hΦ0 hrad hp hs v w⟩

end RicciFlow.Bamler.Structure.ParallelRadialGen
