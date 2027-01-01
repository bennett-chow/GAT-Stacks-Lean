/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelSplit
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmooth

/-! # The local translation action of parallel coordinates

Dimension-`n` port (Lane C) of `ConeLimitParallelTranslation`: `𝓡 4`, `Fin 4`, `4 - k` become
`𝓡 n`, `Fin n`, `n - k`; declarations carry the suffix `Gen` (namespace `ParallelRadialGen`).

`ParallelCoordinatesTranslationStatementGen' k` (`ConeLimitParallelSplit.lean`) is closed here over
two named children:

1. `FlowSmoothDependenceStatement` (`TimeDependentFlowSmooth.lean`): smooth dependence of ODE
   flows on initial data, in normed spaces;
2. `ParallelRadialFlowTranslationStatementGen'` (the Riemannian part): a jointly smooth family
   `Φ(p, s)` with `Φ(p, 0) = p` whose radial curves `τ ↦ Φ(p, τ s)` are integral curves of
   `Σ sₐ ∇yₐ` has `∂ₛΦ · σ = Σ σₐ ∇yₐ` and isometric `Φ(·, s)` (Jacobi-field argument using
   `∇∇yₐ = 0`).

The construction is proved here. On `N × ℝᵏ` the field `Y(q, u) = (Σ uₐ ∇yₐ(q), 0)` is smooth;
its local flow `Ψ` (`exists_smooth_localFlow`) keeps `u` fixed, and its first component
`c q u t` is the integral curve of `Z_u = Σ uₐ ∇yₐ` from `q`. Put `δ = ε'/2` and
`Φ(q, s) = c q (s/δ) δ`. Uniqueness of integral curves gives the rescaling identity
`c q (τ u) δ = c q u (τ δ)`, hence `Φ(q, 0) = q` and the radial equation; along `c q u`,
`d/dt yₐ = ⟨∇yₐ, Z_u⟩ = uₐ`, hence `yₐ(Φ(q, s)) = yₐ(q) + sₐ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (radial flows of parallel coordinates are translations).** Smooth functions `yₐ`
(`a < k`) with vanishing Hessian and orthonormal gradients on a Riemannian four-manifold. Let
`Φ : N → ℝᵏ → N` be jointly smooth on `W × B(0, ε)` (`W` open) with `Φ(p, 0) = p` and with
radial curves `τ ↦ Φ(p, τ s)` (`τ ∈ [0, 1]`) integral curves of `Z_s = Σ sₐ ∇yₐ`. Then
`∂ₛΦ(p, s) · σ = Σ σₐ ∇yₐ(Φ(p, s))` and `Φ(·, s)` is isometric on tangent vectors.

*Why true.* Each `∇yₐ` is parallel (`∇² yₐ = 0`), so `Z_σ` is parallel for every `σ`. For
`J(τ) = ∂ᵤ Φ(p, τ(s + uσ))|_{u=0}` the symmetry `D_τ ∂ᵤ = D_u ∂_τ` of the smooth two-parameter
variation gives `D_τ J = Z_σ + ∇_J Z_s = Z_σ` and `J(0) = 0`; so `J − τ Z_σ` is parallel and
vanishes at `0`, and `τ dΦ_{τ s} σ = J(τ) = τ Z_σ`, which at `τ = 1` is the formula. For
`K(τ) = d_p Φ(·, τ s) v` the same symmetry gives `D_τ K = ∇_K Z_s = 0`, so `K` is parallel and
`g(K_v, K_w)` is constant, equal to `g(v, w)` at `τ = 0`. The radial curves stay in
`W × B(0, ε)` by convexity of the ball. -/
def ParallelRadialFlowTranslationStatementGen' (n k : ℕ) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N) (coordinate : Fin k → N → ℝ),
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) →
    (∀ x : N, ∀ a b : Fin k, hessTensorAt g (coordinate a) x = 0 ∧
      g.inner x (gradientFun g (coordinate a) x) (gradientFun g (coordinate b) x) =
        if a = b then 1 else 0) →
  ∀ (W : Set N), IsOpen W → ∀ ε : ℝ, 0 < ε → ∀ Φ : N → EuclideanSpace ℝ (Fin k) → N,
    ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 n) ∞
      (fun p : N × EuclideanSpace ℝ (Fin k) => Φ p.1 p.2) (W ×ˢ Metric.ball 0 ε) →
    (∀ p ∈ W, Φ p 0 = p) →
    (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun τ : ℝ => Φ p (τ • s)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • gradientFun g (coordinate a) (Φ p (τ • s))))) →
    (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ σ : EuclideanSpace ℝ (Fin k),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 n) (Φ p) s σ =
          ∑ a, σ a • gradientFun g (coordinate a) (Φ p s)) ∧
      (∀ p ∈ W, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) ε,
        ∀ v w : TangentSpace (𝓡 n) p,
        g.inner (Φ p s) (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p v)
          (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ q s) p w) = g.inner p v w)

/-- **Core of `parallelCoordinatesTranslation_of_radialGen`.** The same construction, assuming
smooth dependence on initial data only in finite-dimensional spaces (`hflowFD`, which is
`FlowSmoothDependenceStatement.{0}` with `[FiniteDimensional ℝ F]` added); it is used only in
`ℝ⁴ × ℝᵏ`, the model space of `N × ℝᵏ`. -/
theorem parallelCoordinatesTranslation_of_radial_of_flowAtGen {n k : ℕ}
    (hflowFD : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [FiniteDimensional ℝ F]
      (f : F → F) (U : Set F), IsOpen U → ContDiffOn ℝ ∞ f U → ∀ x₀ ∈ U,
      ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : F → ℝ → F,
        (∀ x ∈ Metric.ball x₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
          α x t ∈ U ∧ HasDerivAt (α x) (f (α x t)) t) ∧
        ContDiffOn ℝ ∞ (fun z : F × ℝ => α z.1 z.2) (Metric.ball x₀ r ×ˢ Ioo (-ε) ε))
    (hrad : ParallelRadialFlowTranslationStatementGen'.{u} n k) :
    ParallelCoordinatesTranslationStatementGen'.{u} n k := by
  intro N _ _ _ _ _ g coordinate hy hpar x
  -- the parameter fields `Z u = Σ uₐ ∇yₐ` on `N`
  let Z : EuclideanSpace ℝ (Fin k) → (q : N) → TangentSpace (𝓡 n) q :=
    fun u q => ∑ a, u a • gradientFun g (coordinate a) q
  have hgrad : ∀ a, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun q => (⟨q, gradientFun g (coordinate a) q⟩ : TangentBundle (𝓡 n) N)) :=
    fun a q => gradientFun_contMDiffAt g ((hy a).contMDiffAt)
  have hZ : ∀ u, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun q => (⟨q, Z u q⟩ : TangentBundle (𝓡 n) N)) := fun u =>
    ContMDiff.sum_section (t := fun a q => u a • gradientFun g (coordinate a) q)
      (fun a _ => (hgrad a).const_smul_section (a := u a))
  have hZsmul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin k)) (q : N), Z (r • u) q = r • Z u q := by
    intro r u q
    simp only [Z, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  -- the field `Y(q, u) = (Z u q, 0)` on `N × ℝᵏ`
  let L : Fin k → (z : N × EuclideanSpace ℝ (Fin k)) →
      TangentSpace ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) z :=
    fun a z => (gradientFun g (coordinate a) z.1, (0 : EuclideanSpace ℝ (Fin k)))
  have hL : ∀ a, ContMDiff ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).tangent ∞
      (fun z => (⟨z, L a z⟩ : TangentBundle ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (N × EuclideanSpace ℝ (Fin k)))) := fun a =>
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 n) (M := N)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (M' := EuclideanSpace ℝ (Fin k)) (n := ∞)).comp
      (((hgrad a).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) :
          EuclideanSpace ℝ (Fin k) → Type _)).comp
          contMDiff_snd))
  let Y : (z : N × EuclideanSpace ℝ (Fin k)) →
      TangentSpace ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) z :=
    fun z => ∑ a, z.2 a • L a z
  have hY : ContMDiff ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (N × EuclideanSpace ℝ (Fin k)))) :=
    ContMDiff.sum_section (t := fun a z => z.2 a • L a z) (fun a _ =>
      ContMDiff.smul_section (f := fun z : N × EuclideanSpace ℝ (Fin k) => z.2 a)
        (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff).comp
          contMDiff_snd) (hL a))
  have hY1 : ∀ w : N × EuclideanSpace ℝ (Fin k),
      (Y w).1 = Z w.2 w.1 := by
    intro w
    change (∑ a, w.2 a • ((gradientFun g (coordinate a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))).1 = _
    rw [Prod.fst_sum]
    rfl
  have hY2 : ∀ w : N × EuclideanSpace ℝ (Fin k),
      (Y w).2 = 0 := by
    intro w
    change (∑ a, w.2 a • ((gradientFun g (coordinate a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))).2 = _
    rw [Prod.snd_sum]
    simp
  -- its jointly smooth local flow
  obtain ⟨W', hW'o, hxW', ε', hε', Ψ, hΨ0, hΨc, hΨs⟩ :=
    exists_smooth_localFlow_of_flowAt (I := (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (hflowFD _) isOpen_univ
      hY.contMDiffOn (mem_univ (x, (0 : EuclideanSpace ℝ (Fin k))))
  have hsnd : ∀ z ∈ W', ∀ t ∈ Ioo (-ε') ε', (Ψ z t).2 = z.2 := by
    intro z hz
    have hd : ∀ t ∈ Ioo (-ε') ε', HasDerivAt (fun t => (Ψ z t).2) 0 t := by
      intro t ht
      have h := ((hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (Ψ z t)).comp t (hΨc z hz t ht).2).hasFDerivAt
      refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change (1 : ℝ) • (Y (Ψ z t)).2 = (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin k))
      rw [hY2]
    have hmem : (0 : ℝ) ∈ Ioo (-ε') ε' := ⟨by linarith, hε'⟩
    have heq : EqOn (fun t => (Ψ z t).2) (fun _ => z.2) (Ioo (-ε') ε') :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t _ => differentiableWithinAt_const _)
        (fun t ht => by simp [(hd t ht).deriv]) hmem (by simp [hΨ0 z hz])
    exact fun t ht => heq ht
  have hfst : ∀ z ∈ W', ∀ t ∈ Ioo (-ε') ε', HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n)
      (fun t => (Ψ z t).1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Z z.2 (Ψ z t).1)) := by
    intro z hz t ht
    have h := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (Ψ z t)).comp t (hΨc z hz t ht).2
    refine h.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    rw [← hsnd z hz t ht, ← hY1]
    rfl
  -- rescaling
  have hZ1 : ∀ u, ContMDiff (𝓡 n) (𝓡 n).tangent 1
      (fun q => (⟨q, Z u q⟩ : TangentBundle (𝓡 n) N)) := fun u => (hZ u).of_le (by simp)
  set δ : ℝ := ε' / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε'
  have hscale : ∀ (q : N) (u : EuclideanSpace ℝ (Fin k)) (τ : ℝ), (q, u) ∈ W' →
      (q, τ • u) ∈ W' → |τ| < 3 / 2 → (Ψ (q, τ • u) δ).1 = (Ψ (q, u) (δ * τ)).1 := by
    intro q u τ hu hτu hτ
    set δ' : ℝ := 2 * ε' / 3 with hδ'
    have hsub : Ioo (-δ') δ' ⊆ Ioo (-ε') ε' := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₁ : IsMIntegralCurveOn (fun t => (Ψ (q, τ • u) t).1) (Z (τ • u)) (Ioo (-δ') δ') :=
      fun t ht => (hfst _ hτu t (hsub ht)).hasMFDerivWithinAt
    have h₂0 : IsMIntegralCurveOn (fun t => (Ψ (q, u) t).1) (Z u) (Ioo (-ε') ε') :=
      fun t ht => (hfst _ hu t ht).hasMFDerivWithinAt
    have h₂ := (h₂0.comp_mul τ).mono (s' := Ioo (-δ') δ') (by
      intro t ht
      have ht' : |t| < δ' := abs_lt.2 ⟨ht.1, ht.2⟩
      have h1 : |t * τ| < ε' := by
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left hτ.le (abs_nonneg t), abs_nonneg τ]
      exact abs_lt.1 h1)
    have hfield : (τ • Z u) = Z (τ • u) := funext fun q => (hZsmul τ u q).symm
    rw [hfield] at h₂
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, by linarith⟩ (hZ1 (τ • u)) h₁ h₂ (by simp [hΨ0 _ hτu, hΨ0 _ hu])
    have hδmem : δ ∈ Ioo (-δ') δ' := ⟨by linarith, by linarith⟩
    simpa [mul_comm] using heq hδmem
  -- a product box inside `W'`
  obtain ⟨U0, V0, hU0, hV0, hxU0, h0V0, hUV⟩ := isOpen_prod_iff.1 hW'o x 0 hxW'
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV0 0 h0V0
  have hbox : ∀ q ∈ U0, ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ < ρ → (q, u) ∈ W' :=
    fun q hq u hu => hUV ⟨hq, hρV (by simpa using hu)⟩
  have hnorm : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ * δ), ‖δ⁻¹ • s‖ < ρ := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0), inv_mul_lt_iff₀ hδ0]
    linarith
  have hδmem' : δ ∈ Ioo (-ε') ε' := ⟨by linarith, by linarith⟩
  set Φ : N → EuclideanSpace ℝ (Fin k) → N := fun q s => (Ψ (q, δ⁻¹ • s) δ).1 with hΦ
  have hsmooth : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 n) ∞
      (fun p : N × EuclideanSpace ℝ (Fin k) => Φ p.1 p.2) (U0 ×ˢ Metric.ball 0 (ρ * δ)) := by
    have hF : ContMDiff ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : N × EuclideanSpace ℝ (Fin k) => ((p.1, δ⁻¹ • p.2), δ)) :=
      (contMDiff_fst.prodMk ((contDiff_id.const_smul δ⁻¹).contMDiff.comp contMDiff_snd)).prodMk
        contMDiff_const
    exact contMDiff_fst.comp_contMDiffOn (hΨs.comp hF.contMDiffOn
      (fun p hp => ⟨hbox p.1 hp.1 _ (hnorm p.2 hp.2), hδmem'⟩))
  have hzero : ∀ q ∈ U0, Φ q 0 = q := by
    intro q hq
    have h00 : (q, (0 : EuclideanSpace ℝ (Fin k))) ∈ W' := hbox q hq 0 (by simpa using hρ)
    have h := hscale q 0 0 h00 (by simpa using h00) (by norm_num)
    simp only [smul_zero, mul_zero] at h
    simp only [Φ, smul_zero]
    rw [h, hΨ0 _ h00]
  -- the coordinates along the flow
  have hdy : ∀ a (p : N) (w : TangentSpace (𝓡 n) p),
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (coordinate a) p w =
        g.inner p (gradientFun g (coordinate a) p) w := by
    intro a p w
    rw [inner_gradientFun]
    simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    simp only [NormedSpace.fromTangentSpace]
    rfl
  have hdZ : ∀ a (p : N) u, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (coordinate a) p (Z u p) = u a := by
    intro a p u
    have hinner := fun b => (hpar p a b).2
    rw [hdy]
    simp only [Z, map_sum, map_smul, smul_eq_mul, hinner, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hytrans : ∀ (q : N) (u : EuclideanSpace ℝ (Fin k)), (q, u) ∈ W' → ∀ a,
      ∀ t ∈ Ioo (-ε') ε', coordinate a (Ψ (q, u) t).1 = coordinate a q + t * u a := by
    intro q u hu a
    have hd : ∀ t ∈ Ioo (-ε') ε',
        HasDerivAt (fun t => coordinate a (Ψ (q, u) t).1) (u a) t := by
      intro t ht
      have hc := hfst _ hu t ht
      have hya := ((hy a).mdifferentiableAt (x := (Ψ (q, u) t).1) (by simp)).hasMFDerivAt
      have h := hya.comp t hc
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (coordinate a) (Ψ (q, u) t).1
        ((1 : ℝ) • Z u (Ψ (q, u) t).1) = (1 : ℝ) • u a
      rw [one_smul, one_smul, hdZ]
    have hlin : ∀ t, HasDerivAt (fun t => coordinate a q + t * u a) (u a) t := fun t => by
      simpa using ((hasDerivAt_id' t).mul_const (u a)).const_add (coordinate a q)
    have hmem : (0 : ℝ) ∈ Ioo (-ε') ε' := ⟨by linarith, hε'⟩
    have heq : EqOn (fun t => coordinate a (Ψ (q, u) t).1) (fun t => coordinate a q + t * u a)
        (Ioo (-ε') ε') :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t _ => (hlin t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t ht).deriv, (hlin t).deriv]) hmem
        (by simp [hΨ0 _ hu])
    exact fun t ht => heq ht
  -- the radial curves
  have hradial : ∀ p ∈ U0, ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ * δ),
      ∀ τ ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun τ : ℝ => Φ p (τ • s)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (∑ a, s a • gradientFun g (coordinate a) (Φ p (τ • s)))) := by
    intro p hp s hs τ hτ
    set u₀ := δ⁻¹ • s with hu₀
    have hu₀n : ‖u₀‖ < ρ := hnorm s hs
    have hu₀W : (p, u₀) ∈ W' := hbox p hp u₀ hu₀n
    set O : Set ℝ := {τ' | |τ'| < 3 / 2 ∧ ‖τ' • u₀‖ < ρ} with hO
    have hOo : IsOpen O := (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt (continuous_id.smul continuous_const).norm continuous_const)
    have hτO : τ ∈ O := by
      refine ⟨by rw [abs_of_nonneg hτ.1]; linarith [hτ.2], ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      nlinarith [norm_nonneg u₀, hτ.2]
    have heq : (fun τ' : ℝ => Φ p (τ' • s)) =ᶠ[𝓝 τ] fun τ' => (Ψ (p, u₀) (δ * τ')).1 := by
      filter_upwards [hOo.mem_nhds hτO] with τ' hτ'
      have hsm : δ⁻¹ • (τ' • s) = τ' • u₀ := by rw [hu₀, smul_comm]
      simp only [Φ, hsm]
      exact hscale p u₀ τ' hu₀W (hbox p hp _ hτ'.2) hτ'.1
    have hδτ : δ * τ ∈ Ioo (-ε') ε' := ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    have hc := hfst _ hu₀W (δ * τ) hδτ
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ' : ℝ => δ * τ') τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight δ) := by
      exact hasMFDerivAt_iff_hasFDerivAt.2
        (((hasDerivAt_id' τ).const_mul δ).congr_deriv (mul_one δ)).hasFDerivAt
    have hcomp := hc.comp τ hlin
    have hpt : Φ p (τ • s) = (Ψ (p, u₀) (δ * τ)).1 := heq.eq_of_nhds
    rw [hpt]
    refine (hcomp.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).congr_of_eventuallyEq_abuse
      heq
    change ((1 : ℝ) • δ) • Z u₀ (Ψ (p, u₀) (δ * τ)).1 = (1 : ℝ) • Z s (Ψ (p, u₀) (δ * τ)).1
    rw [one_smul, one_smul, ← hZsmul, hu₀, smul_inv_smul₀ hδ0.ne']
  -- the Riemannian child, and assembly
  obtain ⟨hiii, hiv⟩ := hrad N g coordinate hy hpar U0 hU0 (ρ * δ) (mul_pos hρ hδ0) Φ hsmooth
    hzero hradial
  refine ⟨U0, hU0, hxU0, ρ * δ, mul_pos hρ hδ0, Φ, hsmooth, hzero, ?_, hiii, hiv⟩
  intro p hp s hs a
  have h := hytrans p (δ⁻¹ • s) (hbox p hp _ (hnorm s hs)) a δ hδmem'
  simp only [Φ, h, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- **`ParallelCoordinatesTranslationStatementGen'`, over smooth dependence on initial data and the
radial child.** -/
theorem parallelCoordinatesTranslation_of_radialGen {n k : ℕ}
    (hflow : FlowSmoothDependenceStatement.{0})
    (hrad : ParallelRadialFlowTranslationStatementGen'.{u} n k) :
    ParallelCoordinatesTranslationStatementGen'.{u} n k := by
  exact parallelCoordinatesTranslation_of_radial_of_flowAtGen
    (fun F _ _ _ _ f U hU hf x₀ hx₀ => hflow F f U hU hf x₀ hx₀) hrad

end RicciFlow.Bamler.Structure
