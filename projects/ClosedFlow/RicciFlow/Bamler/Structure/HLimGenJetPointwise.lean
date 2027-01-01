/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartJetComparisonProof

/-! # hLim general-`n` port, row 10: the pointwise chart jet comparison in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7135). Plan `the project notes`, §2 row 10.

Add-only general-`n` sibling of `chartJetComparison_pointwise`
(`CentredChartJetComparisonProof.lean`).

*The constants.* The n=4 constants `8192` and `36864` do hide the dimension. With
`e ≤ 1/4` every chart Hessian entry is at most `4 √N + (3n/2) e |α|` (the Christoffel sum has
`n` terms), the operator norm of `D²(v ∘ Ψ)` is at most the sum over the `n²` index pairs,
and `(a + b)² ≤ 2a² + 2b²`, `e² ≤ e`, `|α|² ≤ 2 |∇v|²` give

`‖D²(v ∘ Ψ)‖² ≤ 32 n⁴ |∇²v|² + 9 n⁶ e |∇v|²`.

At `n = 4`: `32 · 4⁴ = 8192` and `9 · 4⁶ = 36864`. The Gram comparison is dimension-free,
`|⟪∇(v ∘ Ψ), ∇(w ∘ Ψ)⟫ - h(∇v, ∇w)| ≤ 2 e (|∇v|² + |∇w|²)`; the n=4 lemma stated it with the
larger constant `36864` so that one tolerance served both bounds.

* `sum_vecMul_mulVec_invGen`, `chartJetComparisonGen_pointwise`: the general-`n` lemma;
* `chartJetComparison_pointwise_of_gen_four`: the n=4 lemma, with its constants `8192`,
  `36864`, recovered from the general one.

The n=4 file is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

universe u uE
namespace RicciFlow.Bamler.Structure

open ChartFormula

open Matrix in
/-- The finite-sum identity `Σ_k (Σ_m a_m G_mk) (Σ_l G⁻¹_kl s_l) = Σ_l a_l s_l`, in dimension
`n` (sibling of `sum_vecMul_mulVec_inv`). -/
theorem sum_vecMul_mulVec_invGen {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.det ≠ 0)
    (a s : Fin n → ℝ) :
    ∑ k, (∑ m, a m * G m k) * (∑ l, G⁻¹ k l * s l) = ∑ l, a l * s l := by
  have h1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)
  have h2 : a ᵥ* G ⬝ᵥ (G⁻¹ *ᵥ s) = a ⬝ᵥ s := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact h2

/-- **Pointwise chart jet comparison in dimension `n`.** If `Q = Ψ^* h` at `x` satisfies
`|Q(u, w) - ⟪u, w⟫| ≤ e |u| |w|` and `|∂_l Q_ab| ≤ e`, `0 ≤ e ≤ 1/4`, then
`‖D²(v ∘ Ψ)(x)‖² ≤ 32 n⁴ |∇²v|² + 9 n⁶ e |∇v|²` and the chart Gram entry differs from the
Riemannian one by at most `2 e (|∇v|² + |∇w|²)`. See the module docstring. -/
theorem chartJetComparisonGen_pointwise {n : ℕ} {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (hE : Module.finrank ℝ E = n)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Ψ : EuclideanSpace ℝ (Fin n) → M}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΨ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ Ψ x) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 4)
    (h0 : ∀ u w : EuclideanSpace ℝ (Fin n),
      |pullbackMetricCoefficients h Ψ x u w - inner ℝ u w| ≤ e * (‖u‖ * ‖w‖))
    (h1 : ∀ l a b : Fin n, |fderiv ℝ (pullbackMetricCoefficients h Ψ) x (basisVec l)
      (basisVec a) (basisVec b)| ≤ e)
    {v w : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) :
    ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ^ 2 ≤
        32 * (n : ℝ) ^ 4 * normSq0S h (Ψ x) 2 (hessTensorAt h v (Ψ x)) +
          9 * (n : ℝ) ^ 6 * e * h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) ∧
      |inner ℝ (gradient (fun x => v (Ψ x)) x) (gradient (fun x => w (Ψ x)) x) -
          h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h w (Ψ x))| ≤
        2 * e * (h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) +
          h.inner (Ψ x) (gradientFun h w (Ψ x)) (gradientFun h w (Ψ x))) := by
  classical
  have hn1 : ∀ a : Fin n, ‖(basisVec a : EuclideanSpace ℝ (Fin n))‖ = 1 := fun a => by simp
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ x),
      L = mfderiv (𝓡 n) 𝓘(ℝ, E) Ψ x := ⟨_, rfl⟩
  set Q := pullbackMetricCoefficients h Ψ x with hQdef
  have hQ : ∀ u u' : EuclideanSpace ℝ (Fin n), Q u u' = h.inner (Ψ x) (L u) (L u') := by
    subst hL
    intro u u'
    rfl
  have hQs : ∀ u u' : EuclideanSpace ℝ (Fin n), Q u u' = Q u' u := fun u u' => by
    rw [hQ, hQ]
    exact h.symm _ _ _
  -- ellipticity
  have hell : ∀ u : EuclideanSpace ℝ (Fin n), (1 - e) * ‖u‖ ^ 2 ≤ Q u u := fun u => by
    have h2 := (abs_le.mp (h0 u u)).1
    rw [real_inner_self_eq_norm_sq] at h2
    linarith
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun u hu => ?_
    have h2 := hell u
    rw [hQ, hu] at h2
    simp only [map_zero] at h2
    have h3 : ‖u‖ ^ 2 = 0 := le_antisymm
      (by linarith [mul_le_mul_of_nonneg_right he1 (sq_nonneg ‖u‖)]) (sq_nonneg _)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
  have hTfin : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (Ψ x)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Ψ x)) := by
    rw [finrank_euclideanSpace_fin]
    exact hE.symm
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ x))) hrank).mp hLinj
  obtain ⟨α, hα⟩ := hLsurj (gradientFun h v (Ψ x))
  obtain ⟨β, hβ⟩ := hLsurj (gradientFun h w (Ψ x))
  have hNv : h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) = Q α α := by
    rw [hQ, hα]
  have hNw : h.inner (Ψ x) (gradientFun h w (Ψ x)) (gradientFun h w (Ψ x)) = Q β β := by
    rw [hQ, hβ]
  have hα2 : ‖α‖ ^ 2 ≤ 2 * Q α α := by
    linarith [hell α, mul_le_mul_of_nonneg_right he1 (sq_nonneg ‖α‖), sq_nonneg ‖α‖]
  have hβ2 : ‖β‖ ^ 2 ≤ 2 * Q β β := by
    linarith [hell β, mul_le_mul_of_nonneg_right he1 (sq_nonneg ‖β‖), sq_nonneg ‖β‖]
  -- chart derivatives
  have hY : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ u : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun x => f (Ψ x)) x u = h.inner (Ψ x) (gradientFun h f (Ψ x)) (L u) := by
    intro f hf u
    subst hL
    refine Eq.trans ?_ ((mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
      (hΨ.mdifferentiableAt (by simp)) u).trans (inner_gradientFun h f (Ψ x) _).symm)
    rw [mvfderiv_eq_fderiv]
    rfl
  have hYv : ∀ u : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun x => v (Ψ x)) x u = Q α u :=
    fun u => by rw [hY v hv u, ← hα, hQ]
  have hYw : ∀ u : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun x => w (Ψ x)) x u = Q β u :=
    fun u => by rw [hY w hw u, ← hβ, hQ]
  have hQd : ∀ u u' : EuclideanSpace ℝ (Fin n), |Q u u' - inner ℝ u u'| ≤ e * (‖u‖ * ‖u'‖) :=
    h0
  refine ⟨?_, ?_⟩
  · -- the Hessian
    have hpos : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
        0 < pullbackMetricCoefficients h Ψ x u u := fun u hu => by
      have := hell u
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      change 0 < Q u u
      linarith [mul_le_mul_of_nonneg_right he1 (sq_nonneg ‖u‖), pow_pos hn 2]
    have hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun x => v (Ψ x)) x).1.det ≠ 0 :=
      coordJet_det_ne_zero hpos
    obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) Ψ x : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
      (h.inner (Ψ x) : E →L[ℝ] E →L[ℝ] ℝ) hE.symm hdet
    have hH := hessFun_basis_eq_jetHess h hΨ hv hdet b hb
    set D := coordJet (pullbackMetricCoefficients h Ψ) (fun x => v (Ψ x)) x with hD
    set N := normSq0S h (Ψ x) 2 (hessTensorAt h v (Ψ x)) with hN
    have hN0 : 0 ≤ N := normSq0S_nonneg h (Ψ x) 2 _
    -- the diagonal metric entries
    have hdiag : ∀ a : Fin n, h.inner (Ψ x) (b a) (b a) ≤ 2 := fun a => by
      have h2 := (abs_le.mp (hQd (basisVec a) (basisVec a))).2
      have h3 : h.inner (Ψ x) (b a) (b a) = Q (basisVec a) (basisVec a) :=
        (congrArg (fun z => h.inner (Ψ x) z z) (hb a)).trans rfl
      rw [real_inner_self_eq_norm_sq, hn1] at h2
      rw [h3]
      linarith
    have hHb : ∀ a c : Fin n, |jetHess D a c| ≤ 4 * Real.sqrt N := fun a c => by
      have k := abs_apply_le_norm0S h (Ψ x) 2 (hessTensorAt h v (Ψ x))
        (vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c))
      have e1 : hessTensorAt h v (Ψ x) (vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c)) =
          jetHess D a c :=
        (hessTensorAt_apply h v (Ψ x) (b a) (b c)).trans (hH a c)
      rw [e1] at k
      refine k.trans ?_
      rw [Fin.prod_univ_two]
      have hs : ∀ a : Fin n, Real.sqrt (h.inner (Ψ x) (b a) (b a)) ≤ 2 := fun a =>
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hdiag a]⟩
      have hs0 := hs a
      have hs1 := hs c
      have hv0 : vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c) 0 = b a := rfl
      have hv1 : vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c) 1 = b c := rfl
      rw [hv0, hv1]
      have hsN := Real.sqrt_nonneg N
      have h0a := Real.sqrt_nonneg (h.inner (Ψ x) (b a) (b a))
      have h0c := Real.sqrt_nonneg (h.inner (Ψ x) (b c) (b c))
      calc Real.sqrt N * (Real.sqrt (h.inner (Ψ x) (b a) (b a)) *
            Real.sqrt (h.inner (Ψ x) (b c) (b c)))
          ≤ Real.sqrt N * (2 * 2) := by gcongr
        _ = 4 * Real.sqrt N := by ring
    -- the Christoffel term
    have hgrad : ∀ k : Fin n, D.2.2.1 k = ∑ m, α m * D.1 m k := fun k => by
      change fderiv ℝ (fun x => v (Ψ x)) x (basisVec k) = _
      rw [hYv]
      conv_lhs => rw [RicciFlow.Analysis.Calculus.euclideanSpace_eq_sum_single α]
      simp [map_sum, D, coordJet, Q]
    have hsplit : ∀ a c : Fin n, D.2.2.2 a c = jetHess D a c +
        ∑ l, α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2) := fun a c => by
      have h2 := sum_vecMul_mulVec_invGen hdet (fun m => α m)
        (fun l => (D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)
      beta_reduce at h2
      simp only [jetHess, jetChristoffel, hgrad]
      linear_combination h2
    have hSb : ∀ a c l : Fin n, |(D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2| ≤ 3 / 2 * e :=
      fun a c l => by
        have k1 := abs_le.mp (h1 a c l)
        have k2 := abs_le.mp (h1 c a l)
        have k3 := abs_le.mp (h1 l a c)
        change |(fderiv ℝ (pullbackMetricCoefficients h Ψ) x (basisVec a) (basisVec c)
          (basisVec l) + fderiv ℝ (pullbackMetricCoefficients h Ψ) x (basisVec c) (basisVec a)
          (basisVec l) - fderiv ℝ (pullbackMetricCoefficients h Ψ) x (basisVec l) (basisVec a)
          (basisVec c)) / 2| ≤ 3 / 2 * e
        rw [abs_le]
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
    have hαc : ∀ l : Fin n, |α l| ≤ ‖α‖ := fun l => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α l
    have hentry : ∀ a c : Fin n,
        |D.2.2.2 a c| ≤ 4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖ := fun a c => by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have hsum : |∑ l, α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)| ≤
          3 / 2 * (n : ℝ) * e * ‖α‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l, |α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)|
            ≤ ∑ _l : Fin n, ‖α‖ * (3 / 2 * e) := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hαc l) (hSb a c l) (abs_nonneg _) (norm_nonneg _)
          _ = 3 / 2 * (n : ℝ) * e * ‖α‖ := by simp; ring
      linarith [hHb a c]
    -- the operator norm
    have hnorm := RicciFlow.Analysis.Calculus.norm_multilinear_le_sum_abs_single
      (iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x)
    have hterm : ∀ r : Fin 2 → Fin n,
        |iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x fun i => EuclideanSpace.single (r i) (1 : ℝ)|
          ≤ 4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖ := fun r => by
      have hr : (fun i => EuclideanSpace.single (r i) (1 : ℝ)) =
          ![basisVec (r 0), basisVec (r 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [hr]
      exact hentry (r 0) (r 1)
    have hsum : ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ≤
        (n : ℝ) ^ 2 * (4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖) := by
      have hcard : ((Fintype.card (Fin 2 → Fin n) : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp
      refine hnorm.trans ((Finset.sum_le_sum fun r _ => hterm r).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hK0 : 0 ≤ (n : ℝ) ^ 2 * (4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖) := by
      positivity
    have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0
    have hQα : 0 ≤ Q α α :=
      le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hell α)
    have hee : e * e ≤ e := mul_le_of_le_one_left he0 (by linarith)
    have hn6 : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    rw [hNv]
    calc ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ^ 2
        ≤ ((n : ℝ) ^ 2 * (4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ 32 * (n : ℝ) ^ 4 * (Real.sqrt N) ^ 2 +
            9 / 2 * (n : ℝ) ^ 6 * (e * e) * ‖α‖ ^ 2 := by
          have hexp : ((n : ℝ) ^ 2 * (4 * Real.sqrt N + 3 / 2 * (n : ℝ) * e * ‖α‖)) ^ 2 =
              32 * (n : ℝ) ^ 4 * (Real.sqrt N) ^ 2 + 9 / 2 * (n : ℝ) ^ 6 * (e * e) * ‖α‖ ^ 2 -
                (n : ℝ) ^ 4 * (4 * Real.sqrt N - 3 / 2 * (n : ℝ) * e * ‖α‖) ^ 2 := by ring
          rw [hexp]
          have : 0 ≤ (n : ℝ) ^ 4 * (4 * Real.sqrt N - 3 / 2 * (n : ℝ) * e * ‖α‖) ^ 2 := by
            positivity
          linarith
      _ ≤ 32 * (n : ℝ) ^ 4 * N + 9 * (n : ℝ) ^ 6 * e * Q α α := by
          rw [hsq]
          have : 9 / 2 * (n : ℝ) ^ 6 * (e * e) * ‖α‖ ^ 2 ≤
              9 / 2 * (n : ℝ) ^ 6 * e * (2 * Q α α) := by
            have h3 : 0 ≤ ‖α‖ ^ 2 := sq_nonneg _
            calc 9 / 2 * (n : ℝ) ^ 6 * (e * e) * ‖α‖ ^ 2
                ≤ 9 / 2 * (n : ℝ) ^ 6 * e * ‖α‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hee (by positivity)) h3
              _ ≤ 9 / 2 * (n : ℝ) ^ 6 * e * (2 * Q α α) :=
                  mul_le_mul_of_nonneg_left hα2 (by positivity)
          linarith
  · -- the Gram entries
    set gW := gradient (fun x => w (Ψ x)) x with hgW
    have hgr : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)),
        inner ℝ (gradient f x) u = fderiv ℝ f x u := fun f u => by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hv1 : inner ℝ (gradient (fun x => v (Ψ x)) x) gW = Q α gW := by rw [hgr, hYv]
    have hw1 : inner ℝ gW gW = Q β gW := by rw [hgW, hgr, hYw]
    have hR : h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h w (Ψ x)) =
        inner ℝ α gW := by
      rw [← hα, ← hβ, ← hQ, hQs, ← hYw, ← hgr, real_inner_comm]
    have hgWb : ‖gW‖ ≤ 2 * ‖β‖ := by
      have k1 := (abs_le.mp (hQd β gW)).2
      have k2 : inner ℝ β gW ≤ ‖β‖ * ‖gW‖ := real_inner_le_norm _ _
      rw [← hw1, real_inner_self_eq_norm_sq] at k1
      by_contra hc
      push Not at hc
      have hgpos : 0 < ‖gW‖ := lt_of_le_of_lt (by positivity) hc
      have k3 := mul_lt_mul_of_pos_right hc hgpos
      have k4 : 0 ≤ ‖β‖ * ‖gW‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have k5 := mul_le_mul_of_nonneg_right he1 k4
      linarith
    rw [hv1, hR, hNv, hNw]
    have k := hQd α gW
    calc |Q α gW - inner ℝ α gW| ≤ e * (‖α‖ * ‖gW‖) := k
      _ ≤ e * (‖α‖ * (2 * ‖β‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgWb (norm_nonneg _)) he0
      _ ≤ e * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
          have : ‖α‖ * (2 * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
            linarith [sq_nonneg (‖α‖ - ‖β‖)]
          exact mul_le_mul_of_nonneg_left this he0
      _ ≤ e * (2 * Q α α + 2 * Q β β) := mul_le_mul_of_nonneg_left (by linarith) he0
      _ = 2 * e * (Q α α + Q β β) := by ring

/-- **The n=4 pointwise comparison from the general one.** At `n = 4` the constants
`32 n⁴`, `9 n⁶` are `8192`, `36864`, and the Gram constant `2` is at most `36864`: this is
the conclusion of `chartJetComparison_pointwise`. -/
theorem chartJetComparison_pointwise_of_gen_four {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (hE : Module.finrank ℝ E = 4)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Ψ : EuclideanSpace ℝ (Fin 4) → M}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ Ψ x) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 4)
    (h0 : ∀ u w : EuclideanSpace ℝ (Fin 4),
      |pullbackMetricCoefficients h Ψ x u w - inner ℝ u w| ≤ e * (‖u‖ * ‖w‖))
    (h1 : ∀ l a b : Fin 4, |fderiv ℝ (pullbackMetricCoefficients h Ψ) x (basisVec l)
      (basisVec a) (basisVec b)| ≤ e)
    {v w : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) :
    ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ^ 2 ≤
        8192 * normSq0S h (Ψ x) 2 (hessTensorAt h v (Ψ x)) +
          36864 * e * h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) ∧
      |inner ℝ (gradient (fun x => v (Ψ x)) x) (gradient (fun x => w (Ψ x)) x) -
          h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h w (Ψ x))| ≤
        36864 * e * (h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) +
          h.inner (Ψ x) (gradientFun h w (Ψ x)) (gradientFun h w (Ψ x))) := by
  obtain ⟨hH, hG⟩ := chartJetComparisonGen_pointwise hE h hΨ he0 he1 h0 h1 hv hw
  have c1 : (32 : ℝ) * ((4 : ℕ) : ℝ) ^ 4 = 8192 := by norm_num
  have c2 : (9 : ℝ) * ((4 : ℕ) : ℝ) ^ 6 = 36864 := by norm_num
  rw [c1, c2] at hH
  refine ⟨hH, hG.trans ?_⟩
  have hnn : ∀ u : TangentSpace 𝓘(ℝ, E) (Ψ x), 0 ≤ h.inner (Ψ x) u u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (h.pos _ u hu).le
  have hv0 := hnn (gradientFun h v (Ψ x))
  have hw0 := hnn (gradientFun h w (Ψ x))
  have hs : 0 ≤ e * (h.inner (Ψ x) (gradientFun h v (Ψ x)) (gradientFun h v (Ψ x)) +
      h.inner (Ψ x) (gradientFun h w (Ψ x)) (gradientFun h w (Ψ x))) :=
    mul_nonneg he0 (add_nonneg hv0 hw0)
  nlinarith

end RicciFlow.Bamler.Structure
