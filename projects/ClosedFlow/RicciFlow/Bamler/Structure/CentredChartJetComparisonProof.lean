/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartJetComparisonPrime
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Analysis.Calculus.MultilinearEuclideanBound
import DifferentialGeometry.Topology.Sequences.EventualDiagonal

/-! # The chart jet comparison on regular rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7135). We prove `CentredChartJetComparisonStatement'`
(`CentredChartJetComparisonPrime.lean`) outright.

* `chartJetComparison_pointwise` (pointwise linear algebra and the chart Hessian formula): if
  `Q = Ψ^* h` at `x` satisfies `|Q(u, w) - ⟪u, w⟫| ≤ e |u| |w|` and `|∂_l Q_ab| ≤ e`,
  `e ≤ 1/4`, then `‖D²(v ∘ Ψ)(x)‖² ≤ 8192 |∇²v|² + 36864 e |∇v|²` and the chart Gram entry
  differs from the Riemannian one by at most `36864 e (|∇v|² + |∇w|²)`. With `dΨ α = ∇v`
  (`|α|² ≤ 2 |∇v|²`), the coordinate Hessian formula `hessFun_basis_eq_jetHess` gives
  `∂_a∂_b(v ∘ Ψ) = ∇²v(∂_aΨ, ∂_bΨ) + α^l (∂_a Q_bl + ∂_b Q_al - ∂_l Q_ab) / 2` (the inverse
  metric cancels against `∂_k(v ∘ Ψ) = Q(α, e_k)`), and
  `⟪∇(v ∘ Ψ), ∇(w ∘ Ψ)⟫ - h(∇v, ∇w) = (Q - δ)(α, ∇(w ∘ Ψ))`.
* `eventually_flat_jet_bounds`: on regular rows the order `0` and `1` window bounds give
  these hypotheses uniformly in the slice (`norm_iteratedFDeriv_slice_le`,
  `flatDefect_contDiffOn`).
* `centredChartJetComparison'`: the assembly, with a diagonal tolerance sequence.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open ChartFormula

/-! ## Pointwise comparison -/

open Matrix in
/-- The finite-sum identity `Σ_k (Σ_m a_m G_mk) (Σ_l G⁻¹_kl s_l) = Σ_l a_l s_l`. -/
theorem sum_vecMul_mulVec_inv {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.det ≠ 0)
    (a s : Fin 4 → ℝ) :
    ∑ k, (∑ m, a m * G m k) * (∑ l, G⁻¹ k l * s l) = ∑ l, a l * s l := by
  have h1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)
  have h2 : a ᵥ* G ⬝ᵥ (G⁻¹ *ᵥ s) = a ⬝ᵥ s := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact h2

/-- **Pointwise chart jet comparison.** See the module docstring. -/
theorem chartJetComparison_pointwise {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (hE : Module.finrank ℝ E = 4)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Ψ : E4 → M} {x : E4}
    (hΨ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ Ψ x) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 4)
    (h0 : ∀ u w : E4,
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
  classical
  have hn1 : ∀ a : Fin 4, ‖basisVec a‖ = 1 := fun a => by simp
  obtain ⟨L, hL⟩ : ∃ L : E4 →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ x),
      L = mfderiv (𝓡 4) 𝓘(ℝ, E) Ψ x := ⟨_, rfl⟩
  set Q := pullbackMetricCoefficients h Ψ x with hQdef
  have hQ : ∀ u u' : E4, Q u u' = h.inner (Ψ x) (L u) (L u') := by
    subst hL
    intro u u'
    rfl
  have hQs : ∀ u u' : E4, Q u u' = Q u' u := fun u u' => by
    rw [hQ, hQ]
    exact h.symm _ _ _
  -- ellipticity
  have hell : ∀ u : E4, (1 - e) * ‖u‖ ^ 2 ≤ Q u u := fun u => by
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
  have hrank : Module.finrank ℝ E4 = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Ψ x)) := by
    rw [finrank_euclideanSpace_fin]
    exact hE.symm
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : E4 →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ x))) hrank).mp hLinj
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
  have hY : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ u : E4,
      fderiv ℝ (fun x => f (Ψ x)) x u = h.inner (Ψ x) (gradientFun h f (Ψ x)) (L u) := by
    intro f hf u
    subst hL
    refine Eq.trans ?_ ((mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
      (hΨ.mdifferentiableAt (by simp)) u).trans (inner_gradientFun h f (Ψ x) _).symm)
    rw [mvfderiv_eq_fderiv]
    rfl
  have hYv : ∀ u : E4, fderiv ℝ (fun x => v (Ψ x)) x u = Q α u := fun u => by
    rw [hY v hv u, ← hα, hQ]
  have hYw : ∀ u : E4, fderiv ℝ (fun x => w (Ψ x)) x u = Q β u := fun u => by
    rw [hY w hw u, ← hβ, hQ]
  have hQd : ∀ u u' : E4, |Q u u' - inner ℝ u u'| ≤ e * (‖u‖ * ‖u'‖) := h0
  refine ⟨?_, ?_⟩
  · -- the Hessian
    have hpos : ∀ u : E4, u ≠ 0 → 0 < pullbackMetricCoefficients h Ψ x u u := fun u hu => by
      have := hell u
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      change 0 < Q u u
      linarith [mul_le_mul_of_nonneg_right he1 (sq_nonneg ‖u‖), pow_pos hn 2]
    have hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun x => v (Ψ x)) x).1.det ≠ 0 :=
      coordJet_det_ne_zero hpos
    obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
      (mfderiv (𝓡 4) 𝓘(ℝ, E) Ψ x : E4 →L[ℝ] E) (h.inner (Ψ x) : E →L[ℝ] E →L[ℝ] ℝ)
      hE.symm hdet
    have hH := hessFun_basis_eq_jetHess h hΨ hv hdet b hb
    set D := coordJet (pullbackMetricCoefficients h Ψ) (fun x => v (Ψ x)) x with hD
    set N := normSq0S h (Ψ x) 2 (hessTensorAt h v (Ψ x)) with hN
    have hN0 : 0 ≤ N := normSq0S_nonneg h (Ψ x) 2 _
    -- the diagonal metric entries
    have hdiag : ∀ a : Fin 4, h.inner (Ψ x) (b a) (b a) ≤ 2 := fun a => by
      have h2 := (abs_le.mp (hQd (basisVec a) (basisVec a))).2
      have h3 : h.inner (Ψ x) (b a) (b a) = Q (basisVec a) (basisVec a) :=
        (congrArg (fun z => h.inner (Ψ x) z z) (hb a)).trans rfl
      rw [real_inner_self_eq_norm_sq, hn1] at h2
      rw [h3]
      linarith
    have hHb : ∀ a c : Fin 4, |jetHess D a c| ≤ 4 * Real.sqrt N := fun a c => by
      have k := abs_apply_le_norm0S h (Ψ x) 2 (hessTensorAt h v (Ψ x))
        (vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c))
      have e1 : hessTensorAt h v (Ψ x) (vec2 (I := 𝓘(ℝ, E)) (x := Ψ x) (b a) (b c)) =
          jetHess D a c :=
        (hessTensorAt_apply h v (Ψ x) (b a) (b c)).trans (hH a c)
      rw [e1] at k
      refine k.trans ?_
      rw [Fin.prod_univ_two]
      have hs : ∀ a : Fin 4, Real.sqrt (h.inner (Ψ x) (b a) (b a)) ≤ 2 := fun a =>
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
    have hgrad : ∀ k : Fin 4, D.2.2.1 k = ∑ m, α m * D.1 m k := fun k => by
      change fderiv ℝ (fun x => v (Ψ x)) x (basisVec k) = _
      rw [hYv]
      conv_lhs => rw [RicciFlow.Analysis.Calculus.euclideanSpace_eq_sum_single α]
      simp [map_sum, D, coordJet, Q]
    have hsplit : ∀ a c : Fin 4, D.2.2.2 a c = jetHess D a c +
        ∑ l, α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2) := fun a c => by
      have h2 := sum_vecMul_mulVec_inv hdet (fun m => α m)
        (fun l => (D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)
      beta_reduce at h2
      simp only [jetHess, jetChristoffel, hgrad]
      linear_combination h2
    have hSb : ∀ a c l : Fin 4, |(D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2| ≤ 3 / 2 * e :=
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
    have hαc : ∀ l : Fin 4, |α l| ≤ ‖α‖ := fun l => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α l
    have hentry : ∀ a c : Fin 4, |D.2.2.2 a c| ≤ 4 * Real.sqrt N + 6 * e * ‖α‖ :=
      fun a c => by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        have hsum : |∑ l, α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)| ≤
            6 * e * ‖α‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l, |α l * ((D.2.1 a c l + D.2.1 c a l - D.2.1 l a c) / 2)|
              ≤ ∑ _l : Fin 4, ‖α‖ * (3 / 2 * e) := by
                refine Finset.sum_le_sum fun l _ => ?_
                rw [abs_mul]
                exact mul_le_mul (hαc l) (hSb a c l) (abs_nonneg _) (norm_nonneg _)
            _ = 6 * e * ‖α‖ := by simp; ring
        linarith [hHb a c]
    -- the operator norm
    have hnorm := RicciFlow.Analysis.Calculus.norm_multilinear_le_sum_abs_single
      (iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x)
    have hterm : ∀ r : Fin 2 → Fin 4,
        |iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x fun i => EuclideanSpace.single (r i) (1 : ℝ)|
          ≤ 4 * Real.sqrt N + 6 * e * ‖α‖ := fun r => by
      have hr : (fun i => EuclideanSpace.single (r i) (1 : ℝ)) =
          ![basisVec (r 0), basisVec (r 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [hr]
      exact hentry (r 0) (r 1)
    have hsum : ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ≤
        16 * (4 * Real.sqrt N + 6 * e * ‖α‖) := by
      have hcard : ((Fintype.card (Fin 2 → Fin 4) : ℕ) : ℝ) = 16 := by simp
      refine hnorm.trans ((Finset.sum_le_sum fun r _ => hterm r).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hK0 : 0 ≤ 4 * Real.sqrt N + 6 * e * ‖α‖ := by positivity
    have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0
    have hQα : 0 ≤ Q α α :=
      le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hell α)
    have hee : e * e ≤ e := mul_le_of_le_one_left he0 (by linarith)
    rw [hNv]
    calc ‖iteratedFDeriv ℝ 2 (fun x => v (Ψ x)) x‖ ^ 2
        ≤ (16 * (4 * Real.sqrt N + 6 * e * ‖α‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ 8192 * (Real.sqrt N) ^ 2 + 18432 * (e * e) * ‖α‖ ^ 2 := by
          have hexp : (16 * (4 * Real.sqrt N + 6 * e * ‖α‖)) ^ 2 =
              8192 * (Real.sqrt N) ^ 2 + 18432 * (e * e) * ‖α‖ ^ 2 -
                256 * (4 * Real.sqrt N - 6 * e * ‖α‖) ^ 2 := by ring
          rw [hexp]
          linarith [sq_nonneg (4 * Real.sqrt N - 6 * e * ‖α‖)]
      _ ≤ 8192 * N + 36864 * e * Q α α := by
          rw [hsq]
          have : 18432 * (e * e) * ‖α‖ ^ 2 ≤ 18432 * e * (2 * Q α α) := by
            have h3 : 0 ≤ ‖α‖ ^ 2 := sq_nonneg _
            calc 18432 * (e * e) * ‖α‖ ^ 2 ≤ 18432 * e * ‖α‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hee (by norm_num)) h3
              _ ≤ 18432 * e * (2 * Q α α) :=
                  mul_le_mul_of_nonneg_left hα2 (mul_nonneg (by norm_num) he0)
          linarith
  · -- the Gram entries
    set gW := gradient (fun x => w (Ψ x)) x with hgW
    have hgr : ∀ (f : E4 → ℝ) (u : E4), inner ℝ (gradient f x) u = fderiv ℝ f x u :=
      fun f u => by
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
    have hQα : 0 ≤ Q α α :=
      le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hell α)
    have hQβ : 0 ≤ Q β β :=
      le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hell β)
    calc |Q α gW - inner ℝ α gW| ≤ e * (‖α‖ * ‖gW‖) := k
      _ ≤ e * (‖α‖ * (2 * ‖β‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgWb (norm_nonneg _)) he0
      _ ≤ e * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
          have : ‖α‖ * (2 * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
            linarith [sq_nonneg (‖α‖ - ‖β‖)]
          exact mul_le_mul_of_nonneg_left this he0
      _ ≤ e * (2 * Q α α + 2 * Q β β) := mul_le_mul_of_nonneg_left (by linarith) he0
      _ ≤ 36864 * e * (Q α α + Q β β) := by
          linarith [mul_nonneg he0 (add_nonneg hQα hQβ)]

/-! ## The window bounds on regular rows -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bilinear form within `t` of the inner product on the unit balls is within `t |u| |w|`
everywhere. -/
theorem abs_bilin_sub_inner_le {T : E4 →L[ℝ] E4 →L[ℝ] ℝ} {t : ℝ}
    (h : ∀ u w : E4, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → |T u w - inner ℝ u w| ≤ t) (u w : E4) :
    |T u w - inner ℝ u w| ≤ t * (‖u‖ * ‖w‖) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have hnw : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  have k := h (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) hnu.le hnw.le
  have e : T (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) - inner ℝ (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) =
      ‖u‖⁻¹ * ‖w‖⁻¹ * (T u w - inner ℝ u w) := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)] at k
  have hab : ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hu'.ne', mul_inv_cancel₀ hw'.ne', one_mul]
  calc |T u w - inner ℝ u w| = ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹) * |T u w - inner ℝ u w| := by
        rw [hab, one_mul]
    _ = ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹ * |T u w - inner ℝ u w|) := by ring
    _ ≤ ‖u‖ * ‖w‖ * t := mul_le_mul_of_nonneg_left k (by positivity)
    _ = t * (‖u‖ * ‖w‖) := by ring

/-- The row coordinate with the identity chart is the pulled-back metric. -/
theorem rowMetricCoord_refl_eq (X : ClosedUnitRicciSource.{u} E) (S : ℝ) (χ : E4 → X.data.M)
    (σ : ℝ) (z u w : E4) :
    rowMetricCoord X.data.S.base.metric S χ (OpenPartialHomeomorph.refl E4) (σ, z, u, w) =
      pullbackMetricCoefficients (X.data.S.base.metric (S + σ)) χ z u w := rfl

/-- **Uniform jet bounds of the pulled-back metrics on regular rows.** Eventually, at every
slice `σ ∈ [-1/8, 1/8]` and point of `B̄(0, R)`, the pulled-back metric is `t`-close to the
Euclidean one as a bilinear form and its first chart derivatives are bounded by `t`. -/
theorem eventually_flat_jet_bounds {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ}
    {p : ∀ i, (X i).data.M} {U : ℕ → Set E4} {χ : ∀ i, E4 → (X i).data.M}
    (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (hflat : FlatWindowConverges X S χ (-1 / 8) (1 / 8))
    (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, closedBall (0 : E4) R ⊆ U i ∧
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ closedBall (0 : E4) R,
        (∀ u w : E4, |pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) x
            u w - inner ℝ u w| ≤ t * (‖u‖ * ‖w‖)) ∧
        ∀ l a b : Fin 4, |fderiv ℝ (pullbackMetricCoefficients
            ((X i).data.S.base.metric (S i + σ)) (χ i)) x (basisVec l) (basisVec a)
            (basisVec b)| ≤ t := by
  obtain ⟨k0, hk0⟩ := hflat (closedBall 0 R) (isCompact_closedBall 0 R) 1 t ht
  filter_upwards [eventually_ge_atTop k0, hch.2.1 _ (isCompact_closedBall (0 : E4) R)]
    with i hi hKU
  refine ⟨hKU, fun σ hσ x hx => ⟨?_, ?_⟩⟩
  · intro u w
    refine abs_bilin_sub_inner_le (fun u w hu hw => ?_) u w
    have h := hk0 i hi 0 (Nat.zero_le _) (σ, x, u, w)
      ⟨hσ, hx, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hw⟩
    unfold mapDerivNorm at h
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  · intro l a b
    set Bf := pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) with hBf
    have hmem : ((σ, x, basisVec a, basisVec b) : ℝ × E4 × E4 × E4) ∈
        Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ) :=
      ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU hx, mem_univ _⟩
    have hs := RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
      (isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)) (flatDefect_contDiffOn hreg hch i)
      σ (basisVec a) (basisVec b) x hmem 1
    have h := hk0 i hi 1 le_rfl (σ, x, basisVec a, basisVec b)
      ⟨hσ, hx, by simp, by simp⟩
    unfold mapDerivNorm at h
    have h2 := hs.trans h
    rw [norm_iteratedFDeriv_one] at h2
    change ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
      inner ℝ (basisVec a) (basisVec b)) x‖ ≤ t at h2
    have hB : DifferentiableAt ℝ Bf x :=
      ((contDiffOn_pullback_metric_coefficients _ (hch.1 i).1 (hch.2.2 i).1).contDiffAt
        ((hch.1 i).1.mem_nhds (hKU hx))).differentiableAt (by simp)
    have hfd := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec a) x)).clm_apply
      (hasFDerivAt_const (basisVec b) x)).sub_const (inner ℝ (basisVec a) (basisVec b))
    have heq : fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
        inner ℝ (basisVec a) (basisVec b)) x (basisVec l) =
          fderiv ℝ Bf x (basisVec l) (basisVec a) (basisVec b) := by
      rw [hfd.fderiv]
      simp
    rw [← heq, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
          inner ℝ (basisVec a) (basisVec b)) x (basisVec l)‖
        ≤ ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
          inner ℝ (basisVec a) (basisVec b)) x‖ * ‖basisVec l‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ t := by
          have hn : ‖basisVec l‖ = 1 := by simp
          rw [hn, mul_one]
          exact h2

/-! ## Assembly -/

/-- **`CentredChartJetComparisonStatement'`, proved.** -/
theorem centredChartJetComparison' : CentredChartJetComparisonStatement'.{u} E := by
  intro hdim X S p U χ hreg hch hflat R
  have hstep : ∀ k : ℕ, ∀ᶠ i in atTop, closedBall (0 : E4) R ⊆ U i ∧
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ closedBall (0 : E4) R,
        (∀ u w : E4, |pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) x
            u w - inner ℝ u w| ≤ 1 / ((k : ℝ) + 4) * (‖u‖ * ‖w‖)) ∧
        ∀ l a b : Fin 4, |fderiv ℝ (pullbackMetricCoefficients
            ((X i).data.S.base.metric (S i + σ)) (χ i)) x (basisVec l) (basisVec a)
            (basisVec b)| ≤ 1 / ((k : ℝ) + 4) :=
    fun k => eventually_flat_jet_bounds hreg hch hflat R (by positivity)
  obtain ⟨j, hj, hev⟩ := Filter.exists_tendsto_atTop_eventually_diagonal hstep
  refine ⟨8192, by norm_num, fun i => 36864 * (1 / ((j i : ℝ) + 4)), fun i => by positivity,
    ?_, ?_⟩
  · have h1 : Tendsto (fun i => (j i : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right _ 4 (tendsto_natCast_atTop_atTop.comp hj)
    have h2 : Tendsto (fun i => 1 / ((j i : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.const_mul 36864
  · filter_upwards [hev] with i hi σ hσ x hx v w hv hw
    have hxK : x ∈ closedBall (0 : E4) R := ball_subset_closedBall hx
    obtain ⟨hKU, hb⟩ := hi
    obtain ⟨h0, h1⟩ := hb σ hσ x hxK
    have hΨ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ (χ i) x :=
      (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds (hKU hxK))
    have he1 : 1 / ((j i : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (j i) : (0 : ℝ) ≤ j i)])
    have key := chartJetComparison_pointwise hdim ((X i).data.S.base.metric (S i + σ)) hΨ
      (by positivity) he1 h0 h1 hv hw
    exact key

end RicciFlow.Bamler.Structure
