/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChildren

/-! # (β1a-2-i-b) over local Mazur–Ulam: the generator is affine in a Euclidean chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
Proves `FlatChartKillingAffineStatement` (`FlatKillingFieldGrowthChildren.lean`) over the shared
route child (β1a-1b) `LocalMazurUlamStatement`.

* Near `u₀ = Ψ y₀`, for `|t| < ε` and `u` in a ball `B`, `u ↦ Ψ ψ(Ψ⁻¹ u, t)` is
  distance-preserving on `B`, hence an affine isometry `A_t` there, with linear part `L_t`.
* The orbits give `d/dt|₀ Ψ ψ(Ψ⁻¹ u, t) = V u := dΨ X(Ψ⁻¹ u)`, so `t ↦ L_t h` is differentiable
  at `0` for `h` in a basis, hence for all `h`, with a linear derivative `S h`; therefore
  `V u - V u₀ = S (u - u₀)` on `B`.
* A locally affine map on a connected open set is affine (`affine_of_locallyAffine`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Topology Metric
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure
namespace FlatKillingFieldGrowthAffineProof

/-- A map that is affine near every point of a connected open set is affine on it. -/
theorem affine_of_locallyAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} (hTo : IsOpen T) (hTc : IsPreconnected T) (V : E → E)
    (hloc : ∀ u₀ ∈ T, ∃ r > 0, ∃ S : E →L[ℝ] E, ∃ b : E, ∀ u ∈ ball u₀ r, V u = S u + b) :
    ∃ S : E →L[ℝ] E, ∃ b : E, ∀ u ∈ T, V u = S u + b := by
  rcases T.eq_empty_or_nonempty with hT | ⟨u₀, hu₀⟩
  · exact ⟨0, 0, by simp [hT]⟩
  have hderiv : ∀ u ∈ T, ∃ S : E →L[ℝ] E, ∀ᶠ w in 𝓝 u, HasFDerivAt V S w := by
    intro u hu
    obtain ⟨r, hr, S, b, hSb⟩ := hloc u hu
    refine ⟨S, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    have heq : V =ᶠ[𝓝 w] fun v => S v + b := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact hSb v hv
    exact (S.hasFDerivAt.add_const b).congr_of_eventuallyEq heq
  have hdiff : DifferentiableOn ℝ V T := fun u hu => by
    obtain ⟨S, hS⟩ := hderiv u hu
    exact hS.self_of_nhds.differentiableAt.differentiableWithinAt
  have hD0 : ∀ w ∈ T, HasFDerivAt (fderiv ℝ V) (0 : E →L[ℝ] (E →L[ℝ] E)) w := by
    intro w hw
    obtain ⟨S, hS⟩ := hderiv w hw
    have h : fderiv ℝ V =ᶠ[𝓝 w] fun _ => S := hS.mono fun v hv => hv.fderiv
    exact (hasFDerivAt_const S w).congr_of_eventuallyEq h
  have hconst : ∀ u ∈ T, fderiv ℝ V u = fderiv ℝ V u₀ := fun u hu =>
    hTo.is_const_of_fderiv_eq_zero hTc
      (fun w hw => (hD0 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD0 w hw).fderiv) hu hu₀
  set S₀ := fderiv ℝ V u₀ with hS₀
  have hg : DifferentiableOn ℝ (fun v => S₀ v + (V u₀ - S₀ u₀)) T :=
    (S₀.differentiable.add_const _).differentiableOn
  have heqOn := hTo.eqOn_of_fderiv_eq hTc hdiff hg
    (fun x hx => by rw [hconst x hx, (S₀.hasFDerivAt.add_const _).fderiv]) hu₀
    (by abel)
  exact ⟨S₀, V u₀ - S₀ u₀, fun u hu => heqOn hu⟩

/-- Along an orbit through a point of the chart source, the chart coordinates have velocity
`dΨ X` at `t = 0`. -/
theorem orbit_chart_hasDerivAt {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞)
    (ψ : M × ℝ → M) (h0 : ∀ x, ψ (x, 0) = x) (X : (x : M) → TangentSpace (𝓡 d) x)
    (hint : ∀ x, IsMIntegralCurve (fun t : ℝ => ψ (x, t)) X) (a : M) (ha : a ∈ Ψ.source) :
    HasDerivAt (fun t : ℝ => Ψ (ψ (a, t)))
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ a (X a) : EuclideanSpace ℝ (Fin d)) 0 := by
  have ha0 : ψ (a, 0) ∈ Ψ.source := by rw [h0]; exact ha
  have hΨ : HasMFDerivAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0))
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0))) :=
    (Ψ.mdifferentiableAt (by simp) ha0).hasMFDerivAt
  have hc := hΨ.comp (0 : ℝ) (hint a 0)
  rw [hasMFDerivAt_iff_hasFDerivAt] at hc
  have hc' : HasFDerivAt (fun t : ℝ => Ψ (ψ (a, t)))
      ((mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (ψ (a, 0))))) 0 := hc
  have hval : (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0)) (X (ψ (a, 0))) :
      EuclideanSpace ℝ (Fin d)) = mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ a (X a) := by
    rw [h0]
  have hc'' : HasFDerivAt (fun t : ℝ => Ψ (ψ (a, t)))
      (ContinuousLinearMap.toSpanSingleton ℝ
        (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0)) (X (ψ (a, 0))) :
          EuclideanSpace ℝ (Fin d))) 0 := by
    refine hc'.congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (ψ (a, 0))
      ((1 : ℝ) • X (ψ (a, 0))) = (1 : ℝ) • (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ
        (ψ (a, 0)) (X (ψ (a, 0))) : EuclideanSpace ℝ (Fin d))
    rw [one_smul]
    exact (one_smul ℝ _).symm
  exact (hasDerivAt_iff_hasFDerivAt.mpr hc'').congr_deriv hval

end FlatKillingFieldGrowthAffineProof

open FlatKillingFieldGrowthAffineProof in
/-- **(β1a-2-i-b) over (β1a-1b).** -/
theorem flatChartKillingAffine_of_localMazurUlam (hMU : LocalMazurUlamStatement) :
    FlatChartKillingAffineStatement.{u} := by
  intro d _ M _ _ _ _ g Ψ hconv hdist ψ hψ h0 hiso X hint
  set V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u =>
    (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (Ψ.symm u) (X (Ψ.symm u)) :
      EuclideanSpace ℝ (Fin d)) with hV
  have hcs : ContinuousOn Ψ.symm Ψ.target := Ψ.symm.contMDiffOn.continuousOn
  have hloc : ∀ u₀ ∈ Ψ.target, ∃ r > 0,
      ∃ S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ∃ b : EuclideanSpace ℝ (Fin d), ∀ u ∈ ball u₀ r, V u = S u + b := by
    intro u₀ hu₀
    have hy₀ : Ψ.symm u₀ ∈ Ψ.source := Ψ.toPartialEquiv.map_target hu₀
    -- a uniform time and a ball
    have hpre : ψ ⁻¹' Ψ.source ∈ 𝓝 (Ψ.symm u₀, (0 : ℝ)) :=
      hψ.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds (by rw [h0]; exact hy₀))
    obtain ⟨U, hU, Tm, hT, hUT⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
    obtain ⟨U', hU'U, hU'o, hy₀U'⟩ := mem_nhds_iff.mp hU
    have hWo : IsOpen (Ψ.target ∩ Ψ.symm ⁻¹' U') :=
      hcs.isOpen_inter_preimage Ψ.open_target hU'o
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo u₀ ⟨hu₀, hy₀U'⟩
    set B := ball u₀ r with hB
    have hu₀B : u₀ ∈ B := mem_ball_self hr
    have hBt : ∀ u ∈ B, u ∈ Ψ.target := fun u hu => (hball hu).1
    have hBs : ∀ u ∈ B, Ψ.symm u ∈ Ψ.source := fun u hu =>
      Ψ.toPartialEquiv.map_target (hBt u hu)
    have hBr : ∀ u ∈ B, Ψ (Ψ.symm u) = u := fun u hu =>
      Ψ.toPartialEquiv.right_inv (hBt u hu)
    have hmove : ∀ u ∈ B, ∀ t : ℝ, |t| < ε → ψ (Ψ.symm u, t) ∈ Ψ.source := fun u hu t ht =>
      hUT ⟨hU'U (hball hu).2, hεT (by rw [mem_ball, Real.dist_eq, sub_zero]; exact ht)⟩
    -- the flow is affine on the ball for short times
    have hpres : ∀ t : ℝ, |t| < ε → ∀ u ∈ B, ∀ u' ∈ B,
        dist (Ψ (ψ (Ψ.symm u, t))) (Ψ (ψ (Ψ.symm u', t))) = dist u u' := by
      intro t ht u hu u' hu'
      have he : edist (Ψ (ψ (Ψ.symm u, t))) (Ψ (ψ (Ψ.symm u', t))) = edist u u' := by
        rw [← hdist _ (hmove u hu t ht) _ (hmove u' hu' t ht), hiso,
          hdist _ (hBs u hu) _ (hBs u' hu'), hBr u hu, hBr u' hu']
      rw [dist_edist, dist_edist, he]
    have hMUt : ∀ t : ℝ, ∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
        |t| < ε → EqOn (fun u => Ψ (ψ (Ψ.symm u, t))) A B := by
      intro t
      by_cases ht : |t| < ε
      · obtain ⟨A, hA⟩ :=
          hMU d B (fun u => Ψ (ψ (Ψ.symm u, t))) isOpen_ball (convex_ball _ _) (hpres t ht)
        exact ⟨A, fun _ => hA⟩
      · exact ⟨AffineIsometryEquiv.refl ℝ _, fun h => absurd h ht⟩
    choose A hA using hMUt
    set L : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun t =>
      (A t).linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap with hL
    have hAff : ∀ t : ℝ, |t| < ε → ∀ u ∈ B,
        Ψ (ψ (Ψ.symm u, t)) - Ψ (ψ (Ψ.symm u₀, t)) = L t (u - u₀) := by
      intro t ht u hu
      have h1 : Ψ (ψ (Ψ.symm u, t)) = A t u := hA t ht hu
      have h2 : Ψ (ψ (Ψ.symm u₀, t)) = A t u₀ := hA t ht hu₀B
      have h3 := (A t).map_vsub u u₀
      rw [vsub_eq_sub, vsub_eq_sub] at h3
      rw [h1, h2, ← h3]
      rfl
    -- derivatives at `t = 0`
    have hevε : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      rwa [mem_ball, Real.dist_eq, sub_zero] at ht
    have hD : ∀ u ∈ B, HasDerivAt (fun t : ℝ => Ψ (ψ (Ψ.symm u, t))) (V u) 0 := fun u hu =>
      orbit_chart_hasDerivAt Ψ ψ h0 X hint _ (hBs u hu)
    have hLD : ∀ u ∈ B, HasDerivAt (fun t : ℝ => L t (u - u₀)) (V u - V u₀) 0 := by
      intro u hu
      refine ((hD u hu).sub (hD u₀ hu₀B)).congr_of_eventuallyEq ?_
      filter_upwards [hevε] with t ht
      exact (hAff t ht u hu).symm
    -- a basis
    let bs := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let ρ : Fin d → ℝ := fun i => r / (2 * (‖bs i‖ + 1))
    have hρ0 : ∀ i, 0 < ρ i := fun i => div_pos hr (by positivity)
    have hρr : ∀ i, ρ i * (2 * (‖bs i‖ + 1)) = r := fun i => div_mul_cancel₀ r (by positivity)
    have hρB : ∀ i, u₀ + ρ i • bs i ∈ B := fun i => by
      rw [hB, mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 i)]
      have h2 := hρr i
      nlinarith [mul_pos (hρ0 i) (by positivity : (0 : ℝ) < ‖bs i‖ + 2)]
    set Dv : Fin d → EuclideanSpace ℝ (Fin d) := fun i =>
      (ρ i)⁻¹ • (V (u₀ + ρ i • bs i) - V u₀)
    have hDi : ∀ i, HasDerivAt (fun t : ℝ => L t (bs i)) (Dv i) 0 := by
      intro i
      have h := (hLD _ (hρB i)).const_smul (ρ i)⁻¹
      have heq : ∀ t : ℝ, (ρ i)⁻¹ • L t (u₀ + ρ i • bs i - u₀) = L t (bs i) := fun t => by
        rw [add_sub_cancel_left, map_smul, smul_smul, inv_mul_cancel₀ (hρ0 i).ne', one_smul]
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (heq t).symm)
    set S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap (bs.constr ℝ Dv) with hS
    have hSapp : ∀ h, S h = ∑ i, bs.equivFun h i • Dv i := fun h => by
      simp only [hS, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype]
    have hLS : ∀ h, HasDerivAt (fun t : ℝ => L t h) (S h) 0 := by
      intro h
      have hsum := HasDerivAt.fun_sum (u := Finset.univ)
        (fun i _ => (hDi i).const_smul (bs.equivFun h i))
      have heq : ∀ t : ℝ, ∑ i, bs.equivFun h i • L t (bs i) = L t h := fun t => by
        conv_rhs => rw [← bs.sum_equivFun h]
        rw [map_sum]
        simp only [map_smul]
      rw [hSapp]
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (heq t).symm)
    refine ⟨r, hr, S, V u₀ - S u₀, fun u hu => ?_⟩
    have huniq := (hLD u hu).unique (hLS (u - u₀))
    rw [map_sub] at huniq
    rw [sub_eq_iff_eq_add] at huniq
    rw [huniq]
    abel
  obtain ⟨S, b, hSb⟩ := affine_of_locallyAffine Ψ.open_target hconv.isPreconnected V hloc
  refine ⟨S, b, fun y hy => ?_⟩
  have hl : Ψ.symm (Ψ y) = y := Ψ.toPartialEquiv.left_inv hy
  have h := hSb (Ψ y) (Ψ.toPartialEquiv.map_source hy)
  have hval : (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ (Ψ.symm (Ψ y))
      (X (Ψ.symm (Ψ y))) : EuclideanSpace ℝ (Fin d)) =
        mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y (X y) := by
    rw [hl]
  exact hval.symm.trans h

end RicciFlow.Bamler.Structure
