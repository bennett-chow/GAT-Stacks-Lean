/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow

/-! # The metric pairing along a local flow

Let `Φ : M → ℝ → M` be jointly smooth on `U × ℝ` (`U` open) with `∂ₛ Φ(x, s) = W(Φ(x, s))`
for `x ∈ U`. Then for `x ∈ U` the pairing `s ↦ g(dΦₛ v, dΦₛ w)` has derivative
`(L_W g)(dΦₛ v, dΦₛ w)` (`localFlow_metric_pairing_hasDerivAt`).

This is the local form of `flow_metric_pairing_hasDerivWithinAt` from the foundation, which is
stated for a global family of diffeomorphisms. The proof follows the foundation's: the
variation `(s, r) ↦ Φ(c(r), s)`, for a chart line `c` through `x` in direction `v` and inside
`U`, has commuting covariant derivatives, so `D_s dΦₛ v = ∇_{dΦₛ v} W`; metric compatibility
and Cartan's formula `L_W g = g(∇·W, ·) + g(·, ∇·W)` finish. The two private helpers of the
foundation (`covDerivAlong_locality`, `exists_chartLineCurve_global`) are re-proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold.LocalFlowMetricPairing

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The covariant derivative along a curve at `t` depends only on the germ at `t` of the
curve together with its field (a copy of the foundation's private `covDerivAlong_locality`). -/
theorem covDerivAlong_locality'
    (g : SmoothRiemannianMetric I M) (γ₁ γ₂ : ℝ → M)
    (V₁ : ∀ s, TangentSpace I (γ₁ s)) (V₂ : ∀ s, TangentSpace I (γ₂ s)) (t : ℝ)
    (hfoot : γ₁ t = γ₂ t)
    (hγ₁ : ContinuousAt γ₁ t)
    (htot : (fun s => (TotalSpace.mk' E (γ₁ s) (V₁ s) : TangentBundle I M)) =ᶠ[𝓝 t]
      (fun s => (TotalSpace.mk' E (γ₂ s) (V₂ s) : TangentBundle I M))) :
    covDerivAlong (I := I) g γ₁ V₁ t = covDerivAlong (I := I) g γ₂ V₂ t := by
  set α : M := γ₁ t with hα
  have hbase₀ : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hpre : γ₁ ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 t :=
    hγ₁.preimage_mem_nhds (hopen.mem_nhds hbase₀)
  have hcurve_eq : γ₁ =ᶠ[𝓝 t] γ₂ := by
    filter_upwards [htot] with s hs
    exact congrArg (fun p : TangentBundle I M => p.proj) hs
  have hcurve : chartCurve (I := I) α γ₁ =ᶠ[𝓝 t] chartCurve (I := I) α γ₂ := by
    filter_upwards [hcurve_eq] with s hs
    rw [chartCurve_def, chartCurve_def, hs]
  have hrep : chartRepAt (I := I) γ₁ V₁ t =ᶠ[𝓝 t] chartRepAt (I := I) γ₂ V₂ t := by
    have hpre₂ : γ₂ ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 t := by
      filter_upwards [hpre, hcurve_eq] with s hs hseq
      simp only [Set.mem_preimage] at hs ⊢; rwa [← hseq]
    filter_upwards [htot, hpre, hpre₂] with s hs hsmem hsmem₂
    simp only [Set.mem_preimage] at hsmem hsmem₂
    have h1 : chartRepAt (I := I) γ₁ V₁ t s
        = ((trivializationAt E (TangentSpace I) α) (TotalSpace.mk' E (γ₁ s) (V₁ s))).2 := by
      rw [chartRepAt_apply, ← hα,
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply (R := ℝ),
        (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem hsmem]
    have h2 : chartRepAt (I := I) γ₂ V₂ t s
        = ((trivializationAt E (TangentSpace I) α) (TotalSpace.mk' E (γ₂ s) (V₂ s))).2 := by
      rw [chartRepAt_apply, ← hfoot,
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply (R := ℝ),
        (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem hsmem₂]
    rw [h1, h2, hs]
  rw [covDerivAlong_def, covDerivAlong_def, chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [← hfoot, ← hα]
  congr 1
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hcurve.deriv_eq, hcurve.eq_of_nhds]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A smooth curve through `x ∈ U` with velocity `v` at `0`, staying in the open set `U`. -/
theorem exists_chartLine_into {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) :
    ∃ cc : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ cc ∧ cc 0 = x ∧ (∀ r, cc r ∈ U) ∧
      mfderiv 𝓘(ℝ, ℝ) I cc 0 (1 : ℝ) = v := by
  classical
  set φ : E := extChartAt I x x with hφ
  set vE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x v with hvE
  set L : ℝ → E := fun t : ℝ => φ + t • vE with hL
  have hLcont : Continuous L := by fun_prop
  have hL0 : L 0 = φ := by simp [hL]
  set S : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U with hS
  have hSn : S ∈ 𝓝 φ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhds x) ?_
    have hc : ContinuousAt (extChartAt I x).symm φ := continuousAt_extChartAt_symm x
    have hxU : U ∈ 𝓝 ((extChartAt I x).symm φ) := by
      rw [hφ, extChartAt_to_inv]; exact hU.mem_nhds hx
    exact hc hxU
  have hpre : L ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
    have := hLcont.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, hL0] at this
    exact this hSn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set c : ℝ → M := fun r : ℝ => (extChartAt I x).symm (φ + (reparam ε r) • vE) with hc
  have hmaps : ∀ r : ℝ, φ + (reparam ε r) • vE ∈ S := by
    intro r
    have hin : (reparam ε r) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_reparam_lt ε hε r
    simpa [hL] using hball hin
  refine ⟨c, ?_, ?_, fun r => (hmaps r).2, ?_⟩
  · have hreparam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => φ + (reparam ε r) • vE) := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.add ((contDiff_reparam ε).smul contDiff_const)
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x).target :=
      contMDiffOn_extChartAt_symm (n := (∞ : WithTop ℕ∞)) x
    exact hsymm.comp_contMDiff hreparam (fun r => (hmaps r).1)
  · simp [hc, reparam_zero, hφ]
  · have hLine : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => φ + (reparam ε r) • vE) 0
        (modelLinearMapToTangent
          (A := (1 : ℝ →L[ℝ] ℝ).smulRight vE)) := by
      have hrd : HasDerivAt (reparam ε) 1 0 := hasDerivAt_reparam_zero ε hε
      have hsmul : HasDerivAt (fun r : ℝ => (reparam ε r) • vE) ((1 : ℝ) • vE) 0 := by
        simpa using hrd.smul_const vE
      have hadd0 : HasDerivAt (fun r : ℝ => φ + (reparam ε r) • vE) (0 + (1 : ℝ) • vE) 0 :=
        (hasDerivAt_const (0 : ℝ) φ).add hsmul
      rw [zero_add, one_smul] at hadd0
      exact HasFDerivAt.hasMFDerivAt_model hadd0.hasFDerivAt
    have hsymmD : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm φ
        (tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
          (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E)) := by
      have hmem : φ ∈ (extChartAt I x).target := by rw [hφ]; exact mem_extChartAt_target x
      have hdiff : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm univ φ := by
        have := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x) hmem
        rwa [I.range_eq_univ] at this
      have heq : tangentLinearMapToModel
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ) =
          ContinuousLinearMap.id ℝ E := by
        rw [hφ, ← I.range_eq_univ]
        exact congrArg tangentLinearMapToModel
          (mfderivWithin_range_extChartAt_symm (I := I) (x := x))
      have heqNative : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ =
          tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
            (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E) := by
        apply tangentLinearMapToModel_injective
        rw [heq, tangentLinearMapToModel_ofModel]
      rw [← hasMFDerivWithinAt_univ]
      exact heqNative ▸ hdiff.hasMFDerivWithinAt
    have hLine0 : (fun r : ℝ => φ + (reparam ε r) • vE) 0 = φ := by
      simp [reparam_zero]
    have hcomp := (hLine0.symm ▸ hsymmD).comp 0 hLine
    have hm : mfderiv 𝓘(ℝ, ℝ) I c 0 = _ := hcomp.mfderiv
    rw [hm]
    change (1 : ℝ) • vE = v
    rw [one_smul]
    rfl

/-- Along a local flow of `W`, `D_s dΦₛ v = ∇_{dΦₛ v} W`. -/
theorem covDerivAlong_localFlow (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : M → ℝ → M) {U : Set M}
    (hU : IsOpen U)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (U ×ˢ univ))
    (hΦ : ∀ x ∈ U, ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ x s))))
    {x : M} (hx : x ∈ U) (t : ℝ) (v : TangentSpace I x) :
    covDerivAlong (I := I) g (fun s : ℝ => Φ x s)
        (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x v) t =
      (LeviCivita (I := I) g) (W : ∀ y : M, TangentSpace I y) (Φ x t)
        (mfderiv I I (fun x' => Φ x' t) x v) := by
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
      W (Φ (cc r) t) := by
    intro r
    change mfderiv 𝓘(ℝ, ℝ) I (Φ (cc r)) t (1 : ℝ) = _
    rw [(hΦ (cc r) (hccU r) t).mfderiv]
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
      = (LeviCivita (I := I) g) (W : ∀ y : M, TangentSpace I y) (Φ (cc 0) t)
        (mfderiv I I (fun x' => Φ x' t) (cc 0) v) := by
    have hγsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => Φ (cc r) t) :=
      hjoint.comp_contMDiff (hcc.prodMk contMDiff_const) (fun r => ⟨hccU r, mem_univ _⟩)
    have hstep : covDerivAlong (I := I) g (fun r : ℝ => Gg t r)
          (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ)) 0
        = covDerivAlong (I := I) g (fun r : ℝ => Φ (cc r) t)
          (fun r : ℝ => (W : ∀ y : M, TangentSpace I y) (Φ (cc r) t)) 0 := by
      refine covDerivAlong_locality' (I := I) g _ _ _ _ 0 rfl ?_ ?_
      · exact hγsm.continuous.continuousAt
      · refine Filter.Eventually.of_forall fun r => ?_
        change (TotalSpace.mk' E (Φ (cc r) t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t (1 : ℝ)) : TangentBundle I M) = _
        rw [hsec r]
    rw [hstep, covDerivAlong_restrict_eq_leviCivita (I := I) g (fun r : ℝ => Φ (cc r) t)
      (W : ∀ y : M, TangentSpace I y) 0 hγsm W.mdifferentiableAt]
    rw [hchain t]
  exact hL.symm.trans (hcomm_t.trans hR)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The chart representative of `s ↦ dΦₛ u` is differentiable. -/
theorem differentiableAt_chartRepAt_localFlow (Φ : M → ℝ → M) {U : Set M}
    (hU : IsOpen U)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (U ×ˢ univ))
    {x : M} (hx : x ∈ U) (t : ℝ) (u : TangentSpace I x) :
    DifferentiableAt ℝ (chartRepAt (I := I) (fun s : ℝ => Φ x s)
      (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x u) t) t := by
  classical
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  set α : M := Φ x t with hα
  have hjAt : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (x, t) :=
    hjoint.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩)
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (8 : ℕ)
      (Function.uncurry (fun (s : ℝ) (y : M) => Φ y s)) (t, x) :=
    (hjAt.comp (t, x) (contMDiffAt_snd.prodMk contMDiffAt_fst)).of_le h8le
  have h_smooth := ContMDiffAt.mfderiv_apply (I := I) (I' := I)
    (f := fun (s : ℝ) (y : M) => Φ y s) (g := fun _ : ℝ => x) (g₁ := id)
    (g₂ := fun _ : ℝ => u) (x₀ := t) (n := (8 : ℕ)) (m := (1 : ℕ))
    hf contMDiffAt_const contMDiffAt_id contMDiffAt_const
    (by exact_mod_cast (by norm_num : (1 : ℕ) + 1 ≤ 8))
  have hcontAt : ContinuousAt (fun s : ℝ => Φ x s) t :=
    (hjAt.comp t (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have hpre : (fun s : ℝ => Φ x s) ⁻¹' (chartAt H α).source ∈ 𝓝 t :=
    hcontAt.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have heq : (fun s : ℝ => inTangentCoordinates I I (fun _ : ℝ => x) (fun s : ℝ => Φ x s)
        (fun s : ℝ => mfderiv I I (fun y : M => Φ y s) x) t s u) =ᶠ[𝓝 t]
      chartRepAt (I := I) (fun s : ℝ => Φ x s)
        (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x u) t := by
    filter_upwards [hpre] with p hp
    have hxsrc : (fun _ : ℝ => x) p ∈ (chartAt H ((fun _ : ℝ => x) t)).source := by
      simp [mem_chart_source]
    have hysrc : (fun s : ℝ => Φ x s) p ∈ (chartAt H ((fun s : ℝ => Φ x s) t)).source := hp
    rw [inTangentCoordinates_eq (I := I) (I' := I) (f := fun _ : ℝ => x)
      (g := fun s : ℝ => Φ x s) (ϕ := fun s : ℝ => mfderiv I I (fun y : M => Φ y s) x)
      hxsrc hysrc]
    have htarget_eq : (tangentBundleCore I M).coordChange (achart H (Φ x p)) (achart H α)
          (Φ x p) =
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (Φ x p) :=
      (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (b₀ := α) (b := Φ x p)
        hp).symm
    change (tangentBundleCore I M).coordChange (achart H (Φ x p)) (achart H α) (Φ x p)
        (mfderiv I I (fun y : M => Φ y p) x
          ((tangentBundleCore I M).coordChange (achart H x) (achart H x) x u)) =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (Φ x p)
        (mfderiv I I (fun x' => Φ x' p) x u)
    rw [htarget_eq, (tangentBundleCore I M).coordChange_self (achart H x) x
      (mem_chart_source H x) u]
    rfl
  have hcd : ContDiffAt ℝ (1 : ℕ) (chartRepAt (I := I) (fun s : ℝ => Φ x s)
      (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x u) t) t := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (h_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (1 : ℕ) _ t).congr_of_eventuallyEq heq.symm
  exact hcd.differentiableAt (by norm_num)

/-- **Metric pairing along a local flow.** -/
theorem localFlow_metric_pairing_hasDerivAt (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : M → ℝ → M) {U : Set M}
    (hU : IsOpen U)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (U ×ˢ univ))
    (hΦ : ∀ x ∈ U, ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ x s))))
    {x : M} (hx : x ∈ U) (t : ℝ) (v w : TangentSpace I x) :
    HasDerivAt (fun s : ℝ => g.inner (Φ x s) (mfderiv I I (fun x' => Φ x' s) x v)
        (mfderiv I I (fun x' => Φ x' s) x w))
      (lieDerivMetric (I := I) g W (Φ x t) (mfderiv I I (fun x' => Φ x' t) x v)
        (mfderiv I I (fun x' => Φ x' t) x w)) t := by
  have hjAt : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.1 p.2) (x, t) :=
    hjoint.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩)
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => Φ x s) t :=
    hjAt.comp t (contMDiffAt_const.prodMk contMDiffAt_id)
  have hchartDeriv : DifferentiableAt ℝ (chartCurve (I := I) (Φ x t) (fun s : ℝ => Φ x s)) t := by
    have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        ((extChartAt I (Φ x t)) ∘ (fun s : ℝ => Φ x s)) t :=
      (contMDiffAt_extChartAt (I := I) (x := Φ x t)).comp t hγ_at
    exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by simp)
  have hmc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := I) g
    (fun s : ℝ => Φ x s) (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x v)
    (fun s : ℝ => mfderiv I I (fun x' => Φ x' s) x w) t hγ_at.continuousAt hchartDeriv
    (differentiableAt_chartRepAt_localFlow Φ hU hjoint hx t v)
    (differentiableAt_chartRepAt_localFlow Φ hU hjoint hx t w)
  rw [covDerivAlong_localFlow g W Φ hU hjoint hΦ hx t v,
    covDerivAlong_localFlow g W Φ hU hjoint hΦ hx t w] at hmc
  rw [cartan_formula_for_lie_deriv_metric]
  exact hmc

end RicciFlow.Analysis.Manifold.LocalFlowMetricPairing
