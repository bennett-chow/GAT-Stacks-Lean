/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamBranch
import RicciFlow.Analysis.Manifold.CoordNormalGaussODE
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

/-! # The convergent-argmin implicit function theorem (child A2)

`convArgmin` proves `ConvArgminStatement`. The critical-point maps
`Ψ k (z, y) = ∂_y F k (z, y)` converge in `C^∞`; their limit has the root `yinf` with invertible
`y`-derivative (the Hessian), so DG's moving implicit function theorem
`CompactRootTube.exists_root_cInf` gives roots `cm k → yinf` in `C^∞`. Uniform positivity of
the Hessians (`C¹` convergence of `Ψ k`) makes each root the unique minimiser on a fixed ball.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
open RicciFlow.Analysis.Manifold.ParamCalculus
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

section Partial

variable {Z E Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The partial derivative in the second variable, at a point of differentiability. -/
theorem fderiv_slice_eq {f : Z × E → Y} {u : Z × E} (hf : DifferentiableAt ℝ f u) :
    fderiv ℝ (fun y => f (u.1, y)) u.2 =
      (fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hd : HasFDerivAt f (fderiv ℝ f (u.1, u.2)) (u.1, u.2) := by
    simpa using hf.hasFDerivAt
  exact (hd.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)).fderiv

/-- Precomposition with `inr`, as a continuous linear map. -/
def inrPrecomp : (Z × E →L[ℝ] Y) →L[ℝ] (E →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ E (Z × E) Y).flip (ContinuousLinearMap.inr ℝ Z E)

@[simp] theorem inrPrecomp_apply (L : Z × E →L[ℝ] Y) :
    inrPrecomp L = L.comp (ContinuousLinearMap.inr ℝ Z E) := rfl

/-- `‖(A ∘ inr) v w‖ ≤ ‖A‖ ‖v‖ ‖w‖`. -/
theorem norm_comp_inr_apply_le (A : Z × E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ‖A.comp (ContinuousLinearMap.inr ℝ Z E) v w‖ ≤ ‖A‖ * ‖v‖ * ‖w‖ := by
  have h := A.le_opNorm₂ (0, v) w
  have hn : ‖((0 : Z), v)‖ = ‖v‖ := by simp [Prod.norm_def]
  simpa [hn] using h

end Partial

/-- **Child A2, proved** (over DG's moving implicit function theorem). -/
theorem convArgmin : ConvArgminStatement := by
  intro Z E _ _ _ _ _ _ W hW F Finf yinf z₀ hW₀ hFinf hFk hconv hy hcrit hpos
  classical
  set y₀ := yinf z₀ with hy₀
  set u₀ : Z × E := (z₀, y₀) with hu₀
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hFk
  set F' : ℕ → Z × E → ℝ := fun k => if k₀ ≤ k then F k else Finf with hF'
  have hF'c : ∀ k, ContDiffOn ℝ ∞ (F' k) W := by
    intro k
    by_cases hk : k₀ ≤ k
    · simp only [F', hk, ↓reduceIte]; exact hk₀ k hk
    · simp only [F', hk, ↓reduceIte]; exact hFinf
  have hF'eq : ∀ k, k₀ ≤ k → F' k = F k := fun k hk => by simp only [F', hk, ↓reduceIte]
  have hF'conv : MapCInfConvergenceOnCompacts W F' Finf :=
    hconv.congr_eventually hW
      (eventually_atTop.2 ⟨k₀, fun k hk u _ => by rw [hF'eq k hk]⟩) (fun _ _ => rfl)
  -- the critical-point maps
  set Ψ : ℕ → Z × E → (E →L[ℝ] ℝ) := fun k u => fderiv ℝ (fun y => F' k (u.1, y)) u.2
    with hΨ
  set Ψinf : Z × E → (E →L[ℝ] ℝ) := fun u => fderiv ℝ (fun y => Finf (u.1, y)) u.2
    with hΨinf
  have hdiffW : ∀ {f : Z × E → ℝ}, ContDiffOn ℝ ∞ f W → ∀ u ∈ W, DifferentiableAt ℝ f u :=
    fun hf u hu => (hf.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hu)
  have hfdW : ∀ {f : Z × E → ℝ}, ContDiffOn ℝ ∞ f W →
      ContDiffOn ℝ ∞ (fun u => fderiv ℝ f u) W :=
    fun hf => ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hf).2
  have hΨeq : ∀ {f : Z × E → ℝ}, ContDiffOn ℝ ∞ f W →
      EqOn (fun u => fderiv ℝ (fun y => f (u.1, y)) u.2)
        (fun u => inrPrecomp (fderiv ℝ f u)) W :=
    fun hf u hu => by simp only [inrPrecomp_apply]; exact fderiv_slice_eq (hdiffW hf u hu)
  have hLc : ContDiff ℝ ∞ (inrPrecomp (Z := Z) (E := E) (Y := ℝ)) :=
    ContinuousLinearMap.contDiff _
  have hΨc : ∀ k, ContDiffOn ℝ ∞ (Ψ k) W := fun k =>
    (hLc.comp_contDiffOn (hfdW (hF'c k))).congr fun u hu => hΨeq (hF'c k) hu
  have hΨinfc : ContDiffOn ℝ ∞ Ψinf W :=
    (hLc.comp_contDiffOn (hfdW hFinf)).congr fun u hu => hΨeq hFinf hu
  have hΨconv : MapCInfConvergenceOnCompacts W Ψ Ψinf := by
    have h1 := hF'conv.fderivOn hW hF'c hFinf
    have h2 := h1.comp_of_finiteDimensional hW isOpen_univ
      (mapCInfConvergence_const (inrPrecomp (Z := Z) (E := E) (Y := ℝ)))
      (fun k => hfdW (hF'c k)) (hfdW hFinf) (fun _ => hLc.contDiffOn)
      hLc.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
    exact h2.congr hW (fun k => hΨeq (hF'c k)) (hΨeq hFinf)
  -- Hessians as partial derivatives of `Ψ`
  have hHess : ∀ {f : Z × E → ℝ}, ContDiffOn ℝ ∞ f W → ∀ u ∈ W,
      fderiv ℝ (fderiv ℝ fun y => f (u.1, y)) u.2 =
        (fderiv ℝ (fun u => fderiv ℝ (fun y => f (u.1, y)) u.2) u).comp
          (ContinuousLinearMap.inr ℝ Z E) := by
    intro f hf u hu
    have hc : ContDiffOn ℝ ∞ (fun u => fderiv ℝ (fun y => f (u.1, y)) u.2) W :=
      (hLc.comp_contDiffOn (hfdW hf)).congr fun u hu => hΨeq hf hu
    exact fderiv_slice_eq (f := fun u => fderiv ℝ (fun y => f (u.1, y)) u.2)
      ((hc.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hu))
  set Hinf : Z × E → E →L[ℝ] E →L[ℝ] ℝ := fun u => (fderiv ℝ Ψinf u).comp
    (ContinuousLinearMap.inr ℝ Z E) with hHinf
  have hHinfc : ContinuousAt Hinf u₀ := by
    have hc : ContinuousOn (fun u => fderiv ℝ Ψinf u) W :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hΨinfc).2.continuousOn
    exact ((inrPrecomp (Z := Z) (E := E) (Y := E →L[ℝ] ℝ)).continuous.comp_continuousOn
      hc).continuousAt (hW.mem_nhds hW₀)
  have hHinf_eq : ∀ z y, (z, y) ∈ W →
      fderiv ℝ (fderiv ℝ fun y' => Finf (z, y')) y = Hinf (z, y) :=
    fun z y h => hHess hFinf (z, y) h
  have hHk_eq : ∀ k, ∀ z y, (z, y) ∈ W → fderiv ℝ (fderiv ℝ fun y' => F' k (z, y')) y =
      (fderiv ℝ (Ψ k) (z, y)).comp (ContinuousLinearMap.inr ℝ Z E) :=
    fun k z y h => hHess (hF'c k) (z, y) h
  have hpos₀ : ∀ v : E, v ≠ 0 → 0 < Hinf u₀ v v := fun v hv => by
    have h := hpos v hv
    rw [hHinf_eq z₀ y₀ hW₀] at h
    exact h
  obtain ⟨r₁, hr₁, c, hc, C, -, hcoer⟩ := CoordNormalGauss.exists_coercive_near hHinfc hpos₀
  obtain ⟨ρW, hρW, hρWW⟩ := Metric.isOpen_iff.1 hW u₀ hW₀
  set s := min r₁ ρW / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsr : s < r₁ := by have := min_le_left r₁ ρW; linarith
  have hsW : s < ρW := by have := min_le_right r₁ ρW; linarith
  have hcbW : Metric.closedBall u₀ s ⊆ W :=
    (Metric.closedBall_subset_ball hsW).trans hρWW
  have hcbr : Metric.closedBall u₀ s ⊆ Metric.ball u₀ r₁ := Metric.closedBall_subset_ball hsr
  -- uniform Hessian bounds
  have hHinfpos : ∀ z y, (z, y) ∈ Metric.closedBall u₀ s → ∀ v : E,
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ fun y' => Finf (z, y')) y v v := by
    intro z y hu v
    rw [hHinf_eq z y (hcbW hu)]
    exact (hcoer (z, y) (hcbr hu) v).1
  obtain ⟨k₁, hk₁⟩ := hΨconv (Metric.closedBall u₀ s) (isCompact_closedBall _ _) hcbW 1 (c / 2)
    (half_pos hc)
  have hHkpos : ∀ k, k₁ ≤ k → ∀ z y, (z, y) ∈ Metric.closedBall u₀ s → ∀ v : E,
      c / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ fun y' => F' k (z, y')) y v v := by
    intro k hk z y hu v
    have huW := hcbW hu
    have h1 := hk₁ k hk 1 le_rfl (z, y) hu
    simp only [mapDerivNorm, norm_iteratedFDeriv_one] at h1
    have hd : fderiv ℝ (fun y => Ψ k y - Ψinf y) (z, y) =
        fderiv ℝ (Ψ k) (z, y) - fderiv ℝ Ψinf (z, y) :=
      fderiv_sub ((hΨc k).differentiableOn (by simp) |>.differentiableAt (hW.mem_nhds huW))
        (hΨinfc.differentiableOn (by simp) |>.differentiableAt (hW.mem_nhds huW))
    rw [hd] at h1
    have h2 := norm_comp_inr_apply_le (fderiv ℝ (Ψ k) (z, y) - fderiv ℝ Ψinf (z, y)) v v
    have h3 := hHinfpos z y hu v
    rw [hHinf_eq z y huW] at h3
    rw [hHk_eq k z y huW]
    have h4 : ((fderiv ℝ (Ψ k) (z, y) - fderiv ℝ Ψinf (z, y)).comp
        (ContinuousLinearMap.inr ℝ Z E)) v v =
        (fderiv ℝ (Ψ k) (z, y)).comp (ContinuousLinearMap.inr ℝ Z E) v v - Hinf (z, y) v v := by
      simp [hHinf]
    rw [h4, Real.norm_eq_abs] at h2
    have h5 : ‖fderiv ℝ (Ψ k) (z, y) - fderiv ℝ Ψinf (z, y)‖ * ‖v‖ * ‖v‖ ≤ c / 2 * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]; gcongr
    nlinarith [abs_le.1 (h2.trans h5)]
  -- the parameter radius
  set r₂ := s / 4 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  obtain ⟨ε₁, hε₁, hyε⟩ := Metric.continuousAt_iff.1 hy.continuous.continuousAt r₂ hr₂0
  obtain ⟨ε₂, hε₂, hcε⟩ := Metric.eventually_nhds_iff.1 hcrit
  set ε := min (min ε₁ ε₂) r₂ / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hεm : ε * 3 = min (min ε₁ ε₂) r₂ := by rw [hε]; ring
  have hε1 : 2 * ε < ε₁ := by
    have h := min_le_left (min ε₁ ε₂) r₂
    have h' := min_le_left ε₁ ε₂
    linarith
  have hε2 : 2 * ε < ε₂ := by
    have h := min_le_left (min ε₁ ε₂) r₂
    have h' := min_le_right ε₁ ε₂
    linarith
  have hεr : ε < r₂ := by
    have h := min_le_right (min ε₁ ε₂) r₂
    linarith
  have hyclose : ∀ z ∈ Metric.closedBall z₀ (2 * ε), dist (yinf z) y₀ < r₂ :=
    fun z hz => hyε ((Metric.mem_closedBall.1 hz).trans_lt hε1)
  have hcrit' : ∀ z ∈ Metric.closedBall z₀ (2 * ε), Ψinf (z, yinf z) = 0 :=
    fun z hz => hcε ((Metric.mem_closedBall.1 hz).trans_lt hε2)
  have hmemball : ∀ z y, dist z z₀ ≤ ε → dist y y₀ < 3 * r₂ → (z, y) ∈ Metric.ball u₀ s := by
    intro z y hz hy'
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hFinfat : ∀ z y, (z, y) ∈ W → ContDiffAt ℝ 2 (fun y => Finf (z, y)) y := fun z y h =>
    ((hFinf.contDiffAt (hW.mem_nhds h)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  set D : Set (Z × E) := Metric.ball u₀ s with hD
  have hDW : D ⊆ W := Metric.ball_subset_closedBall.trans hcbW
  have hclos : closure (Metric.ball z₀ ε) = Metric.closedBall z₀ ε := closure_ball _ hε0.ne'
  have hpar : ∀ p ∈ closure (Metric.ball z₀ ε), dist p z₀ ≤ ε := fun p hp => by
    rw [hclos] at hp; exact hp
  have hpar2 : ∀ p ∈ closure (Metric.ball z₀ ε), p ∈ Metric.closedBall z₀ (2 * ε) :=
    fun p hp => Metric.mem_closedBall.2 ((hpar p hp).trans (by linarith))
  let T : CompactRootTube D (Metric.ball z₀ (2 * ε)) {z₀} Ψinf yinf :=
    { parameterDomain := Metric.ball z₀ ε
      rho := r₂
      isOpen_parameterDomain := Metric.isOpen_ball
      isCompact_closure_parameterDomain := by rw [hclos]; exact isCompact_closedBall _ _
      K_subset_parameterDomain := singleton_subset_iff.2 (Metric.mem_ball_self hε0)
      closure_parameterDomain_subset := by
        rw [hclos]; exact Metric.closedBall_subset_ball (by linarith)
      rho_pos := hr₂0
      isOpen_domain := Metric.isOpen_ball
      isOpen_ambient := Metric.isOpen_ball
      limit_equation_smooth := hΨinfc.mono hDW
      limit_branch_smooth := hy.contDiffOn
      limit_root := fun p hp => hcrit' p (hpar2 p hp)
      tube_subset := fun p hp x hx => by
        have h1 := hyclose p (hpar2 p hp)
        have h2 := dist_triangle x (yinf p) y₀
        have h3 : dist x (yinf p) ≤ r₂ := hx
        exact hmemball p x (hpar p hp) (by linarith)
      limit_unique := fun p hp x hx h0 => by
        have h1 := hyclose p (hpar2 p hp)
        have h2 := dist_triangle x (yinf p) y₀
        refine eq_of_fderiv_eq_zero_of_hessian_pos (f := fun y => Finf (p, y))
          (B := Metric.ball y₀ (3 * r₂)) (convex_ball _ _)
          (fun y hy' => hFinfat p y (hDW (hmemball p y (hpar p hp) hy')))
          (fun y hy' v hv => ?_) (Metric.mem_ball.2 (by linarith))
          (Metric.mem_ball.2 (by linarith)) h0 (hcrit' p (hpar2 p hp))
        have h := hHinfpos p y (Metric.ball_subset_closedBall (hmemball p y (hpar p hp) hy')) v
        have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
        have : 0 < c * ‖v‖ ^ 2 := by positivity
        linarith
      limit_root_deriv_inv := fun p hp => by
        have h1 := hyclose p (hpar2 p hp)
        have hmem : (p, yinf p) ∈ Metric.ball u₀ s := hmemball p _ (hpar p hp) (by linarith)
        refine isInvertible_of_pos _ fun v hv => ?_
        have h := hHinfpos p (yinf p) (Metric.ball_subset_closedBall hmem) v
        rw [hHinf_eq _ _ (hDW hmem)] at h
        have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
        have : 0 < c * ‖v‖ ^ 2 := by positivity
        change 0 < Hinf (p, yinf p) v v
        linarith }
  obtain ⟨N, Phi, hPhiconv, hPhic, hspec, -⟩ := T.exists_root_cInf (F := Ψ)
    (fun k => (hΨc k).mono hDW) (fun K hK hKD => hΨconv K hK (hKD.trans hDW))
  refine ⟨2 * r₂, by positivity, Metric.ball z₀ ε, Metric.isOpen_ball,
    Metric.mem_ball_self hε0, Phi, fun K hK _ => Eventually.of_forall fun k z hz =>
      (hPhic k).contDiffAt (Metric.isOpen_ball.mem_nhds (hK hz)), hPhiconv, ?_⟩
  intro K hK _
  refine eventually_atTop.2 ⟨max N (max k₀ k₁), fun k hk z hz => ?_⟩
  have hkN : N ≤ k := (le_max_left _ _).trans hk
  have hk0 : k₀ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk1 : k₁ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hzb := hK hz
  have hzc : z ∈ closure (Metric.ball z₀ ε) := subset_closure hzb
  obtain ⟨hd, hroot, -⟩ := hspec k hkN z hzc
  have hyz := hyclose z (hpar2 z hzc)
  have hzd : dist z z₀ ≤ ε := hpar z hzc
  rw [← hF'eq k hk0]
  set f : E → ℝ := fun y => F' k (z, y) with hf
  have hB : ∀ y ∈ Metric.ball y₀ (2 * r₂), (z, y) ∈ Metric.ball u₀ s := fun y hy' =>
    hmemball z y hzd (by have := Metric.mem_ball.1 hy'; linarith)
  have hfat : ∀ y ∈ Metric.ball y₀ (2 * r₂), ContDiffAt ℝ 2 f y := fun y hy' =>
    (((hF'c k).contDiffAt (hW.mem_nhds (hDW (hB y hy')))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hHf : ∀ y ∈ Metric.ball y₀ (2 * r₂), ∀ v : E,
      c / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) y v v := fun y hy' v =>
    hHkpos k hk1 z y (Metric.ball_subset_closedBall (hB y hy')) v
  have hHf' : ∀ y ∈ Metric.ball y₀ (2 * r₂), ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) y v v := fun y hy' v hv => by
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have : 0 < c / 2 * ‖v‖ ^ 2 := by positivity
    linarith [hHf y hy' v]
  have hPhiB : Phi k z ∈ Metric.ball y₀ (2 * r₂) := by
    have h2 := dist_triangle (Phi k z) (yinf z) y₀
    rw [Metric.mem_ball]; linarith
  have hcritPhi : fderiv ℝ f (Phi k z) = 0 := hroot
  refine ⟨hPhiB, fun y hy' => ⟨fun hmin => ?_, fun he => ?_⟩⟩
  · have hc0 : fderiv ℝ f y = 0 :=
      (hmin.isLocalMin (Metric.isOpen_ball.mem_nhds hy')).fderiv_eq_zero
    exact eq_of_fderiv_eq_zero_of_hessian_pos (convex_ball _ _) hfat hHf' hy' hPhiB hc0
      hcritPhi
  · rw [he]
    refine isMinOn_iff.2 fun w hw => ?_
    set g : E → ℝ := fun y => f y - f (Phi k z) with hg
    have hgd : fderiv ℝ g = fderiv ℝ f := funext fun x => fderiv_sub_const _
    have h := taylor_lower_of_hessian (f := g) (k := 0) (convex_ball _ _)
      (fun y hy' => (hfat y hy').sub contDiffAt_const)
      (fun y hy' v => by rw [hgd, zero_mul]; nlinarith [hHf y hy' v, sq_nonneg ‖v‖])
      hPhiB hw (by simp [g]) (by rw [hgd]; exact hcritPhi)
    simp only [zero_div, zero_mul, g] at h
    linarith

end RicciFlow.Analysis.Manifold
