/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordNormalGaussExp

/-! # Normal coordinates and the Gauss lemma: `CoordNormalGaussStatement` holds

The proof of `CoordNormalGaussStatement` (`CoordGeodesicMin.lean`).
* `Exp (s, p, w) = pos α τ (s, p, w) 1` for the rescaled smooth local flow `α` of the geodesic
  field (`CoordNormalGaussFlow`, `CoordNormalGaussExp`).
* The inverse function theorem for `(s, p, w) ↦ (s, p, Exp (s, p, w))` at `(s₀, x₀, 0)` (the
  argument of `coordDistSqExpInv_of_children`, repeated here without its minimisation child)
  gives a local diffeomorphism `e`, with source and target containing balls of fixed radii.
  `V = (e.symm (s, p, ·)).2.2` on `O = {x | (s, p, x) ∈ e.target}`.
* The Gauss inequality: `G (s, p) (V x) (dV_x v) = G (s, x) (γ' 1, v)` (`gauss_exp`, with
  `d Exp ∘ dV = id`), then Cauchy–Schwarz and `|γ' 1|_{G(s,x)} = |V x|_{G(s,p)}`.
* The endpoint: uniqueness of geodesics (`geodesic_eq_pos`).
* The sphere bound: uniform coercivity of `G` near `q₀` and continuity of `Exp` at
  `(s₀, x₀, 0)`, with `δ` half the target radius and `ρ ≪ δ`.

`paramCenterOfMassSmooth` then closes `ParamCenterOfMassSmoothStatement` (G1) through the
proved reductions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

open CoordFamilyExp CoordNormalGauss in
/-- **`CoordNormalGaussStatement` holds**: normal coordinates `V = exp_{s,p}⁻¹` on a ball of
radius uniform near `q₀`, with the Gauss inequality, the endpoint identity and the sphere bound.
-/
theorem coordNormalGauss : CoordNormalGaussStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  set U := {z : P × E × E | (z.1, z.2.1) ∈ Ω} with hU_def
  have hUo : IsOpen U := hΩ.preimage (by fun_prop)
  set z₀ : P × E × E := (q₀.1, q₀.2, 0) with hz₀_def
  obtain ⟨r, hr, ε, hε, α, hα, hαs⟩ :=
    RicciFlow.Analysis.ODE.flowSmoothDependenceFD (P × E × E) (field G) U hUo
      (field_contDiffOn hΩ hG) z₀ hq₀
  have hα' : IsGeodFlow Ω G ((q₀.1, q₀.2, 0) : P × E × E) r ε α := hα
  set τ : ℝ := ε / 2 with hτ_def
  have hτ : 0 < τ := by positivity
  have hτε : 2 * τ ≤ ε := by rw [hτ_def]; linarith
  set S : Set (P × E × E) := {z | ιτ τ z ∈ Metric.ball z₀ r} with hS_def
  have hSo : IsOpen S := Metric.isOpen_ball.preimage (by
    change Continuous fun z : P × E × E => ιτ τ z
    simp only [ιτ]; fun_prop)
  have hExp : ContDiffOn ℝ ∞ (fun z => pos α τ z 1) S := exp_contDiffOn hαs hτ hτε
  let F : P × E × E → P × E × E := fun x => (x.1, x.2.1, pos α τ x 1)
  have hFc : ContDiffOn ℝ ∞ F S :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hExp)
  have hFat : ∀ x ∈ S, ContDiffAt ℝ ∞ F x := fun x hx => hFc.contDiffAt (hSo.mem_nhds hx)
  set a : P × E × E := (q₀.1, q₀.2, 0) with ha_def
  have haS : a ∈ S := by
    change ιτ τ a ∈ Metric.ball z₀ r
    have : ιτ τ a = z₀ := by simp [ιτ, a, z₀]
    rw [this]; exact Metric.mem_ball_self hr
  have hExpAt : ∀ x ∈ S, ContDiffAt ℝ ∞ (fun z => pos α τ z 1) x := fun x hx =>
    hExp.contDiffAt (hSo.mem_nhds hx)
  have hFd : ∀ x ∈ S, ∀ u : P × E × E,
      fderiv ℝ F x u = (u.1, u.2.1, fderiv ℝ (fun z => pos α τ z 1) x u) := by
    intro x hx u
    have hE : HasFDerivAt (fun z => pos α τ z 1) (fderiv ℝ (fun z => pos α τ z 1) x) x :=
      ((hExpAt x hx).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt F ((ContinuousLinearMap.fst ℝ P (E × E)).prod
        (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ P (E × E))).prod
          (fderiv ℝ (fun z => pos α τ z 1) x))) x :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk hE)
    rw [h.fderiv]
    rfl
  -- the `w`-partial derivative of `Exp` at `a`
  have hpartial : ∀ c : E, fderiv ℝ (fun z => pos α τ z 1) a (0, 0, c) = c := by
    intro c
    have hE : HasFDerivAt (fun z => pos α τ z 1) (fderiv ℝ (fun z => pos α τ z 1) a) a :=
      ((hExpAt a haS).differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun w : E => ((q₀.1, q₀.2, w) : P × E × E))
        ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) 0 :=
      (hasFDerivAt_const q₀.1 0).prodMk ((hasFDerivAt_const q₀.2 0).prodMk (hasFDerivAt_id 0))
    have hc : HasFDerivAt (fun w => pos α τ ((q₀.1, q₀.2, w) : P × E × E) 1) _ 0 :=
      HasFDerivAt.comp (g := fun z => pos α τ z 1) (0 : E) hE hi
    have hid := fderiv_exp_zero hΩ hG hα' hαs hε hτ hτε (s := q₀.1) (p := q₀.2) haS
    have h2 : fderiv ℝ (fun w => pos α τ ((q₀.1, q₀.2, w) : P × E × E) 1) 0 c = c := by
      rw [hid]; rfl
    rw [hc.fderiv] at h2
    simpa using h2
  have hinj : Function.Injective (fderiv ℝ F a) := by
    intro u v huv
    rw [hFd a haS, hFd a haS] at huv
    simp only [Prod.mk.injEq] at huv
    obtain ⟨h1, h2, h3⟩ := huv
    have hu : u = (u.1, u.2.1, 0) + (0, 0, u.2.2) := by simp
    have hv : v = (v.1, v.2.1, 0) + (0, 0, v.2.2) := by simp
    rw [hu, hv, map_add, map_add, h1, h2] at h3
    have h4 := add_left_cancel h3
    rw [hpartial, hpartial] at h4
    exact Prod.ext h1 (Prod.ext h2 h4)
  let L : (P × E × E) ≃L[ℝ] (P × E × E) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F a : (P × E × E) →ₗ[ℝ] (P × E × E))
      hinj).toContinuousLinearEquiv
  have hL : (L : (P × E × E) →L[ℝ] (P × E × E)) = fderiv ℝ F a :=
    ContinuousLinearMap.ext fun u => rfl
  have hFda : HasFDerivAt F (L : (P × E × E) →L[ℝ] (P × E × E)) a := by
    rw [hL]; exact ((hFat a haS).differentiableAt (by simp)).hasFDerivAt
  let e0 := (hFat a haS).toOpenPartialHomeomorph F hFda (by simp)
  set O' : Set (P × E × E) :=
    S ∩ fderiv ℝ F ⁻¹' range ((↑) : ((P × E × E) ≃L[ℝ] (P × E × E)) → _ →L[ℝ] _)
  have hO' : IsOpen O' :=
    (hFc.continuousOn_fderiv_of_isOpen hSo (by simp)).isOpen_inter_preimage hSo
      ContinuousLinearEquiv.isOpen
  have haO : a ∈ O' := ⟨haS, L, hL⟩
  let e := e0.restrOpen O' hO'
  have he : (e : P × E × E → P × E × E) = F := rfl
  have hsrc : ∀ x ∈ e.source, x ∈ O' := fun x hx => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.2
  have haSrc : a ∈ e.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hFat a haS).mem_toOpenPartialHomeomorph_source hFda (by simp), haO⟩
  have hsymm : ∀ b ∈ e.target, ContDiffAt ℝ ∞ e.symm b := by
    intro b hb
    obtain ⟨hxS, L', hL'⟩ := hsrc _ (e.map_target hb)
    refine e.contDiffAt_symm hb (f₀' := L') ?_ ?_
    · rw [he, hL']; exact ((hFat _ hxS).differentiableAt (by simp)).hasFDerivAt
    · rw [he]; exact hFat _ hxS
  have hcomp : ∀ b ∈ e.target, (e.symm b).1 = b.1 ∧ (e.symm b).2.1 = b.2.1 ∧
      pos α τ (e.symm b) 1 = b.2.2 := by
    intro b hb
    have h := e.right_inv hb
    rw [he] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2) h
    exact ⟨h1, h2, h3⟩
  have hExpa : pos α τ a 1 = q₀.2 := exp_zero hΩ hG hα' hε hτ hτε (s := q₀.1) (p := q₀.2) haS
  have hFa : F a = (q₀.1, q₀.2, q₀.2) := by simp only [F, a, hExpa]
  have hFaT : (q₀.1, q₀.2, q₀.2) ∈ e.target := by rw [← hFa, ← he]; exact e.map_source haSrc
  obtain ⟨r₁, hr₁, hr₁T⟩ := Metric.isOpen_iff.1 e.open_target _ hFaT
  obtain ⟨r₂, hr₂, hr₂S⟩ := Metric.isOpen_iff.1 e.open_source _ haSrc
  -- uniform coercivity of `G` near `q₀`
  obtain ⟨rc, hrc, c, hc, C, hcC, hcoer⟩ := exists_coercive_near (X := P × E)
    (hG.1.continuousOn.continuousAt (hΩ.mem_nhds hq₀)) (hG.2.2 q₀ hq₀)
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  -- continuity of `Exp` at `a`
  obtain ⟨η, hη, hηE⟩ := Metric.continuousAt_iff.1
    (hExp.continuousOn.continuousAt (hSo.mem_nhds haS)) (r₁ / 4) (by positivity)
  set δ : ℝ := r₁ / 2 with hδ_def
  set ρ : ℝ := min (min (r₁ / 4) r₂) (min rc (min η (η * c / C))) with hρ_def
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) hr₂) (lt_min hrc (lt_min hη (by positivity)))
  have hρ1 : ρ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρc : ρ ≤ rc := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρη' : ρ ≤ η * c / C :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCρ : C * ρ ^ 2 ≤ c * η ^ 2 := by
    calc C * ρ ^ 2 ≤ C * (η * c / C) ^ 2 := by gcongr
      _ = c * η ^ 2 * (c / C) := by field_simp
      _ ≤ c * η ^ 2 * 1 := by gcongr; exact div_le_one_of_le₀ hcC hC.le
      _ = c * η ^ 2 := mul_one _
  refine ⟨ρ, hρ, fun s hs p hp => ?_⟩
  rw [Metric.mem_ball] at hs hp
  have hsp : (s, p) ∈ Metric.ball q₀ rc := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (hs.trans_le hρc) (hp.trans_le hρc)
  have hmemT : ∀ x : E, dist x q₀.2 < r₁ → ((s, p, x) : P × E × E) ∈ e.target := by
    intro x hx
    refine hr₁T ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by linarith) (max_lt (by linarith) hx)
  have hmemS : ∀ u : E, ‖u‖ < r₂ → ((s, p, u) : P × E × E) ∈ e.source := by
    intro u hu
    refine hr₂S ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [a, dist_zero_right]
    exact max_lt (by linarith) (max_lt (by linarith) hu)
  set O : Set E := {x | ((s, p, x) : P × E × E) ∈ e.target} with hO_def
  have hOo : IsOpen O := e.open_target.preimage (by fun_prop)
  let V : E → E := fun x => (e.symm (s, p, x)).2.2
  have hVeq : ∀ x ∈ O, e.symm (s, p, x) = (s, p, V x) := fun x hx =>
    Prod.ext (hcomp _ hx).1 (Prod.ext (hcomp _ hx).2.1 rfl)
  have hEV : ∀ x ∈ O, pos α τ ((s, p, V x) : P × E × E) 1 = x := fun x hx => by
    have := (hcomp _ hx).2.2
    rwa [hVeq x hx] at this
  have hVS : ∀ x ∈ O, ((s, p, V x) : P × E × E) ∈ S := fun x hx => by
    have := (hsrc _ (e.map_target hx)).1
    rwa [hVeq x hx] at this
  have hVat : ∀ x ∈ O, ContDiffAt ℝ ∞ V x := by
    intro x hx
    have h2 : ContDiffAt ℝ ∞ (fun x : E => e.symm (s, p, x)) x :=
      ContDiffAt.comp (g := e.symm) (f := fun x : E => ((s, p, x) : P × E × E)) x
        (hsymm _ hx) (by fun_prop)
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.comp _ h2
  -- `V` inverts `Exp (s, p, ·)` on the source
  have hVinv : ∀ u : E, ‖u‖ < r₂ → V (pos α τ ((s, p, u) : P × E × E) 1) = u := by
    intro u hu
    have h := e.left_inv (hmemS u hu)
    change (e.symm (F (s, p, u))).2.2 = u
    rw [← he, h]
  have hpO : p ∈ O := hmemT p (by linarith)
  have hS0 : ((s, p, (0 : E)) : P × E × E) ∈ S := (hsrc _ (hmemS 0 (by simpa using hr₂))).1
  have hExp0 : pos α τ ((s, p, 0) : P × E × E) 1 = p :=
    exp_zero hΩ hG hα' hε hτ hτε (s := s) (p := p) hS0
  refine ⟨O, hOo, δ, by positivity, fun x hx => hmemT x ?_, V,
    fun x hx => ((hVat x hx).of_le (by simp)).contDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall] at hx
    calc dist x q₀.2 ≤ dist x p + dist p q₀.2 := dist_triangle _ _ _
      _ < r₁ := by linarith
  · have := hVinv 0 (by simpa using hr₂)
    rwa [hExp0] at this
  · -- the Gauss inequality
    intro x hx v
    set u := V x with hu_def
    obtain ⟨hmemx, hspeed, hgauss⟩ := gauss_exp hΩ hG hα hαs hε hτ hτε (hVS x hx)
    rw [hEV x hx] at hmemx hspeed hgauss
    have hEd : HasFDerivAt (fun w => pos α τ ((s, p, w) : P × E × E) 1)
        (fderiv ℝ (fun w => pos α τ ((s, p, w) : P × E × E) 1) u) u :=
      (((hExpAt _ (hVS x hx)).comp (g := fun z => pos α τ z 1) u (by fun_prop :
        ContDiffAt ℝ ∞ (fun w : E => ((s, p, w) : P × E × E)) u)).differentiableAt
          (by simp)).hasFDerivAt
    have hVd : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hVat x hx).differentiableAt (by simp)).hasFDerivAt
    have hchain := hEd.comp x hVd
    have hev : (fun w => pos α τ ((s, p, w) : P × E × E) 1) ∘ V =ᶠ[𝓝 x] id := by
      filter_upwards [hOo.mem_nhds hx] with y hy using hEV y hy
    have hid := hchain.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hev)
    have hv : fderiv ℝ (fun w => pos α τ ((s, p, w) : P × E × E) 1) u (fderiv ℝ V x v) = v := by
      have := congrArg (fun L : E →L[ℝ] E => L v) hid
      simpa using this
    rw [← hgauss (fderiv ℝ V x v), hv, ← hspeed]
    have hposx : ∀ y : E, 0 ≤ G (s, x) y y := fun y => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (hG.2.2 _ hmemx y hy).le
    exact abs_le_sqrt_mul_sqrt (G (s, x)) (hG.2.1 _ hmemx) hposx _ _
  · -- the endpoint
    intro w hw γ γ' hγ h0 h0'
    have hwS : ((s, p, w) : P × E × E) ∈ S := (hsrc _ (hmemS w (hw.trans_le hρ2))).1
    rw [geodesic_eq_pos hΩ hG hα hε hτ hτε hwS hγ h0 h0']
    exact hVinv w (hw.trans_le hρ2)
  · -- the sphere bound
    intro w hw z hz
    rw [Metric.mem_sphere] at hz
    have hzO : z ∈ O := hmemT z (by
      calc dist z q₀.2 ≤ dist z p + dist p q₀.2 := dist_triangle _ _ _
        _ < r₁ := by linarith)
    by_contra hlt
    push Not at hlt
    set u := V z with hu_def
    have h1 := (hcoer (s, p) hsp u).1
    have h2 := (hcoer (s, p) hsp w).2
    have hw2 : ‖w‖ ^ 2 ≤ ρ ^ 2 := by
      have := norm_nonneg w
      nlinarith
    have hu : ‖u‖ < η := by
      have hlt' : c * ‖u‖ ^ 2 < c * η ^ 2 := by nlinarith
      have := lt_of_mul_lt_mul_left hlt' hc.le
      nlinarith [norm_nonneg u]
    have hd : dist ((s, p, u) : P × E × E) a < η := by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [a, dist_zero_right]
      exact max_lt (by linarith) (max_lt (by linarith) hu)
    have h3 := hηE hd
    rw [hExpa, hEV z hzO] at h3
    have : dist z p < δ := by
      calc dist z p ≤ dist z q₀.2 + dist q₀.2 p := dist_triangle _ _ _
        _ < r₁ / 4 + r₁ / 4 := by rw [dist_comm q₀.2 p]; linarith
        _ = δ := by rw [hδ_def]; ring
    linarith

/-- **(G1) `ParamCenterOfMassSmoothStatement` holds**, by the proved reductions
`paramCenterOfMassSmooth_of_distSq`, `coordDistSqSmooth_of_children` and
`coordGeodesicMinimizing_of_children` over `coordNormalGauss`. -/
theorem paramCenterOfMassSmooth : ParamCenterOfMassSmoothStatement :=
  paramCenterOfMassSmooth_of_distSq
    (coordDistSqSmooth_of_children (coordGeodesicMinimizing_of_children coordNormalGauss))

end RicciFlow.Analysis.Manifold
