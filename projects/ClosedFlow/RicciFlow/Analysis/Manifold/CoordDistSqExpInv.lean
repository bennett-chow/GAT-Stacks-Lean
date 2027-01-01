/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordDistSqReduction

/-! # The inverse exponential child from a family exponential map and minimising geodesics

`CoordDistSqExpInvStatement` is reduced here, by the inverse function theorem, to two children.
* `CoordFamilyExpStatement` (ODE): near `q₀ = (s₀, x₀)` there is a `C^∞` map
  `Exp (s, p, w)` with `Exp (s, p, 0) = p`, `∂_w Exp (s, p, ·) (0) = id`, and for each small
  `w` a `G (s, ·)`-geodesic `γ` on `[0, 1]` in the slice with `γ 0 = p`, `γ' 0 = w`,
  `γ 1 = Exp (s, p, w)`.
* `CoordGeodesicMinimizingStatement` (Riemannian): short geodesics from points near `x₀`
  realise the squared slice distance, `d_s(γ 1, p)² = G (s, p) (γ' 0) (γ' 0)`.

Geodesics are in coordinates, in Euler–Lagrange form (`IsCoordGeodesic`):
`d/dt (g (γ t) (γ' t) z) = ½ (∂_z g) (γ t) (γ' t) (γ' t)` for every `z`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-- `γ` (with velocity `γ'`) is a geodesic on `[0, 1]` of the coordinate metric `g` in `U`, in
Euler–Lagrange form: `γ t ∈ U`, `γ` has derivative `γ' t` and `γ'` has derivative `a` within
`[0, 1]`, and `∂_{γ'} g (γ', z) + g (a, z) = ½ (∂_z g) (γ', γ')` for every `z`, i.e.
`d/dt (g (γ t) (γ' t) z) = ½ (∂_z g) (γ t) (γ' t) (γ' t)`. -/
def IsCoordGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ γ' : ℝ → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∧ HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧
    ∃ a : E, HasDerivWithinAt γ' a (Icc 0 1) t ∧ ∀ z : E,
      fderiv ℝ g (γ t) (γ' t) (γ' t) z + g (γ t) a z =
        (1 / 2 : ℝ) * fderiv ℝ g (γ t) z (γ' t) (γ' t)

/-- **Child (ODE): the family exponential map.** For a `C^∞` family `G` of coordinate metrics on
an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there are `ρ > 0` and `Exp : P × E × E → E`, `C^∞` on
`B(s₀, ρ) × B(x₀, ρ) × B(0, ρ)`, with `Exp (s, p, 0) = p`, `∂_w Exp (s, p, ·) (0) = id`, and for
each `w ∈ B(0, ρ)` a `G (s, ·)`-geodesic `γ` on `[0, 1]` in the slice with `γ 0 = p`,
`γ' 0 = w` and `γ 1 = Exp (s, p, w)`.

True: the geodesic equation, solved for `γ''` with `G (s, x)⁻¹`, is a `C^∞` first-order system
in `(s, x, v)` with `s' = 0`; its local flow is `C^∞` in the initial data
(`RicciFlow.Analysis.ODE.flowSmoothDependenceFD`). Rescaling `w ↦ w / τ` and time `τ` gives
`Exp`, and `Exp (s, p, t w) = γ_w (t)` (uniqueness) gives
`∂_w Exp (s, p, ·) (0) w = γ_w' (0) = w`. -/
def CoordFamilyExpStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ∃ Exp : P × E × E → E,
      ContDiffOn ℝ ∞ Exp (Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ Metric.ball 0 ρ) ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ,
        Exp (s, p, 0) = p ∧ fderiv ℝ (fun w => Exp (s, p, w)) 0 = ContinuousLinearMap.id ℝ E ∧
        ∀ w ∈ Metric.ball (0 : E) ρ, ∃ γ γ' : ℝ → E,
          IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ' ∧
            γ 0 = p ∧ γ' 0 = w ∧ γ 1 = Exp (s, p, w)

/-- **Child (Riemannian): short geodesics minimise.** For a `C^∞` family `G` of coordinate
metrics on an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there is `ρ > 0` such that for `s ∈ B(s₀, ρ)`,
`p ∈ B(x₀, ρ)` and `‖w‖ < ρ`, every `G (s, ·)`-geodesic `γ` on `[0, 1]` in the slice with
`γ 0 = p` and `γ' 0 = w` has `d_s(γ 1, p)² = G (s, p) w w`.

True: the speed `G (γ) (γ', γ')` is constant along a geodesic, so `γ` has length
`|w|_{G(s,p)}` and stays near `x₀`; the slice distance is local (paths leaving a fixed small ball
are long); and a geodesic shorter than the injectivity radius, which is bounded below uniformly
for `(s, p)` near `q₀`, is minimising (Gauss lemma). -/
def CoordGeodesicMinimizingStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w : E, ‖w‖ < ρ →
        ∀ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G (s, x)) γ γ' →
          γ 0 = p → γ' 0 = w → coordDistSq Ω G s (γ 1) p = G (s, p) w w

/-- **`CoordDistSqExpInvStatement` from the two children**, by the inverse function theorem for
`(s, p, w) ↦ (s, p, Exp (s, p, w))`. -/
theorem coordDistSqExpInv_of_children (hb : CoordFamilyExpStatement)
    (ha : CoordGeodesicMinimizingStatement) : CoordDistSqExpInvStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  obtain ⟨ρa, hρa, hmin⟩ := ha E P Ω hΩ G hG q₀ hq₀
  obtain ⟨ρb, hρb, Exp, hExp, hExp0⟩ := hb E P Ω hΩ G hG q₀ hq₀
  set ρ := min ρa ρb with hρ_def
  have hρ : 0 < ρ := lt_min hρa hρb
  set S : Set (P × E × E) := Metric.ball q₀.1 ρ ×ˢ Metric.ball q₀.2 ρ ×ˢ Metric.ball 0 ρ
  have hSo : IsOpen S := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hSb : S ⊆ Metric.ball q₀.1 ρb ×ˢ Metric.ball q₀.2 ρb ×ˢ Metric.ball 0 ρb :=
    prod_mono (Metric.ball_subset_ball (min_le_right _ _))
      (prod_mono (Metric.ball_subset_ball (min_le_right _ _))
        (Metric.ball_subset_ball (min_le_right _ _)))
  let F : P × E × E → P × E × E := fun x => (x.1, x.2.1, Exp x)
  have hFc : ContDiffOn ℝ ∞ F S :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (hExp.mono hSb))
  have hFat : ∀ x ∈ S, ContDiffAt ℝ ∞ F x := fun x hx => hFc.contDiffAt (hSo.mem_nhds hx)
  set a : P × E × E := (q₀.1, q₀.2, 0)
  have haS : a ∈ S := ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  have hExpAt : ∀ x ∈ S, ContDiffAt ℝ ∞ Exp x := fun x hx =>
    (hExp.mono hSb).contDiffAt (hSo.mem_nhds hx)
  have hFd : ∀ x ∈ S, ∀ u : P × E × E, fderiv ℝ F x u = (u.1, u.2.1, fderiv ℝ Exp x u) := by
    intro x hx u
    have hE : HasFDerivAt Exp (fderiv ℝ Exp x) x :=
      ((hExpAt x hx).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt F ((ContinuousLinearMap.fst ℝ P (E × E)).prod
        (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ P (E × E))).prod
          (fderiv ℝ Exp x))) x :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk hE)
    rw [h.fderiv]
    rfl
  -- the `w`-partial derivative of `Exp`
  have hpartial : ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ c : E,
      fderiv ℝ Exp (s, p, 0) (0, 0, c) = c := by
    intro s hs p hp c
    have hx : (s, p, (0 : E)) ∈ S := ⟨hs, hp, Metric.mem_ball_self hρ⟩
    have hE : HasFDerivAt Exp (fderiv ℝ Exp (s, p, 0)) (s, p, 0) :=
      ((hExpAt _ hx).differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun w : E => (s, p, w))
        ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) 0 :=
      (hasFDerivAt_const s 0).prodMk ((hasFDerivAt_const p 0).prodMk (hasFDerivAt_id 0))
    have hc : HasFDerivAt (fun w => Exp (s, p, w)) _ 0 := hE.comp (0 : E) hi
    have hid := (hExp0 s (Metric.ball_subset_ball (min_le_right _ _) hs) p
      (Metric.ball_subset_ball (min_le_right _ _) hp)).2.1
    have h2 : fderiv ℝ (fun w => Exp (s, p, w)) 0 c = c := by rw [hid]; rfl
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
    rw [hpartial q₀.1 (Metric.mem_ball_self hρ) q₀.2 (Metric.mem_ball_self hρ),
      hpartial q₀.1 (Metric.mem_ball_self hρ) q₀.2 (Metric.mem_ball_self hρ)] at h4
    exact Prod.ext h1 (Prod.ext h2 h4)
  let L : (P × E × E) ≃L[ℝ] (P × E × E) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F a : (P × E × E) →ₗ[ℝ] (P × E × E))
      hinj).toContinuousLinearEquiv
  have hL : (L : (P × E × E) →L[ℝ] (P × E × E)) = fderiv ℝ F a := by
    exact ContinuousLinearMap.ext fun u => rfl
  have hFda : HasFDerivAt F (L : (P × E × E) →L[ℝ] (P × E × E)) a := by
    rw [hL]; exact ((hFat a haS).differentiableAt (by simp)).hasFDerivAt
  let e0 := (hFat a haS).toOpenPartialHomeomorph F hFda (by simp)
  set O : Set (P × E × E) :=
    S ∩ fderiv ℝ F ⁻¹' range ((↑) : ((P × E × E) ≃L[ℝ] (P × E × E)) → _ →L[ℝ] _)
  have hO : IsOpen O :=
    (hFc.continuousOn_fderiv_of_isOpen hSo (by simp)).isOpen_inter_preimage hSo
      ContinuousLinearEquiv.isOpen
  have haO : a ∈ O := ⟨haS, L, hL⟩
  let e := e0.restrOpen O hO
  have he : (e : P × E × E → P × E × E) = F := rfl
  have hsrc : ∀ x ∈ e.source, x ∈ O := fun x hx => by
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
      Exp (e.symm b) = b.2.2 := by
    intro b hb
    have h := e.right_inv hb
    rw [he] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2) h
    exact ⟨h1, h2, h3⟩
  have hFa : F a = (q₀.1, q₀.2, q₀.2) := by
    simp only [F, a, (hExp0 q₀.1 (Metric.mem_ball_self hρb) q₀.2 (Metric.mem_ball_self hρb)).1]
  have hFaT : (q₀.1, q₀.2, q₀.2) ∈ e.target := by rw [← hFa, ← he]; exact e.map_source haSrc
  obtain ⟨r₁, hr₁, hr₁T⟩ := Metric.isOpen_iff.1 e.open_target _ hFaT
  obtain ⟨r₂, hr₂, hr₂S⟩ := Metric.isOpen_iff.1 e.open_source _ haSrc
  obtain ⟨r₃, hr₃, hr₃Ω⟩ := Metric.isOpen_iff.1 hΩ _ hq₀
  set r := min (min r₁ r₂) (min r₃ ρ) with hr_def
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hρ)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hmemT : ∀ s ∈ Metric.ball q₀.1 r, ∀ y ∈ Metric.ball q₀.2 r, ∀ p ∈ Metric.ball q₀.2 r,
      (s, p, y) ∈ e.target := by
    intro s hs y hy p hp
    refine hr₁T ?_
    rw [Metric.mem_ball] at hs hy hp ⊢
    simp only [Prod.dist_eq]
    have : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    exact max_lt (hs.trans_le this) (max_lt (hp.trans_le this) (hy.trans_le this))
  have hmemS : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r,
      (s, p, (0 : E)) ∈ e.source := by
    intro s hs p hp
    refine hr₂S ?_
    rw [Metric.mem_ball] at hs hp ⊢
    simp only [Prod.dist_eq, a, dist_self]
    have : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    exact max_lt (hs.trans_le this) (max_lt (hp.trans_le this) hr₂)
  let V : P × E × E → E := fun z => (e.symm (z.1, z.2.2, z.2.1)).2.2
  have hVeq : ∀ s ∈ Metric.ball q₀.1 r, ∀ y ∈ Metric.ball q₀.2 r, ∀ p ∈ Metric.ball q₀.2 r,
      e.symm (s, p, y) = (s, p, V (s, y, p)) := by
    intro s hs y hy p hp
    obtain ⟨h1, h2, -⟩ := hcomp _ (hmemT s hs y hy p hp)
    exact Prod.ext h1 (Prod.ext h2 rfl)
  have hVat : ∀ s ∈ Metric.ball q₀.1 r, ∀ y ∈ Metric.ball q₀.2 r, ∀ p ∈ Metric.ball q₀.2 r,
      ContDiffAt ℝ ∞ V (s, y, p) := by
    intro s hs y hy p hp
    have h1 : ContDiffAt ℝ ∞ (fun z : P × E × E => (z.1, z.2.2, z.2.1)) (s, y, p) := by
      fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun z : P × E × E => e.symm (z.1, z.2.2, z.2.1)) (s, y, p) :=
      ContDiffAt.comp (g := e.symm) (f := fun z : P × E × E => (z.1, z.2.2, z.2.1)) (s, y, p)
        (hsymm _ (hmemT s hs y hy p hp)) h1
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.comp _ h2
  have hball : ∀ s ∈ Metric.ball q₀.1 r, s ∈ Metric.ball q₀.1 ρ := fun s hs =>
    Metric.ball_subset_ball hrρ hs
  have hballE : ∀ p ∈ Metric.ball q₀.2 r, p ∈ Metric.ball q₀.2 ρ := fun p hp =>
    Metric.ball_subset_ball hrρ hp
  have hρaρ : ρ ≤ ρa := min_le_left _ _
  have hρbρ : ρ ≤ ρb := min_le_right _ _
  have hV0 : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r, V (s, p, p) = 0 := by
    intro s hs p hp
    have hF : F (s, p, 0) = (s, p, p) := by
      simp only [F, (hExp0 s (Metric.ball_subset_ball hρbρ (hball s hs)) p
        (Metric.ball_subset_ball hρbρ (hballE p hp))).1]
    have h := e.left_inv (hmemS s hs p hp)
    rw [he, hF] at h
    change (e.symm (s, p, p)).2.2 = 0
    rw [h]
  refine ⟨r, hr, fun z hz => hr₃Ω ?_, V, fun z hz => (hVat z.1 hz.1 z.2.1 hz.2.1 z.2.2
    hz.2.2).contDiffWithinAt, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hz
    rw [Metric.mem_ball] at h1 h2 ⊢
    have : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
    simp only [Prod.dist_eq]
    exact max_lt (h1.trans_le this) (h2.trans_le this)
  · intro s hs y hy p hp
    have hT := hmemT s hs y hy p hp
    have hxO := hsrc _ (e.map_target hT)
    rw [hVeq s hs y hy p hp] at hxO
    have hw : V (s, y, p) ∈ Metric.ball (0 : E) ρ := hxO.1.2.2
    obtain ⟨γ, γ', hγ, h0, h0', h1⟩ := (hExp0 s (Metric.ball_subset_ball hρbρ (hball s hs)) p
      (Metric.ball_subset_ball hρbρ (hballE p hp))).2.2 _ (Metric.ball_subset_ball hρbρ hw)
    have hEy : Exp (s, p, V (s, y, p)) = y := by
      have := (hcomp _ hT).2.2
      rwa [hVeq s hs y hy p hp] at this
    rw [hEy] at h1
    have hwn : ‖V (s, y, p)‖ < ρa := by
      have := mem_ball_zero_iff.1 hw; linarith
    have := hmin s (Metric.ball_subset_ball hρaρ (hball s hs)) p
      (Metric.ball_subset_ball hρaρ (hballE p hp)) _ hwn γ γ' hγ h0 h0'
    rwa [h1] at this
  · intro s hs p hp
    refine ⟨hV0 s hs p hp, ?_⟩
    let W : E → E := fun y => V (s, y, p)
    have hWc : ContDiffAt ℝ ∞ W p :=
      ContDiffAt.comp (g := V) (f := fun y : E => (s, y, p)) p (hVat s hs p hp p hp)
        (by fun_prop)
    have hWd : DifferentiableAt ℝ W p := hWc.differentiableAt (by simp)
    have hx : (s, p, (0 : E)) ∈ S := ⟨hball s hs, hballE p hp, Metric.mem_ball_self hρ⟩
    have hEw : HasFDerivAt (fun w => Exp (s, p, w)) (fderiv ℝ (fun w => Exp (s, p, w)) 0) 0 :=
      (((hExpAt _ hx).comp (0 : E) (by fun_prop :
        ContDiffAt ℝ ∞ (fun w : E => (s, p, w)) 0)).differentiableAt (by simp)).hasFDerivAt
    rw [(hExp0 s (Metric.ball_subset_ball hρbρ (hball s hs)) p
      (Metric.ball_subset_ball hρbρ (hballE p hp))).2.1] at hEw
    have hWp : W p = 0 := hV0 s hs p hp
    rw [← hWp] at hEw
    have hc := hEw.comp p hWd.hasFDerivAt
    have hev : (fun w => Exp (s, p, w)) ∘ W =ᶠ[𝓝 p] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
      have := (hcomp _ (hmemT s hs y hy p hp)).2.2
      rw [hVeq s hs y hy p hp] at this
      exact this
    have hid : HasFDerivAt ((fun w => Exp (s, p, w)) ∘ W) (ContinuousLinearMap.id ℝ E) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq hev
    have := hc.unique hid
    simpa using this

/-- **`CoordDistSqSmoothStatement` (the child of G1) over its two leaf children**, the family
exponential map `CoordFamilyExpStatement` and minimising short geodesics
`CoordGeodesicMinimizingStatement`. -/
theorem coordDistSqSmooth_of_exp_of_minimizing (hb : CoordFamilyExpStatement)
    (ha : CoordGeodesicMinimizingStatement) : CoordDistSqSmoothStatement :=
  coordDistSqSmooth_of_expInv (coordDistSqExpInv_of_children hb ha)

end RicciFlow.Analysis.Manifold
