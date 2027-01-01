/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamSmooth
import RicciFlow.Analysis.Manifold.CenterOfMassParamSmoothCalculus

/-! # G1 from the smoothness of the squared coordinate distance

The only Riemannian input to G1 (`ParamCenterOfMassSmoothStatement`) is isolated in one child,
`CoordDistSqSmoothStatement`: near `q₀ = (s₀, x₀)` the squared slice distance
`coordDistSq Ω G s y p` is jointly `C^∞` in `(s, y, p)`, including the diagonal, and its
`y`-Hessian at `y = p` is `2 G (s, p)`.

From it the rest is Euclidean calculus, proved here.
* By continuity the `y`-Hessian is between `c ‖v‖²` and `M ‖v‖²` near `(s₀, x₀, x₀)`.
* The energy `½ ∑ wᵢ d(y, pᵢ)²` is then strictly convex on a small coordinate ball for weights
  near the simplex, and `d(y, p)² ≥ (c / 2) ‖y - p‖²` puts its minimiser inside the ball.
* `ParamCalculus.exists_smooth_argmin` (the implicit function theorem for the critical-point
  equation) gives the smooth minimiser map.

`paramCenterOfMassSmooth_of_distSq` combines this with `paramCenterOfMassSmooth_of_local`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- The squared length distance of the slice metric `G (s, ·)` on the slice of `Ω` over `s`. -/
def coordDistSq {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set (P × E))
    (G : P × E → E →L[ℝ] E →L[ℝ] ℝ) (s : P) (y p : E) : ℝ :=
  (coordEDist {x | (s, x) ∈ Ω} (fun x => G (s, x)) y p).toReal ^ 2

/-- **Child of G1: the squared distance is smooth near the diagonal.** For a `C^∞` family `G`
of coordinate metrics on an open `Ω ⊆ P × E` and `q₀ ∈ Ω`, there is `r > 0` such that
`(s, y, p) ↦ d_s(y, p)²` (the squared length distance of `G (s, ·)` on the slice of `Ω`) is
`C^∞` on `B(s₀, r) × B(x₀, r) × B(x₀, r)`, and for `s ∈ B(s₀, r)`, `p ∈ B(x₀, r)` the
`y`-Hessian of `d_s(·, p)²` at `p` is `2 G (s, p)`.

True: for small `r`, paths leaving a fixed small ball are longer than the distances in question,
so `d_s` is the distance of one complete metric agreeing with `G (s, ·)` near `x₀`, and
`d_s(y, p)² = |exp_{s,p}⁻¹ y|²_{G(s,p)}`. The exponential map of `G (s, ·)` depends smoothly on
`(s, p, v)` (smooth dependence of the geodesic ODE on parameters), and the inverse function
theorem makes `(s, p, y) ↦ exp_{s,p}⁻¹ y` smooth near the diagonal, uniformly for `s` near `s₀`.
Finally `exp_{s,p}⁻¹ y = (y - p) + O(|y - p|²)`, which gives the Hessian `2 G (s, p)`. -/
def CoordDistSqSmoothStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ⊆ Ω ∧
      ContDiffOn ℝ ∞ (fun z : P × E × E => coordDistSq Ω G z.1 z.2.1 z.2.2)
        (Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ×ˢ Metric.ball q₀.2 r) ∧
      ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r,
        fderiv ℝ (fderiv ℝ fun y => coordDistSq Ω G s y p) p = (2 : ℝ) • G (s, p)

section Lemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive definite bilinear form on a finite-dimensional space is `≥ c ‖v‖²`. -/
theorem exists_pos_lower_of_posDef [FiniteDimensional ℝ E] (L : E →L[ℝ] E →L[ℝ] ℝ)
    (hL : ∀ v : E, v ≠ 0 → 0 < L v v) : ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ^ 2 ≤ L v v := by
  by_cases h : ∃ v : E, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := h
    have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, hv₀]⟩
    have hcont : ContinuousOn (fun v : E => L v v) (Metric.sphere 0 1) :=
      (L.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
    obtain ⟨u, hu, humin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine ⟨L u u, hL u hu0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, hn.ne']
      have h1 := humin hmem
      simp only [Set.mem_ofPred_eq, map_smul, _root_.smul_apply, smul_eq_mul] at h1
      have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * L v v) = L v v / ‖v‖ ^ 2 := by field_simp
      rw [h2, le_div_iff₀ (by positivity)] at h1
      exact h1
  · simp only [not_exists, ne_eq, not_not] at h
    refine ⟨1, one_pos, fun v => ?_⟩
    simp [h v]

/-- The Hessian of a weighted finite sum. -/
theorem hessian_weighted_sum {ι : Type*} [Fintype ι] (K : ι → E → ℝ) (a : ι → ℝ) {y : E}
    (hK : ∀ᶠ y' in 𝓝 y, ∀ i, DifferentiableAt ℝ (K i) y')
    (hK2 : ∀ i, DifferentiableAt ℝ (fderiv ℝ (K i)) y) (v : E) :
    fderiv ℝ (fderiv ℝ fun y => ∑ i, a i * K i y) y v v =
      ∑ i, a i * fderiv ℝ (fderiv ℝ (K i)) y v v := by
  have hev : fderiv ℝ (fun y => ∑ i, a i * K i y) =ᶠ[𝓝 y]
      fun y' => ∑ i, a i • fderiv ℝ (K i) y' := by
    filter_upwards [hK] with y' hy'
    rw [fderiv_fun_sum (A := fun i y => a i * K i y) (fun i _ => (hy' i).const_mul (a i))]
    exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hy' i) (a i)
  rw [hev.fderiv_eq, fderiv_fun_sum (A := fun i y' => a i • fderiv ℝ (K i) y')
    (fun i _ => (hK2 i).const_smul (a i))]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_const_smul (hK2 i) (a i)]
  simp

/-- The Hessian in the second variable of a jointly smooth function is jointly smooth. -/
theorem hessian_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X → E → ℝ) {u₀ : X × E}
    (hK : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ (Function.uncurry K) u) :
    ContDiffAt ℝ ∞ (fun u : X × E => fderiv ℝ (fderiv ℝ (K u.1)) u.2) u₀ := by
  have h1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ (fun u : X × E => fderiv ℝ (K u.1) u.2) u := by
    filter_upwards [hK] with u hu
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (w : X × E) (y : E) => K w.1 y) (u, u.2) :=
      hu.comp (u, u.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv (f := fun (w : X × E) (y : E) => K w.1 y) (g := Prod.snd)
      (m := ∞) hf contDiffAt_snd (by simp)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (w : X × E) (y : E) =>
      fderiv ℝ (K w.1) y) (u₀, u₀.2) :=
    h1.self_of_nhds.comp (u₀, u₀.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := fun (w : X × E) (y : E) => fderiv ℝ (K w.1) y)
    (g := Prod.snd) (m := ∞) hf contDiffAt_snd (by simp)

end Lemmas

/-- **G1 on the small ball, from the child.** -/
theorem paramCenterLocal_of_distSq (hD : CoordDistSqSmoothStatement) :
    ParamCenterLocalStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG ι _ q₀ hq₀
  classical
  obtain ⟨r, hr, hsub, hDsm, hDhess⟩ := hD E P Ω hΩ G hG q₀ hq₀
  have hs₀ : q₀.1 ∈ Metric.ball q₀.1 r := Metric.mem_ball_self hr
  have hx₀ : q₀.2 ∈ Metric.ball q₀.2 r := Metric.mem_ball_self hr
  have hDat : ∀ s ∈ Metric.ball q₀.1 r, ∀ y ∈ Metric.ball q₀.2 r, ∀ p ∈ Metric.ball q₀.2 r,
      ContDiffAt ℝ ∞ (fun z : P × E × E => coordDistSq Ω G z.1 z.2.1 z.2.2) (s, y, p) :=
    fun s hs y hy p hp => hDsm.contDiffAt
      ((Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
        ⟨hs, hy, hp⟩)
  -- the squared distance as a function of `((s, p), y)`
  let K : P × E → E → ℝ := fun sp y => coordDistSq Ω G sp.1 y sp.2
  have hKat : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r, ∀ y ∈ Metric.ball q₀.2 r,
      ContDiffAt ℝ ∞ (Function.uncurry K) ((s, p), y) := fun s hs p hp y hy =>
    (hDat s hs y hy p hp).comp ((s, p), y)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hKy : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r, ∀ y ∈ Metric.ball q₀.2 r,
      ContDiffAt ℝ ∞ (fun y => coordDistSq Ω G s y p) y := fun s hs p hp y hy =>
    (hKat s hs p hp y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hD0 : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r, coordDistSq Ω G s p p = 0 := by
    intro s hs p hp
    have hmem : p ∈ {x | (s, x) ∈ Ω} := hsub ⟨hs, hp⟩
    simp [coordDistSq, coordEDist_self _ (fun x => G (s, x)) hmem]
  have hD1 : ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r,
      fderiv ℝ (fun y => coordDistSq Ω G s y p) p = 0 := by
    intro s hs p hp
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    change coordDistSq Ω G s p p ≤ coordDistSq Ω G s y p
    rw [hD0 s hs p hp]
    exact sq_nonneg _
  -- continuity of the Hessian at the diagonal point
  let H : (P × E) × E → E →L[ℝ] E →L[ℝ] ℝ := fun u => fderiv ℝ (fderiv ℝ (K u.1)) u.2
  let u₀ : (P × E) × E := ((q₀.1, q₀.2), q₀.2)
  have hHcont : ContinuousAt H u₀ := by
    refine (hessian_contDiffAt K ?_).continuousAt
    have hmem : (Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r) ×ˢ Metric.ball q₀.2 r ∈ 𝓝 u₀ :=
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball).mem_nhds
        ⟨⟨hs₀, hx₀⟩, hx₀⟩
    filter_upwards [hmem] with u hu using hKat u.1.1 hu.1.1 u.1.2 hu.1.2 u.2 hu.2
  have hHu₀ : H u₀ = (2 : ℝ) • G q₀ := hDhess q₀.1 hs₀ q₀.2 hx₀
  obtain ⟨c₁, hc₁, hc₁v⟩ := exists_pos_lower_of_posDef (G q₀) fun v hv => hG.2.2 q₀ hq₀ v hv
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 hHcont c₁ hc₁
  set M : ℝ := ‖H u₀‖ + c₁ with hM
  set δ₁ : ℝ := min δ r
  have hδ₁ : 0 < δ₁ := lt_min hδ hr
  have hδ₁r : δ₁ ≤ r := min_le_right _ _
  have hbr : Metric.ball q₀.2 δ₁ ⊆ Metric.ball q₀.2 r := Metric.ball_subset_ball hδ₁r
  have hbrs : Metric.ball q₀.1 δ₁ ⊆ Metric.ball q₀.1 r := Metric.ball_subset_ball hδ₁r
  have hbounds : ∀ s ∈ Metric.ball q₀.1 δ₁, ∀ p ∈ Metric.ball q₀.2 δ₁,
      ∀ y ∈ Metric.ball q₀.2 δ₁, ∀ v : E,
        c₁ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ fun y => coordDistSq Ω G s y p) y v v ∧
        fderiv ℝ (fderiv ℝ fun y => coordDistSq Ω G s y p) y v v ≤ M * ‖v‖ ^ 2 := by
    intro s hs p hp y hy v
    have hd : dist ((s, p), y) u₀ < δ := by
      simp only [u₀, Prod.dist_eq]
      rw [Metric.mem_ball] at hs hp hy
      exact max_lt (max_lt (hs.trans_le (min_le_left _ _)) (hp.trans_le (min_le_left _ _)))
        (hy.trans_le (min_le_left _ _))
    have hdH : ‖H ((s, p), y) - H u₀‖ < c₁ := by
      rw [← dist_eq_norm]; exact hδH hd
    set A : E →L[ℝ] E →L[ℝ] ℝ := H ((s, p), y)
    change c₁ * ‖v‖ ^ 2 ≤ A v v ∧ A v v ≤ M * ‖v‖ ^ 2
    have hsplit : A v v = H u₀ v v + (A - H u₀) v v := by simp
    have hdiff : |(A - H u₀) v v| ≤ ‖A - H u₀‖ * ‖v‖ * ‖v‖ := by
      have := (A - H u₀).le_opNorm₂ v v
      rwa [Real.norm_eq_abs] at this
    have hdiff' : ‖A - H u₀‖ * ‖v‖ * ‖v‖ ≤ c₁ * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hdH.le (sq_nonneg _)
    have h0 : H u₀ v v = 2 * G q₀ v v := by rw [hHu₀]; simp
    have hG0 := hc₁v v
    have habs := abs_le.1 (hdiff.trans hdiff')
    have hup : A v v ≤ ‖A‖ * ‖v‖ * ‖v‖ := by
      have := A.le_opNorm₂ v v
      exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
    have hAn : ‖A‖ ≤ ‖H u₀‖ + ‖A - H u₀‖ := norm_le_norm_add_norm_sub' A (H u₀)
    refine ⟨by linarith [habs.1], ?_⟩
    calc A v v ≤ ‖A‖ * ‖v‖ * ‖v‖ := hup
      _ ≤ M * ‖v‖ ^ 2 := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (sq_nonneg _)
  have htaylor : ∀ s ∈ Metric.ball q₀.1 δ₁, ∀ p ∈ Metric.ball q₀.2 δ₁,
      ∀ y ∈ Metric.ball q₀.2 δ₁, c₁ / 2 * ‖y - p‖ ^ 2 ≤ coordDistSq Ω G s y p := by
    intro s hs p hp y hy
    exact ParamCalculus.taylor_lower_of_hessian (f := fun y => coordDistSq Ω G s y p)
      (convex_ball _ _)
      (fun y' hy' => (hKy s (hbrs hs) p (hbr hp) y' (hbr hy')).of_le (by simp))
      (fun y' hy' v => (hbounds s hs p hp y' hy' v).1) hp hy (hD0 s (hbrs hs) p (hbr hp))
      (hD1 s (hbrs hs) p (hbr hp))
  -- the radii
  set R : ℝ := δ₁ / 2 with hR_def
  have hR : 0 < R := by positivity
  set ε : ℝ := c₁ * R ^ 2 / 16 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ₂, hδ₂, hδ₂D⟩ := Metric.continuousAt_iff.1
    (hDat q₀.1 hs₀ q₀.2 hx₀ q₀.2 hx₀).continuousAt ε hε
  set ρ : ℝ := min δ₂ (R / 2)
  have hρ : 0 < ρ := lt_min hδ₂ (by positivity)
  have hρR2 : ρ ≤ R / 2 := min_le_right _ _
  have hρR : ρ ≤ R := hρR2.trans (by linarith)
  have hRδ : R < δ₁ := by rw [hR_def]; linarith
  have hρδ : ρ ≤ δ₁ := hρR.trans hRδ.le
  have hsmall : ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ,
      coordDistSq Ω G s q₀.2 p < ε := by
    intro s hs p hp
    have hd : dist (s, q₀.2, p) (q₀.1, q₀.2, q₀.2) < δ₂ := by
      simp only [Prod.dist_eq, dist_self]
      rw [Metric.mem_ball] at hs hp
      exact max_lt (hs.trans_le (min_le_left _ _))
        (max_lt hδ₂ (hp.trans_le (min_le_left _ _)))
    have h := hδ₂D hd
    simp only [hD0 q₀.1 hs₀ q₀.2 hx₀, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hcb : Metric.closedBall q₀.2 R ⊆ Metric.ball q₀.2 δ₁ := Metric.closedBall_subset_ball hRδ
  have hρb : Metric.ball q₀.2 ρ ⊆ Metric.ball q₀.2 δ₁ := Metric.ball_subset_ball hρδ
  have hρbs : Metric.ball q₀.1 ρ ⊆ Metric.ball q₀.1 δ₁ := Metric.ball_subset_ball hρδ
  -- the energy family
  let F : P × (ι → E) × (ι → ℝ) → E → ℝ := fun z =>
    coordCenterEnergy {x | (z.1, x) ∈ Ω} (fun x => G (z.1, x)) z.2.2 z.2.1
  have hFeq : ∀ z : P × (ι → E) × (ι → ℝ), F z =
      fun y => ∑ i, z.2.2 i / 2 * coordDistSq Ω G z.1 y (z.2.1 i) := by
    intro z
    funext y
    simp only [F, coordCenterEnergy, finsum_eq_sum_of_fintype, Finset.mul_sum, coordDistSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  let N : Set (P × (ι → E) × (ι → ℝ)) :=
    {z | z.1 ∈ Metric.ball q₀.1 ρ} ∩ ({z | ∀ i, z.2.1 i ∈ Metric.ball q₀.2 ρ} ∩
      {z | M * ∑ i, max (-z.2.2 i) 0 < c₁ * ∑ i, max (z.2.2 i) 0})
  have hNopen : IsOpen N := by
    refine (Metric.isOpen_ball.preimage continuous_fst).inter (IsOpen.inter ?_ ?_)
    · have : {z : P × (ι → E) × (ι → ℝ) | ∀ i, z.2.1 i ∈ Metric.ball q₀.2 ρ} =
          ⋂ i, (fun z : P × (ι → E) × (ι → ℝ) => z.2.1 i) ⁻¹' Metric.ball q₀.2 ρ := by
        ext z; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  let S : Set (P × (ι → E) × (ι → ℝ)) :=
    {z | z.1 ∈ Metric.ball q₀.1 ρ ∧ (∀ i, z.2.1 i ∈ Metric.ball q₀.2 ρ) ∧
      (∀ i, 0 ≤ z.2.2 i) ∧ ∑ i, z.2.2 i = 1}
  have hSN : S ⊆ N := by
    rintro z ⟨hs, hp, hw, hw1⟩
    refine ⟨hs, hp, ?_⟩
    have h1 : ∑ i, max (z.2.2 i) 0 = 1 := by
      rw [← hw1]; exact Finset.sum_congr rfl fun i _ => max_eq_left (hw i)
    have h2 : ∑ i, max (-z.2.2 i) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hw i])
    change M * ∑ i, max (-z.2.2 i) 0 < c₁ * ∑ i, max (z.2.2 i) 0
    rw [h1, h2]; simpa using hc₁
  have hF : ContDiffOn ℝ ∞ (fun u : (P × (ι → E) × (ι → ℝ)) × E => F u.1 u.2)
      (N ×ˢ Metric.ball q₀.2 R) := by
    rintro u ⟨⟨hs, hp, -⟩, hy⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have : (fun u : (P × (ι → E) × (ι → ℝ)) × E => F u.1 u.2) =
        fun u => ∑ i, u.1.2.2 i / 2 * coordDistSq Ω G u.1.1 u.2 (u.1.2.1 i) := by
      funext u; rw [hFeq u.1]
    rw [this]
    refine ContDiffAt.sum fun i _ => ContDiffAt.mul (by fun_prop) ?_
    have hy' : u.2 ∈ Metric.ball q₀.2 r :=
      hbr (Metric.ball_subset_ball hRδ.le hy)
    exact (hDat u.1.1 (hbrs (hρbs hs)) u.2 hy' (u.1.2.1 i) (hbr (hρb (hp i)))).comp
      (f := fun u : (P × (ι → E) × (ι → ℝ)) × E => (u.1.1, u.2, u.1.2.1 i)) u (by fun_prop)
  have hH : ∀ z ∈ N, ∀ y ∈ Metric.ball q₀.2 R, ∀ v : E, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (F z)) y v v := by
    rintro z ⟨hs, hp, hw⟩ y hy v hv
    have hyδ : y ∈ Metric.ball q₀.2 δ₁ := Metric.ball_subset_ball hRδ.le hy
    have hev : ∀ᶠ y' in 𝓝 y, ∀ i,
        DifferentiableAt ℝ (fun y => coordDistSq Ω G z.1 y (z.2.1 i)) y' := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyδ] with y' hy' i
      exact (hKy z.1 (hbrs (hρbs hs)) (z.2.1 i) (hbr (hρb (hp i))) y' (hbr hy')).differentiableAt
        (by simp)
    have hev2 : ∀ i,
        DifferentiableAt ℝ (fderiv ℝ fun y => coordDistSq Ω G z.1 y (z.2.1 i)) y := fun i =>
      ((hKy z.1 (hbrs (hρbs hs)) (z.2.1 i) (hbr (hρb (hp i))) y (hbr hyδ)).fderiv_right
        (m := 1) (by simp)).differentiableAt (by simp)
    have hhs := hessian_weighted_sum (fun i y => coordDistSq Ω G z.1 y (z.2.1 i))
      (fun i => z.2.2 i / 2) hev hev2 v
    beta_reduce at hhs
    rw [hFeq z, hhs]
    have hterm : ∀ i, (c₁ * max (z.2.2 i) 0 - M * max (-z.2.2 i) 0) / 2 * ‖v‖ ^ 2 ≤
        z.2.2 i / 2 *
          fderiv ℝ (fderiv ℝ fun y => coordDistSq Ω G z.1 y (z.2.1 i)) y v v := by
      intro i
      obtain ⟨hlo, hhi⟩ := hbounds z.1 (hρbs hs) (z.2.1 i) (hρb (hp i)) y hyδ v
      rcases le_or_gt 0 (z.2.2 i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_right h.le, max_eq_left (by linarith)]; nlinarith
    have hvpos : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
    have hw' : 0 < c₁ * ∑ i, max (z.2.2 i) 0 - M * ∑ i, max (-z.2.2 i) 0 := by
      have : M * ∑ i, max (-z.2.2 i) 0 < c₁ * ∑ i, max (z.2.2 i) 0 := hw
      linarith
    calc (0 : ℝ) < (c₁ * ∑ i, max (z.2.2 i) 0 - M * ∑ i, max (-z.2.2 i) 0) / 2 * ‖v‖ ^ 2 :=
          mul_pos (div_pos hw' two_pos) hvpos
      _ = ∑ i, (c₁ * max (z.2.2 i) 0 - M * max (-z.2.2 i) 0) / 2 * ‖v‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hex : ∀ z ∈ S, ∃ y ∈ Metric.ball q₀.2 R, IsMinOn (F z) (Metric.ball q₀.2 R) y := by
    rintro ⟨s, p, w⟩ ⟨hs, hp, hw, hw1⟩
    have hFz : F (s, p, w) = fun y => ∑ i, w i / 2 * coordDistSq Ω G s y (p i) :=
      hFeq (s, p, w)
    have hcont : ContinuousOn (F (s, p, w)) (Metric.closedBall q₀.2 R) := by
      intro y hy
      rw [hFz]
      have hsum : ContDiffAt ℝ ∞ (fun y => ∑ i, w i / 2 * coordDistSq Ω G s y (p i)) y :=
        ContDiffAt.sum fun i _ => (contDiffAt_const (c := w i / 2)).mul
          (hKy s (hbrs (hρbs hs)) (p i) (hbr (hρb (hp i))) y (hbr (hcb hy)))
      exact hsum.continuousAt.continuousWithinAt
    obtain ⟨y, hyc, hymin⟩ := (isCompact_closedBall q₀.2 R).exists_isMinOn
      ⟨q₀.2, Metric.mem_closedBall_self hR.le⟩ hcont
    refine ⟨y, ?_, hymin.of_subset Metric.ball_subset_closedBall⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hyc
    by_contra hyR0
    have hyR : R ≤ dist y q₀.2 := not_lt.1 hyR0
    have hlow : c₁ * R ^ 2 / 16 ≤ F (s, p, w) y := by
      rw [hFz]
      calc c₁ * R ^ 2 / 16 = ∑ i, w i / 2 * (c₁ / 2 * (R / 2) ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hw1]; ring
        _ ≤ ∑ i, w i / 2 * coordDistSq Ω G s y (p i) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hw i])
          have hpi := hp i
          rw [Metric.mem_ball] at hpi
          have htri := dist_triangle y (p i) q₀.2
          have hR2 : R / 2 ≤ ‖y - p i‖ := by rw [← dist_eq_norm]; linarith
          have := htaylor s (hρbs hs) (p i) (hρb (hp i)) y (hcb (Metric.mem_closedBall.2 hyc))
          have hsq : (R / 2) ^ 2 ≤ ‖y - p i‖ ^ 2 := pow_le_pow_left₀ (by positivity) hR2 2
          nlinarith
    have hup : F (s, p, w) q₀.2 ≤ ε / 2 := by
      rw [hFz]
      calc ∑ i, w i / 2 * coordDistSq Ω G s q₀.2 (p i) ≤ ∑ i, w i / 2 * ε :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hsmall s hs (p i) (hp i)).le (by linarith [hw i])
        _ = ε / 2 := by rw [← Finset.sum_mul, ← Finset.sum_div, hw1]; ring
    have hle : F (s, p, w) y ≤ F (s, p, w) q₀.2 := hymin (Metric.mem_closedBall_self hR.le)
    have : 0 < c₁ * R ^ 2 := by positivity
    linarith [hε_def]
  obtain ⟨cm, hcm⟩ := ParamCalculus.exists_smooth_argmin F hNopen Metric.isOpen_ball
    (convex_ball _ _) hF hH hSN hex
  have hRr : R ≤ r := hRδ.le.trans hδ₁r
  refine ⟨ρ, R, hρ, hρR, (Set.prod_mono (Metric.ball_subset_ball hRr)
    (Metric.ball_subset_ball hRr)).trans hsub, cm, fun s hs p hp w hw hw1 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcm (s, p, w) ⟨hs, hp, hw, hw1⟩
  exact ⟨⟨h1, h2⟩, h3⟩

/-- **G1 (`ParamCenterOfMassSmoothStatement`) over its one child `CoordDistSqSmoothStatement`.** -/
theorem paramCenterOfMassSmooth_of_distSq (hD : CoordDistSqSmoothStatement) :
    ParamCenterOfMassSmoothStatement :=
  paramCenterOfMassSmooth_of_local (paramCenterLocal_of_distSq hD)

end RicciFlow.Analysis.Manifold
