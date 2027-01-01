/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftChildren

/-! # Smooth paths in a component of a regular level

Proof of the frozen generic child `RegularLevelSmoothPathStatement`
(`CentredLimitFiberLiftChildren.lean`): on a manifold modelled on `ℝᵈ`, two points of one
connected component of a level set `{f = 0}` of a smooth family `f : Fin k → N → ℝ`, submersive
along the level, are joined by a curve `γ : ℝ → N`, smooth on all of `ℝ`, inside the level.

Route.

* `levelPath_local_euclidean`: in a normed space, if `g` is smooth near `e` with onto
  differential, then every nearby point of the level `{g = g e}` is joined to `e` by a smooth
  curve inside the level which is constant near `0` and near `1`. The map
  `Φ y = (g y, P y - P e)`, with `P` a continuous projection onto `ker Dg(e)`, is a local
  diffeomorphism (inverse function theorem, restricted to the open set where `DΦ` is
  invertible); the curve is `Φ⁻¹ (g e, ρ(t) • P(y - e))` with `ρ` a smooth step, flat near
  `0` and `1`.
* `levelPath_local_manifold`: the same in a chart of `N`, via `mfderiv = fderiv` in charts.
* `LevelFlatPath` (smooth curve in the level, constant near `0` and `1`) is symmetric
  (reversal) and transitive (concatenation is smooth: near the joint it is constant).
* `IsPreconnected.induction₂` on the component closes `regularLevelSmoothPath`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

/-! ## The smooth step -/

theorem levelPath_step_eventually_zero :
    ∀ᶠ t in 𝓝 (0 : ℝ), Real.smoothTransition (3 * t - 1) = 0 := by
  filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem levelPath_step_eventually_one :
    ∀ᶠ t in 𝓝 (1 : ℝ), Real.smoothTransition (3 * t - 1) = 1 := by
  filter_upwards [eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-! ## The local statement in a normed space -/

/-- **Local smooth paths in a submersive level, in a normed space.** If `g` is smooth on an open
`O ∋ e` with onto derivative `L` at `e`, then every point `y` near `e` with `g y = g e` is joined
to `e` by a smooth curve inside `O ∩ {g = g e}`, constant near `0` and near `1`. -/
theorem levelPath_local_euclidean {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {O : Set E} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {e : E} (he : e ∈ O)
    {L : E →L[ℝ] F} (hL : HasFDerivAt g L e) (hsurj : ∀ v : F, ∃ w : E, L w = v) :
    ∀ᶠ y in 𝓝 e, g y = g e → ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ c 0 = e ∧ c 1 = y ∧
      (∀ t, c t ∈ O ∧ g (c t) = g e) ∧ c =ᶠ[𝓝 0] (fun _ => e) ∧
      c =ᶠ[𝓝 1] (fun _ => y) := by
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  have hker : ∀ k : L.ker, L (k : E) = 0 := fun k => k.2
  set Φ : E → F × L.ker := fun y => (g y, P y - P e) with hΦdef
  have hΦd : HasFDerivAt Φ (L.prod P) e := hL.prodMk (P.hasFDerivAt.sub_const (P e))
  have hinj : Function.Injective (L.prod P) := by
    intro u v huv
    have h1 : L u = L v := congrArg Prod.fst huv
    have h2 : P u = P v := congrArg Prod.snd huv
    have hk : L (u - v) = 0 := by rw [map_sub, h1, sub_self]
    have h3 : P (u - v) = ⟨u - v, hk⟩ := hP ⟨u - v, hk⟩
    rw [map_sub, h2, sub_self] at h3
    have h4 := congrArg Subtype.val h3
    simp only [ZeroMemClass.coe_zero] at h4
    exact sub_eq_zero.mp h4.symm
  have hsurjΦ : Function.Surjective (L.prod P) := by
    rintro ⟨a, k⟩
    obtain ⟨u, hu⟩ := hsurj a
    refine ⟨u - (P u : E) + (k : E), ?_⟩
    have hPk : P (k : E) = k := hP k
    have hPu : P (P u : E) = P u := hP (P u)
    simp [ContinuousLinearMap.prod_apply, hu, hker, hPk, hPu]
  let Ψ : E ≃L[ℝ] F × L.ker :=
    (LinearEquiv.ofBijective ((L.prod P : E →L[ℝ] F × L.ker) : E →ₗ[ℝ] F × L.ker)
      ⟨hinj, hsurjΦ⟩).toContinuousLinearEquiv
  have hΨ : (Ψ : E →L[ℝ] F × L.ker) = L.prod P := ContinuousLinearMap.ext fun u => rfl
  have hΦO : ContDiffOn ℝ ∞ Φ O := hg.prodMk ((P.contDiff.sub contDiff_const).contDiffOn)
  have hΦat : ∀ y ∈ O, ContDiffAt ℝ ∞ Φ y := fun y hy => hΦO.contDiffAt (hO.mem_nhds hy)
  have hΦe : HasFDerivAt Φ (Ψ : E →L[ℝ] F × L.ker) e := by rw [hΨ]; exact hΦd
  let h0 := (hΦat e he).toOpenPartialHomeomorph Φ hΦe (by simp)
  set V : Set E :=
    O ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] F × L.ker) → E →L[ℝ] F × L.ker) with hVdef
  have hV : IsOpen V :=
    (hΦO.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  have heV : e ∈ V := ⟨he, Ψ, by rw [hΨ, hΦd.fderiv]⟩
  let h := h0.restrOpen V hV
  have hcoe : (h : E → F × L.ker) = Φ := rfl
  have hsrc : ∀ x ∈ h.source, x ∈ V := fun x hx => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.2
  have heSrc : e ∈ h.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hΦat e he).mem_toOpenPartialHomeomorph_source hΦe (by simp), heV⟩
  have hsymm : ∀ b ∈ h.target, ContDiffAt ℝ ∞ h.symm b := by
    intro b hb
    obtain ⟨hxO, L', hL'⟩ := hsrc _ (h.map_target hb)
    refine h.contDiffAt_symm hb (f₀' := L') ?_ ?_
    · rw [hcoe, hL']; exact ((hΦat _ hxO).differentiableAt (by simp)).hasFDerivAt
    · rw [hcoe]; exact hΦat _ hxO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.open_target (Φ e) (h.map_source heSrc)
  have hev1 : ∀ᶠ y in 𝓝 e, y ∈ h.source := h.open_source.mem_nhds heSrc
  have hev2 : ∀ᶠ y in 𝓝 e, Φ y ∈ Metric.ball (Φ e) r :=
    (hΦat e he).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hev1, hev2] with y hy hyb hgy
  set v : L.ker := P y - P e with hvdef
  set b : ℝ → F × L.ker := fun t => (g e, Real.smoothTransition (3 * t - 1) • v) with hbdef
  have hρ0 : Real.smoothTransition (3 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hρ1 : Real.smoothTransition (3 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hΦe' : Φ e = b 0 := by simp only [hΦdef, hbdef, hρ0, zero_smul, sub_self]
  have hΦy : Φ y = b 1 := by simp only [hΦdef, hbdef, hρ1, one_smul, hgy, hvdef]
  have hbsub : ∀ t, b t - b 0 = ((0 : F), Real.smoothTransition (3 * t - 1) • v) := by
    intro t; simp only [hbdef, hρ0, zero_smul, Prod.mk_sub_mk, sub_self, sub_zero]
  have hnorm : ∀ t, ‖b t - b 0‖ = |Real.smoothTransition (3 * t - 1)| * ‖v‖ := by
    intro t
    rw [hbsub, Prod.norm_mk, norm_zero, norm_smul, Real.norm_eq_abs]
    exact max_eq_right (by positivity)
  have hv : ‖v‖ < r := by
    have h1 := hyb
    rw [Metric.mem_ball, dist_eq_norm, hΦy, hΦe', hnorm, hρ1, abs_one, one_mul] at h1
    exact h1
  have hbT : ∀ t, b t ∈ h.target := by
    intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hΦe', hnorm]
    have h0 : |Real.smoothTransition (3 * t - 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    calc |Real.smoothTransition (3 * t - 1)| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
      _ < r := by rw [one_mul]; exact hv
  have hb : ContDiff ℝ ∞ b := by
    have hρ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3 * t - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact contDiff_const.prodMk (hρ.smul contDiff_const)
  refine ⟨fun t => h.symm (b t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    exact (hsymm _ (hbT t)).comp t hb.contDiffAt
  · change h.symm (b 0) = e
    rw [← hΦe']
    exact h.left_inv heSrc
  · change h.symm (b 1) = y
    rw [← hΦy]
    exact h.left_inv hy
  · intro t
    refine ⟨(hsrc _ (h.map_target (hbT t))).1, ?_⟩
    have h1 := h.right_inv (hbT t)
    rw [hcoe] at h1
    exact congrArg Prod.fst h1
  · filter_upwards [levelPath_step_eventually_zero] with t ht
    have hbt : b t = b 0 := by simp only [hbdef, ht, hρ0]
    change h.symm (b t) = e
    rw [hbt, ← hΦe']
    exact h.left_inv heSrc
  · filter_upwards [levelPath_step_eventually_one] with t ht
    have hbt : b t = b 1 := by simp only [hbdef, ht, hρ1]
    change h.symm (b t) = y
    rw [hbt, ← hΦy]
    exact h.left_inv hy

/-! ## Flat smooth paths in a level of a manifold -/

/-- **A flat smooth path in the level.** `γ : ℝ → N` smooth, `γ 0 = x`, `γ 1 = y`, inside
`{f = 0}`, and constant near `0` and near `1` (so that concatenations stay smooth). -/
def LevelFlatPath (d : ℕ) {k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] (f : Fin k → N → ℝ) (x y : N) : Prop :=
  ∃ γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
    (∀ t a, f a (γ t) = 0) ∧ γ =ᶠ[𝓝 0] (fun _ => x) ∧ γ =ᶠ[𝓝 1] (fun _ => y)

section Relation

variable {d k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  {f : Fin k → N → ℝ}

theorem LevelFlatPath.symm {x y : N} (hxy : LevelFlatPath d f x y) : LevelFlatPath d f y x := by
  obtain ⟨γ, hs, h0, h1, hl, hf0, hf1⟩ := hxy
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 - t) := by
    apply ContDiff.contMDiff; fun_prop
  have t0 : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) :=
    (continuous_const.sub continuous_id).tendsto' 0 1 (by norm_num)
  have t1 : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 0) :=
    (continuous_const.sub continuous_id).tendsto' 1 0 (by norm_num)
  refine ⟨fun t => γ (1 - t), hs.comp hr, ?_, ?_, fun t a => hl _ a, t0.eventually hf1,
    t1.eventually hf0⟩
  · change γ (1 - 0) = y
    rw [sub_zero, h1]
  · change γ (1 - 1) = x
    rw [sub_self, h0]

theorem LevelFlatPath.trans {x y z : N} (hxy : LevelFlatPath d f x y)
    (hyz : LevelFlatPath d f y z) : LevelFlatPath d f x z := by
  obtain ⟨γ₁, hs1, h10, h11, hl1, hf10, hf11⟩ := hxy
  obtain ⟨γ₂, hs2, h20, h21, hl2, hf20, hf21⟩ := hyz
  set γ : ℝ → N := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) with hγdef
  have hA : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t) := by
    apply ContDiff.contMDiff; fun_prop
  have hB : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t - 1) := by
    apply ContDiff.contMDiff; fun_prop
  have cA : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  have cB : Continuous (fun t : ℝ => 2 * t - 1) := by fun_prop
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · refine ((hs1 _).comp t (hA t)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht] with s hs
      simp only [hγdef, ite_eq_left hs.le, Function.comp_apply]
    · subst ht
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun _ => y) contMDiffAt_const ?_
      have tA : Tendsto (fun t : ℝ => 2 * t) (𝓝 (1 / 2)) (𝓝 1) := cA.tendsto' _ _ (by norm_num)
      have tB : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 (1 / 2)) (𝓝 0) :=
        cB.tendsto' _ _ (by norm_num)
      filter_upwards [tA.eventually hf11, tB.eventually hf20] with s hs1 hs2
      by_cases hs : s ≤ 1 / 2
      · simp only [hγdef, ite_eq_left hs]; exact hs1
      · simp only [hγdef, ite_eq_right hs]; exact hs2
    · refine ((hs2 _).comp t (hB t)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp only [hγdef, ite_eq_right (not_le.mpr hs), Function.comp_apply]
  · change (if (0 : ℝ) ≤ 1 / 2 then γ₁ (2 * 0) else γ₂ (2 * 0 - 1)) = x
    rw [ite_eq_left (by norm_num), mul_zero, h10]
  · change (if (1 : ℝ) ≤ 1 / 2 then γ₁ (2 * 1) else γ₂ (2 * 1 - 1)) = z
    rw [ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h21]
  · intro t a
    by_cases ht : t ≤ 1 / 2
    · simp only [hγdef, ite_eq_left ht]; exact hl1 _ a
    · simp only [hγdef, ite_eq_right ht]; exact hl2 _ a
  · have t0 : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := cA.tendsto' _ _ (by norm_num)
    filter_upwards [t0.eventually hf10, eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)]
      with s hs hs'
    simp only [hγdef, ite_eq_left hs'.le]; exact hs
  · have t1 : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 1) (𝓝 1) := cB.tendsto' _ _ (by norm_num)
    filter_upwards [t1.eventually hf21, eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)]
      with s hs hs'
    simp only [hγdef, ite_eq_right (not_le.mpr hs')]; exact hs

end Relation

/-- **Local flat smooth paths in a submersive level of a manifold.** If `f` is smooth, `x` lies
in `{f = 0}` and `f` is submersive at `x`, then every point of `{f = 0}` near `x` is joined to
`x` by a `LevelFlatPath`. -/
theorem levelPath_local_manifold {d k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (f : Fin k → N → ℝ) (hf : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) (x : N)
    (hx : ∀ a, f a x = 0) (hsub : ScalarFamilySubmersiveAt (𝓡 d) f x) :
    ∀ᶠ y in 𝓝 x, (∀ a, f a y = 0) → LevelFlatPath d f x y := by
  set φ := extChartAt (𝓡 d) x with hφdef
  let g : EuclideanSpace ℝ (Fin d) → (Fin k → ℝ) := fun z a => f a (φ.symm z)
  have hO : IsOpen φ.target := isOpen_extChartAt_target x
  have hφs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm x
  have hgc : ∀ a, ContDiffOn ℝ ∞ (fun z => f a (φ.symm z)) φ.target := fun a =>
    contMDiffOn_iff_contDiffOn.mp ((hf a).comp_contMDiffOn hφs)
  have hg : ContDiffOn ℝ ∞ g φ.target := contDiffOn_pi.mpr hgc
  have he : φ x ∈ φ.target := mem_extChartAt_target x
  have hd : ∀ a, DifferentiableAt ℝ (fun z => f a (φ.symm z)) (φ x) := fun a =>
    ((hgc a).differentiableOn (by simp)).differentiableAt (hO.mem_nhds he)
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi (fun a => fderiv ℝ (fun z => f a (φ.symm z)) (φ x)) with hLdef
  have hL : HasFDerivAt g L (φ x) := hasFDerivAt_pi.mpr fun a => (hd a).hasFDerivAt
  have hmf : ∀ a (w : EuclideanSpace ℝ (Fin d)),
      mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f a) x w = fderiv ℝ (fun z => f a (φ.symm z)) (φ x) w := by
    intro a w
    have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (f a) x :=
      ((hf a).contMDiffAt).mdifferentiableAt (by simp)
    rw [hmd.mfderiv_abuse, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  have hsurj : ∀ v : Fin k → ℝ, ∃ w, L w = v := by
    intro v
    obtain ⟨w, hw⟩ := hsub v
    refine ⟨w, funext fun a => ?_⟩
    rw [hLdef]
    exact (hmf a w).symm.trans (hw a)
  have hloc := levelPath_local_euclidean hO hg he hL hsurj
  have hge : g (φ x) = 0 := by
    funext a
    simp only [g, hφdef, extChartAt_to_inv, hx a, Pi.zero_apply]
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 d) x).eventually hloc,
    extChartAt_source_mem_nhds (I := 𝓡 d) x] with y hy hys hfy
  have hgy : g (φ y) = g (φ x) := by
    rw [hge]
    funext a
    simp only [g, Pi.zero_apply]
    rw [φ.left_inv hys]
    exact hfy a
  obtain ⟨c, hc, hc0, hc1, hcO, hc0', hc1'⟩ := hy hgy
  refine ⟨fun t => φ.symm (c t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφs.comp_contMDiff (contMDiff_iff_contDiff.mpr hc) (fun t => (hcO t).1)
  · change φ.symm (c 0) = x
    rw [hc0, hφdef, extChartAt_to_inv]
  · change φ.symm (c 1) = y
    rw [hc1]
    exact φ.left_inv hys
  · intro t a
    have h1 := congrFun (hcO t).2 a
    rw [hge] at h1
    exact h1
  · filter_upwards [hc0'] with t ht
    rw [show c t = φ x from ht, hφdef, extChartAt_to_inv]
  · filter_upwards [hc1'] with t ht
    rw [show c t = φ y from ht]
    exact φ.left_inv hys

/-! ## The frozen statement -/

/-- **`RegularLevelSmoothPathStatement` holds.** Points of one connected component of a
submersive level `{f = 0}` are joined by a smooth curve `ℝ → N` inside the level. -/
theorem regularLevelSmoothPath : RegularLevelSmoothPathStatement.{u} := by
  intro d k N _ _ _ _ f hf hsub q q' hq'
  set S : Set N := {x | ∀ a, f a x = 0} with hSdef
  have hqS : q ∈ S := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hq'
    exact hq'
  have hsubS : connectedComponentIn S q ⊆ S := connectedComponentIn_subset _ _
  have key : LevelFlatPath d f q q' := by
    refine isPreconnected_connectedComponentIn.induction₂ (LevelFlatPath d f) ?_ ?_ ?_
      (mem_connectedComponentIn hqS) hq'
    · intro x hx
      have hxS := hsubS hx
      have hloc := levelPath_local_manifold f hf x hxS (hsub x hxS)
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds hloc, self_mem_nhdsWithin]
        with y hy hyC
      exact hy (hsubS hyC)
    · intro x y z _ _ _ h1 h2
      exact h1.trans h2
    · intro x y _ _ h
      exact h.symm
  obtain ⟨γ, hγ, h0, h1, hl, -, -⟩ := key
  exact ⟨γ, hγ, h0, h1, hl⟩

end RicciFlow.Bamler.Structure
