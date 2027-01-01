/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EuclideanParabolicInterior
import RicciFlow.Analysis.Parabolic.LocalCylinder.SliceMass

/-! # The Euclidean local maximum principle on a fixed cylinder

We prove `EuclideanMoserBoundStatement d` (from
`RicciFlow.Analysis.Heat.EuclideanParabolicInterior`) for every `d`, with no new child.

The route is not Moser iteration but the proved coordinate Bernstein gradient estimate
`coordinate_bernstein_gradient_bound` (valid for sign-changing solutions) and the proved
depth-maximum argument `depth_weighted_bound_of_local_gradient`, both in
`RicciFlow.Analysis.Parabolic.LocalCylinder`.

1. The depth-maximum argument needs a nonnegative differentiable function. We apply it to
   `v = √(u² + 1) ≥ |u|`, which is differentiable with `‖∇v‖ ≤ ‖∇u‖`, so the Bernstein
   gradient bound for `u` gives the gradient premise for `v` (`abs_slice_mass_bound`).
2. Since `p ≥ 1`, `v ≤ |u| + 1 ≤ |u|^p + 2`, so the slice `L^p` bound gives a slice
   `L¹` bound for `v` on any ball of the cylinder (`sqrt_sq_add_one_le_rpow_add_two`).
3. The estimate needs a radius at most `1`, so each point `x` of `B̄(x₀, r)` is the centre
   of a ball of radius `min 1 (R - r)` inside `B(x₀, R)`; the constant depends only on the
   data, by translation invariance of the ball volume.
4. For `d = 0` the space is a point and the slice bound alone bounds `u`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-- For `p ≥ 1`, `|z| ≤ |z|^p + 1`. -/
theorem abs_le_rpow_add_one {p : ℝ} (hp : 1 ≤ p) (z : ℝ) : |z| ≤ |z| ^ p + 1 := by
  rcases le_total |z| 1 with h | h
  · have := Real.rpow_nonneg (abs_nonneg z) p
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hp
    rw [Real.rpow_one] at this
    linarith

/-- For `p ≥ 1`, `√(z² + 1) ≤ |z|^p + 2`. -/
theorem sqrt_sq_add_one_le_rpow_add_two {p : ℝ} (hp : 1 ≤ p) (z : ℝ) :
    √(z ^ 2 + 1) ≤ |z| ^ p + 2 := by
  have h1 : √(z ^ 2 + 1) ≤ |z| + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg z, sq_abs z]
  linarith [abs_le_rpow_add_one hp z]

/-- `|z| ≤ √(z² + 1)`. -/
theorem abs_le_sqrt_sq_add_one (z : ℝ) : |z| ≤ √(z ^ 2 + 1) :=
  Real.abs_le_sqrt (by linarith)

/-- The gradient of `√(f² + 1)` is bounded by the gradient of `f`. -/
theorem norm_fderiv_sqrt_sq_add_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) :
    ‖fderiv ℝ (fun z => √(f z ^ 2 + 1)) y‖ ≤ ‖fderiv ℝ f y‖ := by
  have hpos : 0 < f y ^ 2 + 1 := by positivity
  have hs : 0 < √(f y ^ 2 + 1) := Real.sqrt_pos.2 hpos
  have hfs := abs_le_sqrt_sq_add_one (f y)
  have h := ((hf.hasFDerivAt.pow 2).add_const 1).sqrt hpos.ne'
  rw [h.fderiv, norm_smul, norm_smul]
  have key : ‖1 / (2 * √(f y ^ 2 + 1))‖ * ‖((2 • f y ^ (2 - 1)) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), nsmul_eq_mul,
      abs_mul]
    norm_num
    calc _ = |f y| / √(f y ^ 2 + 1) := by ring
      _ ≤ 1 := (div_le_one hs).2 hfs
  calc ‖1 / (2 * √(f y ^ 2 + 1))‖ * (‖((2 • f y ^ (2 - 1)) : ℝ)‖ * ‖fderiv ℝ f y‖)
      = (‖1 / (2 * √(f y ^ 2 + 1))‖ * ‖((2 • f y ^ (2 - 1)) : ℝ)‖) * ‖fderiv ℝ f y‖ := by
        ring
    _ ≤ 1 * ‖fderiv ℝ f y‖ := by gcongr
    _ = ‖fderiv ℝ f y‖ := one_mul _

section General

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [Fintype ι]
  [MeasurableSpace E] [BorelSpace E]

/-- **Local supremum bound for sign-changing solutions from a slice mass of `√(u² + 1)`.**
The depth-maximum argument is applied to `v = √(u² + 1)`, whose gradient premise is the
Bernstein gradient bound for `u`. -/
theorem abs_slice_mass_bound
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ E)
    {a b R ell K M₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hab : a < b)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hAdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j,
      DifferentiableAt ℝ (fun y => A t y i j) x)
    (hBdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, DifferentiableAt ℝ (drift t) x)
    (hcdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, DifferentiableAt ℝ (potential t) x)
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j, |A t x i j| ≤ K)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ‖drift t x‖ ≤ K)
    (hDA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j,
      ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ K)
    (hDB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ‖fderiv ℝ (drift t) x‖ ≤ K)
    (hDc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ‖fderiv ℝ (potential t) x‖ ≤ K)
    (hc : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, potential t x ≤ K)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e A drift u t x = potential t x * u t x)
    (hmass : ∀ t ∈ Icc a b,
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (√(u t x ^ 2 + 1)) ∂μ ≤ ENNReal.ofReal M₀) :
    ∀ δ > 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, δ ≤ parabolicDepth x₀ R a t x →
      |u t x| ≤ sliceMassCoefficient μ (bernsteinGradientConstant (Fintype.card ι) ell K) 1 *
        M₀ * δ⁻¹ ^ Module.finrank ℝ E := by
  let C₁ := bernsteinGradientConstant (Fintype.card ι) ell K
  have hC₁ : 1 ≤ C₁ := bernsteinGradientConstant_ge_one (Fintype.card ι) hell hK
  let v : ℝ → E → ℝ := fun t x => √(u t x ^ 2 + 1)
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
      DifferentiableAt ℝ (u t) x :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt
        (hU.mem_nhds (hball (ball_subset_closedBall hx)))).differentiableAt (by simp)
  have hg (x : E) (t r M : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
      (ha : a ≤ t - r ^ 2) (hb : t ≤ b) (hsub : closedBall x r ⊆ ball x₀ R)
      (hM : 0 ≤ M)
      (hbound : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |u s y| ≤ M) :
      ∀ y ∈ closedBall x (r / 2), r * ‖fderiv ℝ (u t) y‖ ≤ C₁ * M := by
    have htime : Icc (t - r ^ 2) t ⊆ Icc a b :=
      fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hsmall : ball x r ⊆ ball x₀ R := ball_subset_closedBall.trans hsub
    have hclosed : closedBall x r ⊆ U := hsub.trans (ball_subset_closedBall.trans hball)
    have hu' : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (t - r ^ 2) t ×ˢ U) :=
      hu.mono (prod_mono htime Subset.rfl)
    have heq' (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) (y : E) (hy : y ∈ ball x r) :
        cylinderOperator (t - r ^ 2) t e A drift u s y = potential s y * u s y := by
      have hut : DifferentiableWithinAt ℝ (fun v => u v y) (Icc a b) s :=
        (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun v hv => ⟨hv, hclosed (ball_subset_closedBall hy)⟩)).differentiableOn
            (by simp) s (htime hs)
      rw [cylinderOperator_time_restrict (by nlinarith [sq_pos_of_pos hr]) htime hs
        e A drift u y hut]
      exact heq s (htime hs) y (hsmall hy)
    have h := coordinate_bernstein_gradient_bound hr hr1 (by ring) hell hK hM x hU hclosed
      e A drift potential u hu'
      (fun s hs y hy => hAdiff s (htime hs) y (hsmall hy))
      (fun s hs y hy => hBdiff s (htime hs) y (hsmall hy))
      (fun s hs y hy => hcdiff s (htime hs) y (hsmall hy))
      (fun s hs y hy => hAsymm s (htime hs) y (hsmall hy))
      (fun s hs y hy => helliptic s (htime hs) y (hsmall hy))
      (fun s hs y hy => hA s (htime hs) y (hsmall hy))
      (fun s hs y hy => hB s (htime hs) y (hsmall hy))
      (fun s hs y hy => hDA s (htime hs) y (hsmall hy))
      (fun s hs y hy => hDB s (htime hs) y (hsmall hy))
      (fun s hs y hy => hDc s (htime hs) y (hsmall hy))
      (fun s hs y hy => hc s (htime hs) y (hsmall hy)) heq' hbound
    exact h t ⟨by nlinarith [sq_nonneg (r / 2)], le_rfl⟩
  have hgv (x : E) (t r M : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
      (ha : a ≤ t - r ^ 2) (hb : t ≤ b) (hsub : closedBall x r ⊆ ball x₀ R)
      (hM : 0 ≤ M)
      (hbound : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |v s y| ≤ M) :
      ∀ y ∈ closedBall x (r / 2), r * ‖fderiv ℝ (v t) y‖ ≤ C₁ * M := by
    intro y hy
    have hbu : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |u s y| ≤ M :=
      fun s hs y hy => (abs_le_sqrt_sq_add_one _).trans ((le_abs_self _).trans
        (hbound s hs y hy))
    have hyr : y ∈ closedBall x r := closedBall_subset_closedBall (by linarith) hy
    have htab : t ∈ Icc a b := ⟨by nlinarith [sq_nonneg r], hb⟩
    have hd := hdiff t htab y (hsub hyr)
    calc r * ‖fderiv ℝ (v t) y‖ ≤ r * ‖fderiv ℝ (u t) y‖ := by
          gcongr
          exact norm_fderiv_sqrt_sq_add_one_le hd
      _ ≤ C₁ * M := hg x t r M hr hr1 ha hb hsub hM hbu y hy
  have hvc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ closedBall x₀ R) :=
    (((hu.continuousOn.mono (prod_mono Subset.rfl hball)).pow 2).add
      continuousOn_const).sqrt
  have hvd (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
      DifferentiableAt ℝ (v t) x :=
    (((hdiff t ht x hx).pow 2).add_const 1).sqrt (show u t x ^ 2 + 1 ≠ 0 by positivity)
  have hweighted := depth_weighted_bound_of_local_gradient μ hn hR hR1 hab hC₁ one_pos hM₀
    x₀ v (fun _ _ => 1) hvc (fun _ _ _ _ => Real.sqrt_nonneg _) hvd
    (fun _ _ _ _ => le_rfl) (fun t ht => by simpa only [mul_one] using hmass t ht) hgv
  intro δ hδ t ht x hx hd
  exact (abs_le_sqrt_sq_add_one _).trans
    (bound_on_positive_depth_region hδ hd (Real.sqrt_nonneg _) (hweighted t ht x hx))

end General

/-- Spatial slices of a function smooth on `[a, b] × B(x₀, R)` are differentiable. -/
theorem differentiableAt_slice_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a b R : ℝ} {x₀ : E}
    (f : ℝ → E → F) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ ball x₀ R))
    (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
    DifferentiableAt ℝ (f t) x :=
  ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y hy => ⟨ht, hy⟩)).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

/-- **Moser's local maximum principle on a fixed Euclidean cylinder**
(`EuclideanMoserBoundStatement d`), proved for every `d` with no child. -/
theorem euclideanMoserBound (d : ℕ) : EuclideanMoserBoundStatement d := by
  intro a a₁ b R r ell K p M haa hab hrR hell hp
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · -- `d = 0`: the space is a point.
    let V := volume (ball (0 : EuclideanSpace ℝ (Fin 0)) R)
    refine ⟨max M 0 / V.toReal + 1, ?_⟩
    intro x₀ U A drift c u _ _ _ _ _ _ _ _ _ _ hM t ht x hx
    have : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      (Module.finrank_zero_iff (R := ℝ)).mp finrank_euclideanSpace_fin
    have hR0 : 0 < R := lt_of_le_of_lt (dist_nonneg.trans hx) hrR
    have hVpos : 0 < V := measure_ball_pos volume 0 hR0
    have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
    have hVr : 0 < V.toReal := ENNReal.toReal_pos hVpos.ne' hVtop
    have h := hM t ⟨haa.le.trans ht.1, ht.2⟩
    have hconst : (fun y => ENNReal.ofReal (|u t y| ^ p)) =
        fun _ => ENNReal.ofReal (|u t x| ^ p) :=
      funext fun y => by rw [Subsingleton.elim y x]
    rw [hconst, setLIntegral_const, Measure.addHaar_ball_center] at h
    change ENNReal.ofReal (|u t x| ^ p) * V ≤ ENNReal.ofReal M at h
    rw [← ENNReal.ofReal_toReal hVtop,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)] at h
    have h2 : |u t x| ^ p * V.toReal ≤ max M 0 :=
      (ENNReal.ofReal_le_ofReal_iff (le_max_right M 0)).1
        (h.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    have h3 : |u t x| ^ p ≤ max M 0 / V.toReal := (le_div_iff₀ hVr).2 h2
    linarith [abs_le_rpow_add_one hp (u t x)]
  · -- `d ≥ 1`: the slice-mass estimate on balls of radius `min 1 (R - r)`.
    have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hdpos
    let R' := min 1 (R - r)
    have hR' : 0 < R' := lt_min one_pos (sub_pos.mpr hrR)
    let δ := min R' (√(a₁ - a))
    have hδ : 0 < δ := lt_min hR' (Real.sqrt_pos.mpr (sub_pos.mpr haa))
    let K' := max K 0
    let V' := volume (ball (0 : EuclideanSpace ℝ (Fin d)) R')
    have hV'top : V' ≠ ⊤ :=
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (x := 0) (r := R')).ne
    let M₀ := max M 0 + 2 * V'.toReal
    have hV'0 : 0 ≤ 2 * V'.toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have hM₀ : 0 ≤ M₀ := add_nonneg (le_max_right _ _) hV'0
    refine ⟨sliceMassCoefficient (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (bernsteinGradientConstant (Fintype.card (Fin d)) ell K') 1 * M₀ *
        δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)), ?_⟩
    intro x₀ U A drift c u hU hball hu hAs hds hcs hsymm hell' hK heq hM t ht x hx
    have hsub : ball x R' ⊆ ball x₀ R :=
      ball_subset_ball' (by
        have := mem_closedBall.mp hx
        have : R' ≤ R - r := min_le_right _ _
        linarith)
    have hcsub : closedBall x R' ⊆ U :=
      (closedBall_subset_closedBall' (by
        have := mem_closedBall.mp hx
        have : R' ≤ R - r := min_le_right _ _
        linarith)).trans hball
    have hb0 (s : ℝ) (hs : s ∈ Icc a b) (y : EuclideanSpace ℝ (Fin d))
        (hy : y ∈ ball x R') :
        (∀ i l, |A s y i l| ≤ K') ∧ ‖drift s y‖ ≤ K' ∧ |c s y| ≤ K' := by
      have h := hK s hs y (hsub hy) 0 (by norm_num)
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact ⟨fun i l => (h.1 i l).trans (le_max_left _ _), h.2.1.trans (le_max_left _ _),
        h.2.2.trans (le_max_left _ _)⟩
    have hb1 (s : ℝ) (hs : s ∈ Icc a b) (y : EuclideanSpace ℝ (Fin d))
        (hy : y ∈ ball x R') :
        (∀ i l, ‖fderiv ℝ (fun z => A s z i l) y‖ ≤ K') ∧ ‖fderiv ℝ (drift s) y‖ ≤ K' ∧
          ‖fderiv ℝ (c s) y‖ ≤ K' := by
      have h := hK s hs y (hsub hy) 1 le_rfl
      simp only [norm_iteratedFDeriv_one] at h
      exact ⟨fun i l => (h.1 i l).trans (le_max_left _ _), h.2.1.trans (le_max_left _ _),
        h.2.2.trans (le_max_left _ _)⟩
    have hmass (s : ℝ) (hs : s ∈ Icc a b) :
        ∫⁻ y in ball x R', ENNReal.ofReal (√(u s y ^ 2 + 1)) ≤ ENNReal.ofReal M₀ := by
      calc ∫⁻ y in ball x R', ENNReal.ofReal (√(u s y ^ 2 + 1))
          ≤ ∫⁻ y in ball x R', (ENNReal.ofReal (|u s y| ^ p) + ENNReal.ofReal 2) :=
            lintegral_mono fun y => (ENNReal.ofReal_le_ofReal
              (sqrt_sq_add_one_le_rpow_add_two hp (u s y))).trans ENNReal.ofReal_add_le
        _ = (∫⁻ y in ball x R', ENNReal.ofReal (|u s y| ^ p)) +
            ENNReal.ofReal 2 * volume (ball x R') := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ ENNReal.ofReal M + ENNReal.ofReal 2 * V' := by
            rw [Measure.addHaar_ball_center]
            exact add_le_add ((lintegral_mono_set hsub).trans (hM s hs)) le_rfl
        _ ≤ ENNReal.ofReal M₀ := by
            rw [ENNReal.ofReal_add (le_max_right _ _) hV'0,
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hV'top]
            exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    have hbound := abs_slice_mass_bound volume hn hR' (min_le_left _ _) (haa.trans hab)
      hell (le_max_right K 0) hM₀ x hU hcsub (EuclideanSpace.basisFun (Fin d) ℝ) A drift c u
      hu
      (fun s hs y hy i j => differentiableAt_slice_of_contDiffOn (fun t y => A t y i j)
        (hAs i j) s hs y (hsub hy))
      (fun s hs y hy => differentiableAt_slice_of_contDiffOn drift hds s hs y (hsub hy))
      (fun s hs y hy => differentiableAt_slice_of_contDiffOn c hcs s hs y (hsub hy))
      (fun s hs y hy => hsymm s hs y (hsub hy))
      (fun s hs y hy => hell' s hs y (hsub hy))
      (fun s hs y hy => (hb0 s hs y hy).1)
      (fun s hs y hy => (hb0 s hs y hy).2.1)
      (fun s hs y hy => (hb1 s hs y hy).1)
      (fun s hs y hy => (hb1 s hs y hy).2.1)
      (fun s hs y hy => (hb1 s hs y hy).2.2)
      (fun s hs y hy => (le_abs_self _).trans (hb0 s hs y hy).2.2)
      (fun s hs y hy => heq s hs y (hsub hy)) hmass
    refine hbound δ hδ t ⟨haa.le.trans ht.1, ht.2⟩ x (mem_closedBall_self hR'.le) ?_
    unfold parabolicDepth
    rw [dist_self, sub_zero]
    exact min_le_min le_rfl (Real.sqrt_le_sqrt (by linarith [ht.1]))

/-- **The Euclidean parabolic interior estimate**, now with no child. -/
theorem euclideanParabolicInterior (d : ℕ) : EuclideanParabolicInteriorStatement d :=
  euclideanParabolicInterior_of_children (euclideanMoserBound d)

end RicciFlow.Analysis.Heat.ParabolicInterior
