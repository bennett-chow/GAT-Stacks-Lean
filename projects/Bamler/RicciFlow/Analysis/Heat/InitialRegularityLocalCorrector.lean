/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple

/-!
# A first-order Taylor corrector in time

For the coordinate operator `L_t f = Σ A^{ij}(t) ∂_i ∂_j f + drift(t) · ∇f` and smooth initial
data `w₀`, the function `Φ(t, y) = w₀(y) + (t - t₀) (L_{t₀} w₀)(y)` is smooth, equals `w₀` at
`t₀`, and solves the equation up to an error `O(t - t₀)`:
`(∂_t - L_t) Φ = (L_{t₀} - L_t) w₀ - (t - t₀) L_t (L_{t₀} w₀)`.
The error is bounded by `C (t - t₀)` when the coefficients are bounded and Lipschitz in time.

## Main results

- `coordinateGenerator`: the operator `L_t` applied to a function.
- `timeCorrector`: the corrector `Φ`.
- `contDiffOn_coordinateGenerator`, `contDiffOn_timeCorrector`: smoothness.
- `cylinderOperator_timeCorrector`: the exact error formula.
- `exists_abs_cylinderOperator_timeCorrector_le`: the `O(t - t₀)` bound on a closed ball.
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

open RicciFlow.Analysis.Parabolic.LocalCylinder

variable {N : ℕ}

/-- The coordinate operator `Σ A^{ij} ∂_i ∂_j f + drift · ∇f` at `y`, with the standard basis. -/
def coordinateGenerator (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.basisFun (Fin N) ℝ i)
    (EuclideanSpace.basisFun (Fin N) ℝ j) + fderiv ℝ f y (drift y)

/-- The first-order Taylor corrector `Φ(t, y) = w₀(y) + (t - t₀) (L_{t₀} w₀)(y)`. -/
def timeCorrector (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t₀ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  w₀ y + (t - t₀) * coordinateGenerator (A t₀) (drift t₀) w₀ y

/-- The coordinate operator maps smooth functions to smooth functions on an open set. -/
theorem contDiffOn_coordinateGenerator {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {drift : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U) (hd : ContDiffOn ℝ ∞ drift U)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (coordinateGenerator A drift f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := h1.fderiv_of_isOpen hU (by simp)
  unfold coordinateGenerator
  refine ContDiffOn.add ?_ (h1.clm_apply hd)
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hA i j).mul ?_
  exact (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The corrector is jointly smooth. -/
theorem contDiffOn_timeCorrector {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₀ : ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A t₀ y i j) U) (hd : ContDiffOn ℝ ∞ (drift t₀) U)
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ ∞ w₀ U) :
    ContDiffOn ℝ ∞ (Function.uncurry (timeCorrector A drift t₀ w₀)) (univ ×ˢ U) := by
  have hg := contDiffOn_coordinateGenerator hU hA hd hw
  unfold timeCorrector
  refine (hw.comp contDiffOn_snd fun p hp => hp.2).add ?_
  exact ((contDiffOn_fst.sub contDiffOn_const)).mul (hg.comp contDiffOn_snd fun p hp => hp.2)

/-- The coordinate operator is linear in the coefficients. -/
theorem coordinateGenerator_sub (A A' : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift drift' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    coordinateGenerator A drift f y - coordinateGenerator A' drift' f y =
      coordinateGenerator (fun z => A z - A' z) (fun z => drift z - drift' z) f y := by
  unfold coordinateGenerator
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, map_sub]
  ring

/-- A pointwise bound for the coordinate operator in terms of coefficient bounds, the norm of the
first derivative and the coordinate second derivatives. -/
theorem abs_coordinateGenerator_le {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {drift : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)} {K S₁ S₂ : ℝ}
    (hK : 0 ≤ K) (hA : ∀ i j, |A y i j| ≤ K) (hd : ‖drift y‖ ≤ K)
    (h₁ : ‖fderiv ℝ f y‖ ≤ S₁)
    (h₂ : ∀ i j, |fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.basisFun (Fin N) ℝ i)
      (EuclideanSpace.basisFun (Fin N) ℝ j)| ≤ S₂) :
    |coordinateGenerator A drift f y| ≤ (N ^ 2 * S₂ + S₁) * K := by
  set e := EuclideanSpace.basisFun (Fin N) ℝ
  have hsec : ∀ i j, |A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)| ≤ K * S₂ := by
    intro i j
    rw [abs_mul]
    exact mul_le_mul (hA i j) (h₂ i j) (abs_nonneg _) hK
  have hfirst : |fderiv ℝ f y (drift y)| ≤ S₁ * K := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h₁ hd (norm_nonneg _) ((norm_nonneg _).trans h₁))
  have hsum : |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)| ≤ N ^ 2 * S₂ * K := by
    calc |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)|
        ≤ ∑ i, |∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, K * S₂ :=
          Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hsec i j)
      _ = N ^ 2 * S₂ * K := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold coordinateGenerator
  calc _ ≤ |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ f) y (e i) (e j)| +
        |fderiv ℝ f y (drift y)| := abs_add_le _ _
    _ ≤ N ^ 2 * S₂ * K + S₁ * K := add_le_add hsum hfirst
    _ = (N ^ 2 * S₂ + S₁) * K := by ring

/-- **The error of the corrector.** For `t ∈ [t₀, t₁]` and `y` in the open set where the data and
the coefficients at `t₀` are smooth, `(∂_t - L_t) Φ = (L_{t₀} - L_t) w₀ - (t - t₀) L_t (L_{t₀} w₀)`,
with the time derivative taken within `[t₀, t₁]`. -/
theorem cylinderOperator_timeCorrector {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A t₀ y i j) U) (hd : ContDiffOn ℝ ∞ (drift t₀) U)
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ ∞ w₀ U) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ U) :
    cylinderOperator t₀ t₁ (EuclideanSpace.basisFun (Fin N) ℝ) A drift
        (timeCorrector A drift t₀ w₀) t y =
      (coordinateGenerator (A t₀) (drift t₀) w₀ y - coordinateGenerator (A t) (drift t) w₀ y) -
        (t - t₀) * coordinateGenerator (A t) (drift t)
          (coordinateGenerator (A t₀) (drift t₀) w₀) y := by
  set a₁ := coordinateGenerator (A t₀) (drift t₀) w₀ with ha₁
  have hg := contDiffOn_coordinateGenerator hU hA hd hw
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ w₀ z ∧ DifferentiableAt ℝ a₁ z := fun z hz =>
    ⟨(hw.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp),
      (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)⟩
  have hfd : ∀ z ∈ U, fderiv ℝ (timeCorrector A drift t₀ w₀ t) z =
      fderiv ℝ w₀ z + (t - t₀) • fderiv ℝ a₁ z := by
    intro z hz
    have h := (hdiff z hz).1.hasFDerivAt.add ((hdiff z hz).2.hasFDerivAt.const_mul (t - t₀))
    exact h.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (timeCorrector A drift t₀ w₀ t)) y =
      fderiv ℝ (fderiv ℝ w₀) y + (t - t₀) • fderiv ℝ (fderiv ℝ a₁) y := by
    have hev : fderiv ℝ (timeCorrector A drift t₀ w₀ t) =ᶠ[𝓝 y]
        fun z => fderiv ℝ w₀ z + (t - t₀) • fderiv ℝ a₁ z := by
      filter_upwards [hU.mem_nhds hy] with z hz using hfd z hz
    rw [hev.fderiv_eq]
    have hw1 : ContDiffOn ℝ ∞ (fderiv ℝ w₀) U := hw.fderiv_of_isOpen hU (by simp)
    have hg1 : ContDiffOn ℝ ∞ (fderiv ℝ a₁) U := hg.fderiv_of_isOpen hU (by simp)
    have h1 : DifferentiableAt ℝ (fderiv ℝ w₀) y :=
      (hw1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fderiv ℝ a₁) y :=
      (hg1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact (h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul (t - t₀))).fderiv
  have htime : HasDerivAt (fun s => timeCorrector A drift t₀ w₀ s y) (a₁ y) t := by
    have h := ((hasDerivAt_id' t).sub_const t₀).mul_const (a₁ y)
    simpa only [one_mul, timeCorrector, ← ha₁] using h.const_add (w₀ y)
  unfold cylinderOperator
  rw [htime.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc ht₀₁) t ht), hfd2, hfd y hy]
  simp only [coordinateGenerator, add_apply, smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hs : ∀ i j, A t y i j * ((t - t₀) * fderiv ℝ (fderiv ℝ a₁) y
      (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ j)) =
      (t - t₀) * (A t y i j * fderiv ℝ (fderiv ℝ a₁) y
        (EuclideanSpace.basisFun (Fin N) ℝ i) (EuclideanSpace.basisFun (Fin N) ℝ j)) :=
    fun i j => by ring
  simp only [hs]
  ring

/-- **The corrector error is `O(t - t₀)`.** On a closed ball inside the open set where the data
and the coefficients at `t₀` are smooth, if the coefficients are bounded by `K` and `Λ`-Lipschitz
in time from `t₀`, then `|(∂_t - L_t) Φ| ≤ C (t - t₀)` for some `C ≥ 0`. -/
theorem exists_abs_cylinderOperator_timeCorrector_le {t₀ t₁ R K Λ : ℝ} (ht₀₁ : t₀ < t₁)
    (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hRU : closedBall y₀ R ⊆ U)
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hA0 : ∀ i j, ContDiffOn ℝ ∞ (fun y => A t₀ y i j) U) (hd0 : ContDiffOn ℝ ∞ (drift t₀) U)
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ ∞ w₀ U)
    (hAK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ i j, |A t y i j| ≤ K)
    (hdK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ‖drift t y‖ ≤ K)
    (hAL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ i j,
      |A t y i j - A t₀ y i j| ≤ Λ * (t - t₀))
    (hdL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ‖drift t y - drift t₀ y‖ ≤ Λ * (t - t₀)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R,
      |cylinderOperator t₀ t₁ (EuclideanSpace.basisFun (Fin N) ℝ) A drift
        (timeCorrector A drift t₀ w₀) t y| ≤ C * (t - t₀) := by
  set a₁ := coordinateGenerator (A t₀) (drift t₀) w₀ with ha₁
  have hg := contDiffOn_coordinateGenerator hU hA0 hd0 hw
  have hcpt := isCompact_closedBall y₀ R
  have hw1 : ContDiffOn ℝ ∞ (fderiv ℝ w₀) U := hw.fderiv_of_isOpen hU (by simp)
  have hg1 : ContDiffOn ℝ ∞ (fderiv ℝ a₁) U := hg.fderiv_of_isOpen hU (by simp)
  have hw2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ w₀)) U := hw1.fderiv_of_isOpen hU (by simp)
  have hg2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ a₁)) U := hg1.fderiv_of_isOpen hU (by simp)
  set e := EuclideanSpace.basisFun (Fin N) ℝ
  have c1 : ContinuousOn (fun y => ‖fderiv ℝ w₀ y‖) (closedBall y₀ R) :=
    continuous_norm.comp_continuousOn (hw1.continuousOn.mono hRU)
  have c2 : ContinuousOn (fun y => ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ w₀) y (e i) (e j)|)
      (closedBall y₀ R) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((hw2.continuousOn.mono hRU).clm_apply continuousOn_const).clm_apply
        continuousOn_const).abs
  have c3 : ContinuousOn (fun y => ‖fderiv ℝ a₁ y‖) (closedBall y₀ R) :=
    continuous_norm.comp_continuousOn (hg1.continuousOn.mono hRU)
  have c4 : ContinuousOn (fun y => ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ a₁) y (e i) (e j)|)
      (closedBall y₀ R) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((hg2.continuousOn.mono hRU).clm_apply continuousOn_const).clm_apply
        continuousOn_const).abs
  obtain ⟨S₁, hS₁⟩ := hcpt.exists_bound_of_continuousOn c1
  obtain ⟨S₂, hS₂⟩ := hcpt.exists_bound_of_continuousOn c2
  obtain ⟨S₃, hS₃⟩ := hcpt.exists_bound_of_continuousOn c3
  obtain ⟨S₄, hS₄⟩ := hcpt.exists_bound_of_continuousOn c4
  set S := max (max S₁ S₂) (max (max S₃ S₄) 0) with hS
  have hS0 : 0 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hentry : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) (B : ℝ),
      ‖∑ i, ∑ j, |fderiv ℝ (fderiv ℝ F) y (e i) (e j)|‖ ≤ B →
      ∀ i j, |fderiv ℝ (fderiv ℝ F) y (e i) (e j)| ≤ B := by
    intro F y B hB i j
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
    refine le_trans ?_ hB
    refine (Finset.single_le_sum (f := fun j => |fderiv ℝ (fderiv ℝ F) y (e i) (e j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |fderiv ℝ (fderiv ℝ F) y (e i) (e j)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hb : ∀ y ∈ closedBall y₀ R, ‖fderiv ℝ w₀ y‖ ≤ S ∧
      (∀ i j, |fderiv ℝ (fderiv ℝ w₀) y (e i) (e j)| ≤ S) ∧
      ‖fderiv ℝ a₁ y‖ ≤ S ∧ (∀ i j, |fderiv ℝ (fderiv ℝ a₁) y (e i) (e j)| ≤ S) := by
    intro y hy
    have e1 := hS₁ y hy
    have e3 := hS₃ y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at e1 e3
    refine ⟨e1.trans ?_, fun i j => (hentry w₀ y S₂ (hS₂ y hy) i j).trans ?_, e3.trans ?_,
      fun i j => (hentry a₁ y S₄ (hS₄ y hy) i j).trans ?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨((N : ℝ) ^ 2 * S + S) * (Λ + K), by positivity, ?_⟩
  intro t ht y hy
  have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
  obtain ⟨b1, b2, b3, b4⟩ := hb y hy
  rw [cylinderOperator_timeCorrector ht₀₁ hU A drift hA0 hd0 hw ht (hRU hy),
    coordinateGenerator_sub]
  have h1 := abs_coordinateGenerator_le (A := fun z => A t₀ z - A t z)
    (drift := fun z => drift t₀ z - drift t z) (f := w₀) (y := y) (K := Λ * (t - t₀))
    (mul_nonneg hΛ hτ) (fun i j => by
      simpa only [Matrix.sub_apply, abs_sub_comm] using hAL t ht y hy i j)
    (by simpa only [norm_sub_rev] using hdL t ht y hy) b1 b2
  have h2 := abs_coordinateGenerator_le (A := A t) (drift := drift t) (f := a₁) (y := y)
    hK (hAK t ht y hy) (hdK t ht y hy) b3 b4
  calc _ ≤ |coordinateGenerator (fun z => A t₀ z - A t z) (fun z => drift t₀ z - drift t z) w₀ y|
        + |(t - t₀) * coordinateGenerator (A t) (drift t) a₁ y| := abs_sub _ _
    _ ≤ ((N : ℝ) ^ 2 * S + S) * (Λ * (t - t₀)) + (t - t₀) * (((N : ℝ) ^ 2 * S + S) * K) := by
        rw [abs_mul, abs_of_nonneg hτ]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτ)
    _ = ((N : ℝ) ^ 2 * S + S) * (Λ + K) * (t - t₀) := by ring

end RicciFlow.Analysis.Heat.InitialRegularityLocal
