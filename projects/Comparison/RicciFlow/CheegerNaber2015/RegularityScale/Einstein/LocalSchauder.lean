/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HolderAlgebra

/-! # Interior Schauder estimate with bounded Hölder forcing on the original parameter ball -/

noncomputable section
open Set Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {n : ℕ} [NeZero n] {T : Type*}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ

omit [NeZero n] in
theorem exists_cutoffExtension_of_uniformHolderBound {α : ℝ≥0} (ha : α ≤ 1) {c : E} {R : ℝ}
    (hR : 0 < R) {f : T → E → ℝ}
    (hf : UniformHolderBound α (fun s (x : ball c R) => f s x)) :
    ∃ F : T → E → ℝ, UniformHolderBound α F ∧ ∀ s, EqOn (F s) (f s) (ball c (R / 3)) := by
  let χ : ContDiffBump c := ⟨R / 3, R / 2, by positivity, by linarith⟩
  let F (s : T) (x : E) := χ x * f s x
  have hrad : χ.rOut < R := by dsimp [χ]; linarith
  have hsub : tsupport χ ⊆ ball c R := χ.tsupport_eq ▸ closedBall_subset_ball hrad
  obtain ⟨P, K, hP, hK⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (χ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) χ.hasCompactSupport ha
  obtain ⟨M, C, hM, hC⟩ := hf
  have hb s x : ‖F s x‖ ≤ P * M := by
    by_cases hx : x ∈ ball c R
    · exact (norm_mul_le ..).trans (mul_le_mul (hP x) (hM s ⟨x, hx⟩) (norm_nonneg _) P.coe_nonneg)
    · change ‖χ x * f s x‖ ≤ _
      rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hsub hx')), zero_mul, norm_zero]
      positivity
  refine ⟨F, uniformHolderBound_of_support_gap (M := P * M) hb (r := χ.rOut) (R := R) (c := c)
    (fun s => (tsupport_mul_subset_left (g := f s)).trans χ.tsupport_eq.subset) hrad
    (C := P * C + M * K) (fun s => ?_), fun s x hx => ?_⟩
  · have hh := holderWith_smul_of_norm_le ((hK.holderOnWith (ball c R)).holderWith) (hC s)
      (fun x => hP x) (hM s)
    exact fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩
  · simp only [F, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

omit [NeZero n] in
private theorem exists_bounded_extension {U : Set E} {f : E → ℝ} {B Λ : ℝ≥0}
    (hf : LipschitzOnWith Λ f U) (hb : ∀ x ∈ U, |f x| ≤ B) :
    ∃ v : BoundedContinuousFunction E ℝ, EqOn v f U := by
  obtain ⟨v, hv, he⟩ := hf.extend_real
  let w (x : E) := max (-B : ℝ) (min B (v x))
  have hw : Continuous w := continuous_const.max (continuous_const.min hv.continuous)
  have hn (x : E) : ‖w x‖ ≤ B := abs_le.mpr
    ⟨le_max_left .., max_le (by linarith [B.coe_nonneg]) (min_le_left ..)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup w hw B hn, fun x hx => ?_⟩
  change max (-B : ℝ) (min B (v x)) = f x
  rw [← he hx, min_eq_right (abs_le.mp (hb x hx)).2, max_eq_right (abs_le.mp (hb x hx)).1]

theorem exists_local_hessian_holderBound_of_elliptic_equations (c : E)
    {R : ℝ} (hR : 0 < R) (a : T → Fin n → Fin n → E → ℝ)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) (hA : ∀ s, Matrix.PosDef (fun i j => a s i j c))
    (ha : ∀ s, HasEllipticityBounds (fun i j => a s i j c) l L) {Λ B : ℝ≥0}
    (hLip : ∀ s i j, LipschitzOnWith Λ (a s i j) (ball c R))
    (hB : ∀ s i j x, x ∈ ball c R → |a s i j x| ≤ B) {u f : T → E → ℝ}
    (hs : ∀ s, ContDiffOn ℝ ∞ (u s) (ball c R)) {M J : ℝ≥0}
    (hb : ∀ s x, x ∈ ball c R → |u s x| ≤ M)
    (hd : ∀ s x, x ∈ ball c R → ‖fderiv ℝ (u s) x‖ ≤ J)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {C : ℝ≥0}
    (hH : ∀ s, HolderOnWith C α (fderiv ℝ (u s)) (ball c R))
    (hf : UniformHolderBound α (fun s (x : ball c R) => f s x))
    (heq : ∀ s x, x ∈ ball c R → (∑ i, ∑ j, a s i j x *
      fderiv ℝ (fun y => fderiv ℝ (u s) y (b j)) x (b i)) = f s x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∃ K : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall c ρ, ‖fderiv ℝ (fderiv ℝ (u s)) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (fderiv ℝ (u s))) (closedBall c ρ) := by
  choose A hAe using fun s i j => exists_bounded_extension (hLip s i j) (hB s i j)
  have hmat s x (hx : x ∈ ball c R) :
      (fun i j => A s i j x) = fun i j => a s i j x :=
    funext fun i => funext fun j => hAe s i j hx
  obtain ⟨v, t₀, ht, htR, he₀, hv, hvc, hV, hD⟩ :=
    exists_uniform_firstJet_extension hR hs hb hd hα'.le hH
  obtain ⟨F, hF, hFe⟩ := exists_cutoffExtension_of_uniformHolderBound hα'.le hR hf
  let t := min t₀ (R / 3)
  have htp : 0 < t := lt_min ht (by positivity)
  have htR' : t < R := (min_le_left ..).trans_lt htR
  have hsub := ball_subset_ball (x := c) htR'.le
  have he s := (he₀ s).mono (ball_subset_ball (min_le_left t₀ (R / 3)))
  have he' s := eqOn_fderiv_of_open isOpen_ball (he s)
  have hloc (s : T) (x : E) (hx : x ∈ ball c t) :
      (∑ i, ∑ j, A s i j x * fderiv ℝ (fun y => fderiv ℝ (v s) y (b j)) x (b i)) = F s x := by
    rw [hFe s (ball_subset_ball (min_le_right ..) hx), ← heq s x (hsub hx)]
    apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hAe s i j (hsub hx)]
    have hdir : EqOn (fun y => fderiv ℝ (v s) y (b j))
        (fun y => fderiv ℝ (u s) y (b j)) (ball c t) := fun y hy =>
      DFunLike.congr_fun (he' s hy) (b j)
    rw [eqOn_fderiv_of_open isOpen_ball hdir hx]
  obtain ⟨ρ, hρ, hρt, K, hK⟩ := exists_uniform_hessian_of_varying_elliptic_equations c htp A
    hl hL (fun s => hmat s c (mem_ball_self hR) ▸ hA s)
    (fun s => hmat s c (mem_ball_self hR) ▸ ha s)
    (fun s i j _ hx _ hy => by
      rw [hAe s i j (hsub hx), hAe s i j (hsub hy)]
      exact hLip s i j (hsub hx) (hsub hy))
    (fun s i j x hx => (hAe s i j (hsub hx)) ▸ hB s i j x (hsub hx))
    hα hα' hv hvc hV hD hF hloc
  have hρs := closedBall_subset_ball (x := c) hρt
  refine ⟨ρ, hρ, hρt.trans htR', K, fun s => ?_⟩
  have H := eqOn_fderiv_of_open isOpen_ball (he' s)
  refine ⟨fun x hx => H (hρs hx) ▸ (hK s).1 x hx, fun x hx y hy => ?_⟩
  rw [← H (hρs hx), ← H (hρs hy)]
  exact (hK s).2 x hx y hy

end DifferentialGeometry.HarmonicRadius
