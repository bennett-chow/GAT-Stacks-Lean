/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.LocalHessian

/-! Local second-derivative estimates with uniformly bounded Lipschitz inhomogeneous forcing. -/

noncomputable section
open Set Metric Filter
open scoped NNReal ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "BC" => BoundedContinuousFunction E ℝ
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ

private theorem exists_bounded_lipschitz_extension {X : Type*} [MetricSpace X] {W : Set X}
    {f : X → ℝ} {B Λ : ℝ≥0} (hf : LipschitzOnWith Λ f W) (hb : ∀ x ∈ W, |f x| ≤ B) :
    ∃ v : BoundedContinuousFunction X ℝ, EqOn v f W ∧ LipschitzWith Λ v ∧ ∀ x, ‖v x‖ ≤ B := by
  obtain ⟨v,hv,he⟩ := hf.extend_real
  let w (x : X) := max (-B : ℝ) (min B (v x))
  have hw : LipschitzWith Λ w := (hv.const_min B).const_max _
  have hn (x : X) : ‖w x‖ ≤ B := abs_le.mpr
    ⟨le_max_left .., max_le (by linarith [B.coe_nonneg]) (min_le_left ..)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup w hw.continuous B hn,fun x hx => ?_,
    hw,hn⟩
  change max (-B : ℝ) (min B (v x)) = f x
  rw [← he hx,min_eq_right (abs_le.mp (hb x hx)).2,max_eq_right (abs_le.mp (hb x hx)).1]

theorem exists_local_hessian_holderBound_of_lipschitz_forcing {T : Type*} (c : E)
    {R : ℝ} (hR : 0 < R) (a : T → Fin n → Fin n → E → ℝ)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) (hA : ∀ s, Matrix.PosDef (fun i j => a s i j c))
    (ha : ∀ s, HasEllipticityBounds (fun i j => a s i j c) l L) {Λ B : ℝ≥0}
    (hLip : ∀ s i j, LipschitzOnWith Λ (a s i j) (ball c R))
    (hB : ∀ s i j x, x ∈ ball c R → |a s i j x| ≤ B) {u : T → E → ℝ}
    (hs : ∀ s, ContDiffOn ℝ ∞ (u s) (ball c R)) {M J : ℝ≥0}
    (hb : ∀ s x, x ∈ ball c R → |u s x| ≤ M)
    (hd : ∀ s x, x ∈ ball c R → ‖fderiv ℝ (u s) x‖ ≤ J)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {C : ℝ≥0}
    (hH : ∀ s, HolderOnWith C α (fderiv ℝ (u s)) (ball c R))
    {f : T → E → ℝ} {A D : ℝ≥0} (hfB : ∀ s x, x ∈ ball c R → |f s x| ≤ A)
    (hfL : ∀ s, LipschitzOnWith D (f s) (ball c R))
    (heq : ∀ s x, x ∈ ball c R → (∑ i, ∑ j, a s i j x *
      fderiv ℝ (fun y => fderiv ℝ (u s) y (b j)) x (b i)) = f s x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∃ K : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall c ρ, ‖fderiv ℝ (fderiv ℝ (u s)) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (fderiv ℝ (u s))) (closedBall c ρ) := by
  classical
  choose Q hAe _ _ using fun s i j => exists_bounded_lipschitz_extension (hLip s i j) (hB s i j)
  choose F hFe hFL hFB using fun s => exists_bounded_lipschitz_extension (hfL s) (hfB s)
  have hmat s x (hx : x ∈ ball c R) :
      (fun i j => Q s i j x) = fun i j => a s i j x :=
    funext fun i => funext fun j => hAe s i j hx
  obtain ⟨v, t, ht, htR, he, hv, hvc, hV, hD⟩ :=
    exists_uniform_firstJet_extension hR hs hb hd hα'.le hH
  have hsub := ball_subset_ball (x := c) htR.le
  have he' s := eqOn_fderiv_of_open isOpen_ball (he s)
  have hforce : UniformHolderBound α (fun s x => F s x) := by
    refine ⟨A,D + 2*A,hFB,fun s => holderOnWith_univ.mp ?_⟩
    have hh := holderWith_restrict_of_norm_le_of_lipschitzOnWith (epsilon := 1) (by norm_num)
      hα'.le (fun x (_ : x ∈ (univ : Set E)) => hFB s x) (hFL s).lipschitzOnWith
    simpa only [NNReal.one_rpow,mul_one,div_one,HolderWith.restrict_iff] using hh
  have hloc (s : T) (x : E) (hx : x ∈ ball c t) :
      (∑ i, ∑ j, Q s i j x * fderiv ℝ (fun y => fderiv ℝ (v s) y (b j)) x (b i)) = F s x := by
    rw [hFe s (hsub hx)]
    apply Eq.trans _ (heq s x (hsub hx))
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hAe s i j (hsub hx)]
    have hdir : EqOn (fun y => fderiv ℝ (v s) y (b j))
        (fun y => fderiv ℝ (u s) y (b j)) (ball c t) := fun y hy =>
      DFunLike.congr_fun (he' s hy) (b j)
    rw [eqOn_fderiv_of_open isOpen_ball hdir hx]
  obtain ⟨ρ, hρ, hρt, K, hK⟩ := exists_uniform_hessian_of_varying_elliptic_equations c ht Q
    hl hL (fun s => hmat s c (mem_ball_self hR) ▸ hA s)
    (fun s => hmat s c (mem_ball_self hR) ▸ ha s)
    (fun s i j _ hx _ hy => by
      rw [hAe s i j (hsub hx), hAe s i j (hsub hy)]
      exact hLip s i j (hsub hx) (hsub hy))
    (fun s i j x hx => (hAe s i j (hsub hx)) ▸ hB s i j x (hsub hx))
    hα hα' hv hvc hV hD hforce hloc
  have hρs := closedBall_subset_ball (x := c) hρt
  refine ⟨ρ, hρ, hρt.trans htR, K, fun s => ?_⟩
  have H := eqOn_fderiv_of_open isOpen_ball (he' s)
  refine ⟨fun x hx => H (hρs hx) ▸ (hK s).1 x hx, fun x hx y hy => ?_⟩
  rw [← H (hρs hx), ← H (hρs hy)]
  exact (hK s).2 x hx y hy

end DifferentialGeometry.HarmonicRadius
