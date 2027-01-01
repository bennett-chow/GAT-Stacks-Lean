import PairLeibniz
import Mathlib.GroupTheory.Perm.Fin

/-! Cyclic cancellation for the covariant derivative of a volume tensor
with k curvature pairs. Arbitrary spectator slots are allowed. -/
set_option maxHeartbeats 2700000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem cycle_sum (ρ : Perm (Fin d)) (hρ : sign ρ = 1)
    (f : Perm (Fin d) → ℝ)
    (h : ∀ τ, f τ + f (τ * ρ) + f (τ * ρ * ρ) = 0) :
    (∑ τ, sign τ • f τ) = 0 := by
  let F (τ : Perm (Fin d)) := sign τ • f τ
  have h1 := Equiv.sum_comp (Equiv.mulRight ρ) F
  have h2 := Equiv.sum_comp (Equiv.mulRight ρ) (fun τ => F (τ * ρ))
  change ∑ τ, F (τ * ρ) = ∑ τ, F τ at h1
  change ∑ τ, F (τ * ρ * ρ) = ∑ τ, F (τ * ρ) at h2
  have hs : (∑ τ, F τ) + (∑ τ, F (τ * ρ)) + (∑ τ, F (τ * ρ * ρ)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro τ _
    simp only [F, map_mul, hρ, mul_one, ← smul_add, h τ, smul_zero]
  rw [h2,h1] at hs
  change ∑ τ, F τ = 0
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem bianchi_pairs (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (x : M) (P : Fin d → TangentSpace I x) (k : ℕ) (hk : 2*k < d)
    (W : Fin d → Fin d → TangentSpace I x)
    (h0 : ∀ i j, W 0 i = W 0 j)
    (hw : ∀ a : Fin d, 0 < a.val → a.val ≤ 2*k → W a = P)
    (L : Perm (Fin d) → ℝ)
    (hL : ∀ τ σ, (∀ i : Fin d, 2*k < i.val → τ i = σ i) → L τ = L σ) :
    (∑ τ : Perm (Fin d), sign τ • (L τ *
      totalNabla0SFun d (LeviCivita g) (pairedVolume g o 1 k) x
        (Fin.cons (P (τ 0)) (fun i => W i (τ i))))) = 0 := by
  induction k generalizing W L with
  | zero =>
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    simp only [pairedVolume, metricVolumeForm_totalNabla_eq_zero, zero_apply,
      mul_zero,smul_zero,Finset.sum_const_zero]
  | succ k ih =>
    have hd : 1+2*k+1 < d := by omega
    let a : Fin d := ⟨1+2*k,by omega⟩
    let b : Fin d := ⟨1+2*k+1,hd⟩
    have ha : a ≠ 0 := by simp [a]
    have hb : b ≠ 0 := by simp [b]
    have hab : a ≠ b := by simp [a,b]
    let ρ := swap (0 : Fin d) a * swap a b
    have hr : sign ρ = 1 := by
      rw [show ρ = _ from rfl, map_mul, sign_swap ha.symm, sign_swap hab]
      simp
    have hr0 : ρ 0 = a := by simp [ρ,swap_apply_of_ne_of_ne ha.symm hb.symm]
    have hra : ρ a = b := by simp [ρ,swap_apply_of_ne_of_ne hb hab.symm]
    have hrb : ρ b = 0 := by simp [ρ]
    have hrest (i : Fin d) (hi : i ≠ 0) (hia : i ≠ a) (hib : i ≠ b) : ρ i = i := by
      simp [ρ,swap_apply_of_ne_of_ne hia hib,swap_apply_of_ne_of_ne hi hia]
    have hLρ (τ : Perm (Fin d)) : L (τ * ρ) = L τ := by
      refine hL _ _ fun i hi => ?_
      have h := hrest i (by intro e; rw [e, Fin.val_zero] at hi; omega)
        (by intro e; subst i; dsimp [a] at hi; omega)
        (by intro e; subst i; dsimp [b] at hi; omega)
      simp [h]
    obtain ⟨e,he⟩ := exists_orthonormal_basis g x
    rw [pairedVolume, dite_eq_left hd]
    simp only [nabla_insert g _ hd _ x e he,Finset.mul_sum,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    let T := pairedVolume g o 1 k
    let U : Fin d → Fin d → TangentSpace I x := fun r t =>
      if r.val = 1+2*k then e i else if r.val = 1+2*k+1 then e j else W r t
    have hu0 (r t : Fin d) : U 0 r = U 0 t := by simp only [U, h0 r t]
    have hu (r : Fin d) (h : 0 < r.val) (hh : r.val ≤ 2*k) : U r = P := by
      funext t
      simp [U,show r.val ≠ 1+2*k by omega,show r.val ≠ 1+2*k+1 by omega,hw r h (by omega)]
    let Y (τ : Perm (Fin d)) (r : Fin d) := U r (τ r)
    have hy (τ : Perm (Fin d)) : Y (τ * ρ) = Y τ := by
      funext r
      by_cases h : r = 0
      · subst r; exact hu0 _ _
      by_cases ha' : r = a
      · subst r; simp [Y,U,a]
      by_cases hb' : r = b
      · subst r; simp [Y,U,b]
      simp [Y,hrest r h ha' hb']
    let B (τ : Perm (Fin d)) := vec4 (P (τ a)) (P (τ b)) (e j) (e i)
    let D (τ : Perm (Fin d)) := totalNabla0SFun d (LeviCivita g) T x
      (Fin.cons (P (τ 0)) (Y τ))
    let F (τ : Perm (Fin d)) := totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
      (Fin.cons (P (τ 0)) (B τ))
    have hwp : W a = P := hw a (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hwq : W b = P := hw b (by dsimp [b]; omega) (by dsimp [b]; omega)
    change ∑ τ : Perm (Fin d), sign τ • (L τ *
      (D τ * metricRm04At g x (vec4 (W a (τ a)) (W b (τ b)) (e j) (e i)) +
        T x (Y τ) * totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
          (Fin.cons (P (τ 0)) (vec4 (W a (τ a)) (W b (τ b)) (e j) (e i))))) = 0
    rw [hwp,hwq]
    change ∑ τ : Perm (Fin d), sign τ • (L τ *
      (D τ * metricRm04At g x (B τ) + T x (Y τ) * F τ)) = 0
    simp only [mul_add, smul_add, Finset.sum_add_distrib]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℝ))
    · simp_rw [mul_comm (D _) (metricRm04At g x _), ← mul_assoc]
      refine ih (by omega) U hu0 hu (fun τ => L τ * metricRm04At g x (B τ)) ?_
      intro τ σ h
      have hl := hL τ σ (fun r hr' => h r (by omega))
      simp only [B,hl,h a (by dsimp [a]; omega),h b (by dsimp [b]; omega)]
    · apply cycle_sum ρ hr
      intro τ
      simp only [hLρ,hy,← mul_add]
      have hc := levi_civita_second_bianchi g (x := x) (P (τ 0)) (P (τ a)) (P (τ b)) (e j) (e i)
      have cf : F τ + F (τ * ρ) + F (τ * ρ * ρ) = 0 := by
        simp only [F,B,Perm.coe_mul,Function.comp_apply,hr0,hra,hrb]
        have hvec (A B C D E : TangentSpace I x) : vec5 A B C D E = Fin.cons A (vec4 B C D E) := by
          funext r; fin_cases r <;> rfl
        simp only [hvec] at hc
        exact hc
      rw [cf,mul_zero,mul_zero]
end IndexTheory.EvenRank
