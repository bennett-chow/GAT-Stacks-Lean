/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Inequalities.WeightedAbsorption
import RicciFlow.Geometry.Hodge.FrameCoupledWeight
import RicciFlow.Geometry.Hodge.FrameBilinearFamily
import RicciFlow.Geometry.Hodge.FrameEnergyEquivalence
/-!
# Actual coupled weighted first-order absorption

For the genuine common two-form/scalar weight, the ordinary/prime operator
error and the undifferentiated-test torsion remainder each cost one quarter
of the coupled principal energy. The true first-order source pairing costs
one eighth plus its actual squared norm. All remaining terms are torsion
squared times the weighted zeroth-order norm, with explicit dimensional
constants polynomial in the exponent.

These are geometric pointwise inequalities for arbitrary smooth forms. They
assume no PDE, source estimate, curvature or derivative of torsion. In
particular the source is delta R + d s as a whole, never its separate summands.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

omit [I.Boundaryless] [DecidableEq ι] in
private theorem cov_nonneg {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    0 ≤ covariantFormPairingDensity g D X α α x :=
  Finset.sum_nonneg fun _ _ => normalizedMetric_inner_self_nonneg g _ _ _

include hframe horth hD in
private theorem ordinary_sum_le (R : σ → DifferentialForm I M 2) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    (∑ a, ordinaryFormPairingDensity g (R a) (R a) x) ≤
      2 * (Fintype.card ι : ℝ) * ∑ a, covariantFormPairingDensity g D X (R a) (R a) x + 90 *
        (Fintype.card ι : ℝ) ^ 5 * t ^ 2 *
        ∑ a, (normalizedMetric g 2).inner x (R a x) (R a x) := by
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hs : orderedTorsionNorm g D X x ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) ht).2 hT
  have h (a : σ) := ordinaryDensity_le_prime g D X hframe horth hD (R a) x
  have hp (a : σ) := primeFormDensity_le_covariant g D X hframe horth (R a) x
  have he (a : σ) : ordinaryFormPairingDensity g (R a) (R a) x ≤
      2 * (Fintype.card ι : ℝ) * covariantFormPairingDensity g D X (R a) (R a) x + 90 *
        (Fintype.card ι : ℝ) ^ 5 * t ^ 2 * (normalizedMetric g 2).inner x (R a x) (R a x) := by
    have hm := normalizedMetric_inner_self_nonneg g 2 x (R a x)
    have hs' := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 90 * (Fintype.card ι : ℝ) ^ 5 * (normalizedMetric g 2).inner x (R a x) (R a x)
        by positivity)
    have h₁ := h a
    have h₂ := hp a
    norm_num only at h₁ h₂
    change ordinaryFormPairingDensity g (R a) (R a) x ≤ _ at h₁
    change primeFormDensity g D X (R a) x ≤
      (Fintype.card ι : ℝ) * covariantFormPairingDensity g D X (R a) (R a) x at h₂
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => he a)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

include hframe horth hD in
private theorem weighted_error_bound
    (R : σ → DifferentialForm I M 2) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    {t r G L : ℝ} (hT : orderedTorsionNorm g D X x ≤ t)
    (hr : 0 ≤ r) (hG : 0 ≤ G) (hL : 0 ≤ L) (hf : 0 ≤ f x)
    (hR : (∑ a, (normalizedMetric g 2).inner x (R a x) (R a x)) ≤ r)
    (hGR : (∑ a, covariantFormPairingDensity g D X (R a) (R a) x) ≤ G)
    (hGf : (∑ a, covariantFormPairingDensity g D X (scalarMultiply f (R a))
      (scalarMultiply f (R a)) x) ≤ L * (f x) ^ 2 * G) :
    |∑ a, (primeFormPairingDensity g D X (R a) (scalarMultiply f (R a)) x -
      ordinaryFormPairingDensity g (R a) (scalarMultiply f (R a)) x)| ≤
    f x * G / 4 + 45 * (Fintype.card ι : ℝ) ^ 5 * (4 * (Fintype.card ι : ℝ) * L + 2 *
      (Fintype.card ι : ℝ) + 3) * t ^ 2 * f x * r := by
  let n := (Fintype.card ι : ℝ)
  let K := 45 * n ^ 5
  let e := ∑ a, formOperatorErrorDensity g D X (R a) x
  let p := ∑ a, primeFormDensity g D X (R a) x
  let o := ∑ a, ordinaryFormPairingDensity g (scalarMultiply f (R a))
    (scalarMultiply f (R a)) x
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hs : orderedTorsionNorm g D X x ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) ht).2 hT
  have he0 : 0 ≤ e := Finset.sum_nonneg fun a _ =>
    add_nonneg (normalizedMetric_inner_self_nonneg g _ _ _)
      (normalizedMetric_inner_self_nonneg g _ _ _)
  have he : e ≤ K * t ^ 2 * r := by
    have hb (a : σ) : formOperatorErrorDensity g D X (R a) x ≤
        K * t ^ 2 * (normalizedMetric g 2).inner x (R a x) (R a x) := by
      have h := formOperatorErrorDensity_le g D X hframe horth hD (R a) x
      norm_num only at h
      have hm := normalizedMetric_inner_self_nonneg g 2 x (R a x)
      have h' := mul_le_mul_of_nonneg_left hs (mul_nonneg hK hm)
      dsimp only [K, n] at h'
      nlinarith
    have hb' := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a)
    simp only [← Finset.mul_sum] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg hK (sq_nonneg t)))
  have hp : p ≤ n * G := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
      primeFormDensity_le_covariant g D X hframe horth (R a) x)
    simp only [← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left hGR hn)
  have hnR : (∑ a, (normalizedMetric g 2).inner x
      (scalarMultiply f (R a) x) (scalarMultiply f (R a) x)) ≤ (f x) ^ 2 * r := by
    have h := mul_le_mul_of_nonneg_left hR (sq_nonneg (f x))
    rw [Finset.mul_sum] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [scalarMultiply_apply, _root_.map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have ho : o ≤ (f x) ^ 2 * ((2 * n * L) * G + (2 * K) * t ^ 2 * r) := by
    have h := ordinary_sum_le g D X hframe horth hD (fun a => scalarMultiply f (R a)) x hT
    have h₁ := mul_le_mul_of_nonneg_left hGf (show 0 ≤ 2 * n by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hnR (show 0 ≤ 2 * K * t ^ 2 by positivity)
    dsimp only [o, K, n] at *
    nlinarith
  have h := Real.weighted_error_absorption he0 hr (show 0 ≤ 2 * n * L by positivity)
    (show 0 ≤ 2 * K by positivity) hn hf hG he hp ho
  have hb := abs_sum_primeFormPairingDensity_weighted_sub_ordinary_le
    g D X hframe horth f R x
  rw [abs_of_nonneg hf] at hb
  change _ ≤ Real.sqrt e * (Real.sqrt o + f x * Real.sqrt p) at hb
  refine hb.trans ((show Real.sqrt e * (Real.sqrt o + f x * Real.sqrt p) =
    Real.sqrt e * Real.sqrt o + Real.sqrt p * (f x * Real.sqrt e) by ring).trans_le
      (h.trans_eq ?_))
  dsimp only [K, n]
  ring

include hframe horth hD in
/-- The actual common-weight ordinary/prime error absorbs one quarter of the coupled principal
energy, with only torsion squared times the weighted norm remaining. -/
theorem coupled_weighted_operator_error_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) + (normalizedMetric g
      0).inner x (s a x) (s a x))
    let G := ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x + covariantFormPairingDensity
      g D X (s a) (s a) x)
    let n := (Fintype.card ι : ℝ)
    |∑ a, (primeFormPairingDensity g D X (R a) (scalarMultiply w (R a)) x -
      ordinaryFormPairingDensity g (R a) (scalarMultiply w (R a)) x)| ≤
    w x * G / 4 + 45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 3) * t ^ 2 * w x * r := by
  intro w r G n
  have hr : 0 ≤ r := add_nonneg hε.le (Finset.sum_nonneg fun a _ =>
    add_nonneg (normalizedMetric_inner_self_nonneg g _ _ _)
      (normalizedMetric_inner_self_nonneg g _ _ _))
  have hG : 0 ≤ G := Finset.sum_nonneg fun a _ =>
    add_nonneg (cov_nonneg g D X _ _) (cov_nonneg g D X _ _)
  have hw : 0 ≤ w x := by
    rw [regularizedCoupledFormPower_apply g X hframe horth]
    exact Real.rpow_nonneg hr q
  have hR : (∑ a, (normalizedMetric g 2).inner x (R a x) (R a x)) ≤ r :=
    (Finset.sum_le_sum fun a _ => le_add_of_nonneg_right
      (normalizedMetric_inner_self_nonneg g 0 x (s a x))).trans
        (le_add_of_nonneg_left hε.le)
  have hGR : (∑ a, covariantFormPairingDensity g D X (R a) (R a) x) ≤ G :=
    Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (cov_nonneg g D X (s a) x)
  have hGf : (∑ a, covariantFormPairingDensity g D X (scalarMultiply w (R a))
      (scalarMultiply w (R a)) x) ≤ 2 * (1 + 4 * q ^ 2) * (w x) ^ 2 * G := by
    calc
      _ ≤ ∑ a, (covariantFormPairingDensity g D X (scalarMultiply w (R a))
          (scalarMultiply w (R a)) x + covariantFormPairingDensity g D X
          (scalarMultiply w (s a)) (scalarMultiply w (s a)) x) :=
        Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (cov_nonneg g D X _ x)
      _ ≤ _ := coupled_weighted_covariant_sq_le g D X hframe horth hD R s ε hε q x
  exact (weighted_error_bound g D X hframe horth hD R w x hT hr hG
    (show 0 ≤ 2 * (1 + 4 * q ^ 2) by positivity) hw hR hGR hGf).trans_eq (by dsimp only [n]; ring)


include hframe horth hD in
private theorem sum_remainder_bound (R : σ → DifferentialForm I M 2) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    |∑ a, formFirstOrderRemainderDensity g X (R a) (R a) x| ≤
    6 * (Fintype.card ι : ℝ) ^ 3 * t * Real.sqrt (∑ a, (normalizedMetric g 2).inner x (R a x) (R
      a x)) * Real.sqrt (∑ a, covariantFormPairingDensity g D X (R a) (R a) x) := by
  let C := 6 * (Fintype.card ι : ℝ) ^ 3 * t
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∑ a, |formFirstOrderRemainderDensity g X (R a) (R a) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, C * (Real.sqrt ((normalizedMetric g 2).inner x (R a x) (R a x)) * Real.sqrt
      (covariantFormPairingDensity g D X (R a) (R a) x)) := by
      apply Finset.sum_le_sum
      intro a _
      have h := abs_formFirstOrderRemainderDensity_le g D X hframe horth hD (R a) (R a) x hT
      norm_num only at h
      exact h.trans_eq (by dsimp only [C, covariantFormPairingDensity]; ring)
    _ = C * ∑ a, Real.sqrt ((normalizedMetric g 2).inner x (R a x) (R a x)) * Real.sqrt
      (covariantFormPairingDensity g D X (R a) (R a) x) :=
      (Finset.mul_sum ..).symm
    _ ≤ C * (Real.sqrt (∑ a, (normalizedMetric g 2).inner x (R a x) (R a x)) * Real.sqrt (∑ a,
      covariantFormPairingDensity g D X (R a) (R a) x)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun a => normalizedMetric_inner_self_nonneg g _ _ _) (fun a => cov_nonneg g D X _ _)) hC
    _ = _ := by dsimp only [C]; ring

include hframe horth hD in
/-- The undifferentiated-test torsion remainder absorbs a quarter of the coupled principal
energy; the common scalar weight incurs no derivative of torsion. -/
theorem coupled_weighted_torsion_remainder_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) + (normalizedMetric g
      0).inner x (s a x) (s a x))
    let G := ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x + covariantFormPairingDensity
      g D X (s a) (s a) x)
    |∑ a, formFirstOrderRemainderDensity g X (R a) (scalarMultiply w (R a)) x| ≤
    w x * G / 4 + 36 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * w x * r := by
  intro w r G
  let C := 6 * (Fintype.card ι : ℝ) ^ 3 * t
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr : 0 ≤ r := add_nonneg hε.le (Finset.sum_nonneg fun a _ =>
    add_nonneg (normalizedMetric_inner_self_nonneg g _ _ _)
      (normalizedMetric_inner_self_nonneg g _ _ _))
  have hG : 0 ≤ G := Finset.sum_nonneg fun a _ =>
    add_nonneg (cov_nonneg g D X _ _) (cov_nonneg g D X _ _)
  have hw : 0 ≤ w x := by
    rw [regularizedCoupledFormPower_apply g X hframe horth]
    exact Real.rpow_nonneg hr q
  have hR : (∑ a, (normalizedMetric g 2).inner x (R a x) (R a x)) ≤ r :=
    (Finset.sum_le_sum fun a _ => le_add_of_nonneg_right
      (normalizedMetric_inner_self_nonneg g 0 x (s a x))).trans
        (le_add_of_nonneg_left hε.le)
  have hGR : (∑ a, covariantFormPairingDensity g D X (R a) (R a) x) ≤ G :=
    Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (cov_nonneg g D X (s a) x)
  have hb : |∑ a, formFirstOrderRemainderDensity g X (R a) (R a) x| ≤
      C * Real.sqrt r * Real.sqrt G := by
    refine (sum_remainder_bound g D X hframe horth hD R x hT).trans ?_
    change C * _ * _ ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) hC)
      (Real.sqrt_le_sqrt hGR) (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))
  have hy : C * Real.sqrt r * Real.sqrt G ≤ G / 4 + C ^ 2 * r := by
    nlinarith [sq_nonneg (Real.sqrt G - 2 * C * Real.sqrt r), Real.sq_sqrt hr, Real.sq_sqrt hG]
  simp only [formFirstOrderRemainderDensity_scalarMultiply, ← Finset.mul_sum,
    abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (hb.trans hy) hw).trans_eq ?_
  dsimp only [C]
  ring


private theorem pair_source_cs
    (R β : σ → DifferentialForm I M 2) (s ζ : σ → DifferentialForm I M 0) (x : M) :
    |∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (β a) + exteriorDerivative (ζ a)) x))| ≤
    Real.sqrt (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))) * Real.sqrt (∑ a,
          ((normalizedMetric g 3).inner x (exteriorDerivative (β a) x)
        (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (β a) +
          exteriorDerivative (ζ a)) x)
        ((codifferential g (β a) + exteriorDerivative (ζ a)) x))) := by
  let p : σ × Bool → ℕ := fun a => if a.2 then 3 else 1
  let U : (a : σ × Bool) → TangentSpace I x [⋀^Fin (p a)]→L[ℝ] ℝ :=
    fun | (a, true) => exteriorDerivative (R a) x
        | (a, false) => (codifferential g (R a) + exteriorDerivative (s a)) x
  let V : (a : σ × Bool) → TangentSpace I x [⋀^Fin (p a)]→L[ℝ] ℝ :=
    fun | (a, true) => exteriorDerivative (β a) x
        | (a, false) => (codifferential g (β a) + exteriorDerivative (ζ a)) x
  have h := abs_sum_normalizedMetric_inner_le g p x U V
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  convert h using 1 <;> rfl

include hframe horth hD in
private theorem pair_source_test_le
    (β : σ → DifferentialForm I M 2) (ζ : σ → DifferentialForm I M 0) (x : M) :
    (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (β a) x)
        (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (β a) +
          exteriorDerivative (ζ a)) x)
        ((codifferential g (β a) + exteriorDerivative (ζ a)) x))) ≤
    2 * (∑ a, ordinaryFormPairingDensity g (β a) (β a) x) + 2 * (∑ a,
      covariantFormPairingDensity g D X (ζ a) (ζ a) x) := by
  have h (a : σ) : (normalizedMetric g 3).inner x (exteriorDerivative (β a) x)
        (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (β a) +
          exteriorDerivative (ζ a)) x)
        ((codifferential g (β a) + exteriorDerivative (ζ a)) x) ≤
      2 * ordinaryFormPairingDensity g (β a) (β a) x + 2 * covariantFormPairingDensity g D X (ζ
        a) (ζ a) x := by
    have h := normalizedMetric_sum_self_le g 1 x
      (fun b : Bool => if b then codifferential g (β a) x else exteriorDerivative (ζ a) x)
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true,
      Bool.false_eq_true, ite_false] at h
    rw [covariantFormPairingDensity_zero g D X hframe horth hD]
    change _ + (normalizedMetric g 1).inner x
      (codifferential g (β a) x + exteriorDerivative (ζ a) x)
      (codifferential g (β a) x + exteriorDerivative (ζ a) x) ≤ _
    dsimp only [ordinaryFormPairingDensity]
    have hn := normalizedMetric_inner_self_nonneg g 3 x (exteriorDerivative (β a) x)
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

include hframe horth hD in
/-- The actual coupled first-order pairing with its common nonlinear test costs one eighth of
principal energy, the actual source norm, and a torsion-squared zeroth-order term. -/
theorem coupled_weighted_source_pairing_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) + (normalizedMetric g
      0).inner x (s a x) (s a x))
    let G := ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x + covariantFormPairingDensity
      g D X (s a) (s a) x)
    let F := ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))
    let n := (Fintype.card ι : ℝ)
    |∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (scalarMultiply w (R a)) x) + (normalizedMetric g 1).inner x
          ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (scalarMultiply w (R a)) + exteriorDerivative (scalarMultiply w (s
          a))) x))| ≤
    w x * G / 8 + ((16 * n + 8) * (1 + 4 * q ^ 2) + 1) * w x * F + 180 * n ^ 5 * t ^ 2 * w x * r
      := by
  intro w r G F n
  let β := fun a => scalarMultiply w (R a)
  let ζ := fun a => scalarMultiply w (s a)
  let o := ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (β a) x)
        (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (β a) +
          exteriorDerivative (ζ a)) x)
        ((codifferential g (β a) + exteriorDerivative (ζ a)) x))
  let A := (4 * n + 2) * (2 * (1 + 4 * q ^ 2))
  let B := 180 * n ^ 5
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hr : 0 ≤ r := add_nonneg hε.le (Finset.sum_nonneg fun a _ =>
    add_nonneg (normalizedMetric_inner_self_nonneg g _ _ _)
      (normalizedMetric_inner_self_nonneg g _ _ _))
  have hG : 0 ≤ G := Finset.sum_nonneg fun a _ =>
    add_nonneg (cov_nonneg g D X _ _) (cov_nonneg g D X _ _)
  have hF : 0 ≤ F := Finset.sum_nonneg fun a _ =>
    add_nonneg (normalizedMetric_inner_self_nonneg g _ _ _)
      (normalizedMetric_inner_self_nonneg g _ _ _)
  have hw : 0 ≤ w x := by
    rw [regularizedCoupledFormPower_apply g X hframe horth]
    exact Real.rpow_nonneg hr q
  have hR : (∑ a, (normalizedMetric g 2).inner x (R a x) (R a x)) ≤ r :=
    (Finset.sum_le_sum fun a _ => le_add_of_nonneg_right
      (normalizedMetric_inner_self_nonneg g 0 x (s a x))).trans
        (le_add_of_nonneg_left hε.le)
  have hN : (∑ a, (normalizedMetric g 2).inner x (β a x) (β a x)) ≤ (w x) ^ 2 * r := by
    have h := mul_le_mul_of_nonneg_left hR (sq_nonneg (w x))
    rw [Finset.mul_sum] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [β]
    simp only [scalarMultiply_apply, _root_.map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have ho : o ≤ (w x) ^ 2 * (A * G + B * t ^ 2 * r) := by
    have hs := pair_source_test_le g D X hframe horth hD β ζ x
    have hO := ordinary_sum_le g D X hframe horth hD β x hT
    have hGf := coupled_weighted_covariant_sq_le g D X hframe horth hD R s ε hε q x
    change (∑ a, (covariantFormPairingDensity g D X (β a) (β a) x + covariantFormPairingDensity
      g D X (ζ a) (ζ a) x)) ≤ 2 * (1 + 4 * q ^ 2) * (w x) ^ 2 * G at hGf
    rw [Finset.sum_add_distrib] at hGf
    have h₁ := mul_le_mul_of_nonneg_left hGf (show 0 ≤ 4 * n + 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hN (mul_nonneg hB (sq_nonneg t))
    have hGR := Finset.sum_nonneg (s := Finset.univ) (fun a _ => cov_nonneg g D X (β a) x)
    have hGs := Finset.sum_nonneg (s := Finset.univ) (fun a _ => cov_nonneg g D X (ζ a) x)
    have hnGs := mul_nonneg hn hGs
    change o ≤ _ at hs
    change _ ≤ 2 * n * _ + 90 * n ^ 5 * t ^ 2 * _ at hO
    dsimp only [A, B] at *
    nlinarith
  exact (pair_source_cs g R β s ζ x).trans
    ((Real.weighted_source_absorption hF hw hr hA hB hG ho).trans_eq
      (by dsimp only [A, B]; ring))

end DifferentialGeometry.Geometry.Hodge.Frame
