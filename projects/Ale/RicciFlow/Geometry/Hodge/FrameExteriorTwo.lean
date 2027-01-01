/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionForms
import RicciFlow.Geometry.Hodge.FrameConnection
/-!
# Actual two-form differentiation and cancellation of the constant torsion term

The degree-two Cartan formula expresses the ordinary exterior derivative in
actual frame coefficients and actual torsion forms. For a genuine mean form,
the derivative coefficients vanish. Averaging its resulting torsion action
and subtracting proves that Q3 d(Pi2 u) involves only torsion fluctuation B,
paired with the constant coefficients of Pi2 u. The formula is exact and has
no factorial multiplier, connection input, Jacobi assumption on mean torsion,
or torsion derivative. It is the geometric cancellation needed in the averaged
Bianchi estimate. The Cartan formula needs no compactness; compactness enters
only through the genuine Hilbert mean projection.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [Fintype ι] [DecidableEq ι] in
private theorem pair_swap (α : DifferentialForm I M 2) (x : M) (i j : ι) :
    formCoefficient X α ![i, j] x = -formCoefficient X α ![j, i] x := by
  have h := (α x).toAlternatingMap.map_swap
    (fun z => X (![j, i] z) x) (show (0 : Fin 2) ≠ 1 by decide)
  have he : ((fun z => X (![j, i] z) x) ∘ Equiv.swap (0 : Fin 2) 1) =
      fun z => X (![i, j] z) x := by
    ext z
    fin_cases z <;> simp
  rw [he] at h
  exact h

omit [I.Boundaryless] in
include hframe horth in
private theorem alternating_two (C : CovariantDerivative I E (TangentSpace I))
    (α : DifferentialForm I M 2) (i j k : ι) (x : M) :
    C.alternating 2 α x (X i x) ![X j x, X k x] =
      directionalDerivative (X i) (formCoefficient X α ![j, k]) x -
        ∑ a, g.inner x (C (X j) x (X i x)) (X a x) * formCoefficient X α ![a, k] x -
        ∑ a, g.inner x (C (X k) x (X i x)) (X a x) * formCoefficient X α ![j, a] x := by
  have he : ![X j x, X k x] = (fun z => X (![j, k] z) x) := by
    ext z; fin_cases z <;> rfl
  rw [he, alternating_apply_frame g C X hframe horth, Fin.sum_univ_two]
  have h0 (a : ι) : Function.update ![j, k] 0 a = ![a, k] := by
    ext z; fin_cases z <;> simp
  have h1 (a : ι) : Function.update ![j, k] 1 a = ![j, a] := by
    ext z; fin_cases z <;> simp
  simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact sub_add_eq_sub_sub _ _ _


include hframe horth in
/-- Actual degree-two exterior derivative is coefficient curl plus frame torsion action. -/
theorem exteriorDerivative_two_coefficient_eq_frameTorsion
    (α : DifferentialForm I M 2) (i j k : ι) (x : M) :
    formCoefficient X (exteriorDerivative α) ![i, j, k] x =
      directionalDerivative (X i) (formCoefficient X α ![j, k]) x -
      directionalDerivative (X j) (formCoefficient X α ![i, k]) x +
      directionalDerivative (X k) (formCoefficient X α ![i, j]) x +
      ∑ a, (formCoefficient X (frameTorsionForm g X a) ![i, j] x *
          formCoefficient X α ![a, k] x -
        formCoefficient X (frameTorsionForm g X a) ![i, k] x *
          formCoefficient X α ![a, j] x +
        formCoefficient X (frameTorsionForm g X a) ![j, k] x *
          formCoefficient X α ![a, i] x) := by
  let C := leviCivitaConnectionOfMetric g
  let G (i j a : ι) := g.inner x (C (X j) x (X i x)) (X a x)
  have hG (i j a : ι) : G i j a - G j i a =
      -formCoefficient X (frameTorsionForm g X a) ![i, j] x := by
    have ht := C.torsion_apply (X i).mdifferentiableAt (X j).mdifferentiableAt (x := x)
    have hz : C.torsion x (X i x) (X j x) = 0 := by
      change (LeviCivita g).torsion x (X i x) (X j x) = 0
      rw [LeviCivita_torsion_eq_zero]
      rfl
    have hc := sub_eq_zero.mp (ht.symm.trans hz)
    have hh := congrArg (fun v => g.inner x v (X a x)) hc
    rw [map_sub, _root_.sub_apply] at hh
    rw [frameTorsionForm_apply g X horth, neg_neg]
    exact hh
  have hext : exteriorDerivative α x ![X i x, X j x, X k x] =
      C.alternating 2 α x (X i x) ![X j x, X k x] -
      C.alternating 2 α x (X j x) ![X i x, X k x] +
      C.alternating 2 α x (X k x) ![X i x, X j x] := by
    have h0 : (0 : Fin 3).removeNth ![X i x, X j x, X k x] = ![X j x, X k x] := by
      ext l; fin_cases l <;> rfl
    have h1 : (1 : Fin 3).removeNth ![X i x, X j x, X k x] = ![X i x, X k x] := by
      ext l; fin_cases l <;> rfl
    have h2 : (2 : Fin 3).removeNth ![X i x, X j x, X k x] = ![X i x, X j x] := by
      ext l; fin_cases l <;> rfl
    rw [exteriorDerivative_eq_uncurryFin_leviCivita g α x,
      uncurryFin_apply, Fin.sum_univ_three]
    simp only [h0, h1, h2, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, sub_eq_add_neg]
    norm_num [C]
  have hv : (fun z => X (![i, j, k] z) x) = ![X i x, X j x, X k x] := by
    ext z; fin_cases z <;> rfl
  change exteriorDerivative α x (fun z => X (![i, j, k] z) x) = _
  rw [hv, hext, alternating_two g X hframe horth, alternating_two g X hframe horth,
    alternating_two g X hframe horth]
  have hs (u v w : ι) :
      (∑ a, G u v a * formCoefficient X α ![w, a] x) =
        -∑ a, G u v a * formCoefficient X α ![a, w] x := by
    simp only [pair_swap X α x w, mul_neg, Finset.sum_neg_distrib]
  change _ - (∑ a, G i j a * formCoefficient X α ![a, k] x) -
      (∑ a, G i k a * formCoefficient X α ![j, a] x) -
      (_ - (∑ a, G j i a * formCoefficient X α ![a, k] x) -
        (∑ a, G j k a * formCoefficient X α ![i, a] x)) +
      (_ - (∑ a, G k i a * formCoefficient X α ![a, j] x) -
        (∑ a, G k j a * formCoefficient X α ![i, a] x)) = _
  rw [hs i k j, hs j k i, hs k j i]
  have ht (u v a : ι) : formCoefficient X (frameTorsionForm g X a) ![u, v] x =
      -(G u v a - G v u a) := by linarith [hG u v a]
  simp only [ht, neg_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  abel

variable [CompactSpace M]
include hframe horth in
/-- Differentiating an actual constant-mode two-form is the exact torsion slot action. -/
theorem exteriorDerivative_meanProjection_two_coefficient
    (u : FormL2 g 2) (i j k : ι) (x : M) :
    formCoefficient X
      (exteriorDerivative (frameMeanProjection g X hframe horth 2 u)) ![i, j, k] x =
      ∑ a, (formCoefficient X (frameTorsionForm g X a) ![i, j] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, k] x -
        formCoefficient X (frameTorsionForm g X a) ![i, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, j] x +
        formCoefficient X (frameTorsionForm g X a) ![j, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, i] x) := by
  let z := frameMeanProjection g X hframe horth 2 u
  have hc (v : Fin 2 → ι) : formCoefficient X z v =
      ContMDiffMap.const (formCoefficient X z v x) := by
    ext y
    exact formCoefficient_frameMeanProjection_const g X hframe horth u v y x
  have hd (i : ι) (v : Fin 2 → ι) : directionalDerivative (X i) (formCoefficient X z v) x = 0 := by
    rw [hc]
    change mfderiv I 𝓘(ℝ) (fun _ : M => formCoefficient X z v x) x (X i x) = 0
    rw [mfderiv_const]
    rfl
  rw [exteriorDerivative_two_coefficient_eq_frameTorsion g X hframe horth]
  change _ - _ + _ + _ = _
  rw [hd, hd, hd, sub_self, zero_add, zero_add]

include hframe horth in
private theorem mean_d_mean (u : FormL2 g 2) (i j k : ι) (x : M) :
    formCoefficient X (frameMeanProjection g X hframe horth 3 (toFormL2 g 3
      (exteriorDerivative (frameMeanProjection g X hframe horth 2 u)))) ![i, j, k] x =
      ∑ a, (formCoefficient X (frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, k] x -
        formCoefficient X (frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (frameTorsionForm g X a))) ![i, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, j] x +
        formCoefficient X (frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (frameTorsionForm g X a))) ![j, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, i] x) := by
  let z := frameMeanProjection g X hframe horth 2 u
  have hc : formCoefficient X (exteriorDerivative z) ![i, j, k] =
      ∑ a, (formCoefficient X z ![a, k] x • formCoefficient X (frameTorsionForm g X a) ![i, j] -
        formCoefficient X z ![a, j] x • formCoefficient X (frameTorsionForm g X a) ![i, k] +
        formCoefficient X z ![a, i] x • formCoefficient X (frameTorsionForm g X a) ![j, k]) := by
    ext y
    change _ = (ContMDiffMap.evalRingHom y) _
    rw [_root_.map_sum]
    simp only [map_add, map_sub]
    rw [exteriorDerivative_meanProjection_two_coefficient g X hframe horth]
    apply Finset.sum_congr rfl
    intro a _
    change _ = formCoefficient X z ![a, k] x *
        formCoefficient X (frameTorsionForm g X a) ![i, j] y -
      formCoefficient X z ![a, j] x * formCoefficient X (frameTorsionForm g X a) ![i, k] y +
      formCoefficient X z ![a, i] x * formCoefficient X (frameTorsionForm g X a) ![j, k] y
    simp only [formCoefficient_frameMeanProjection_const g X hframe horth u _ y x]
    ring
  rw [formCoefficient_frameMeanProjection_smooth, hc, _root_.map_sum]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Finset.mul_sum,
    formCoefficient_frameMeanProjection_smooth]
  apply Finset.sum_congr rfl
  intro a _
  ring

include hframe horth in
/-- Taking the actual complement cancels the constant torsion part of d of a mean two-form. -/
theorem meanComplement_d_meanProjection_two_coefficient
    (u : FormL2 g 2) (i j k : ι) (x : M) :
    formCoefficient X (frameMeanComplement g X hframe horth 3
      (exteriorDerivative (frameMeanProjection g X hframe horth 2 u))) ![i, j, k] x =
      ∑ a, (formCoefficient X (frameMeanComplement g X hframe horth 2
          (frameTorsionForm g X a)) ![i, j] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, k] x -
        formCoefficient X (frameMeanComplement g X hframe horth 2
          (frameTorsionForm g X a)) ![i, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, j] x +
        formCoefficient X (frameMeanComplement g X hframe horth 2
          (frameTorsionForm g X a)) ![j, k] x *
          formCoefficient X (frameMeanProjection g X hframe horth 2 u) ![a, i] x) := by
  have hc {l : ℕ} (β : DifferentialForm I M l) (v : Fin l → ι) :
      formCoefficient X (frameMeanComplement g X hframe horth l β) v x =
        formCoefficient X β v x - formCoefficient X
          (frameMeanProjection g X hframe horth l (toFormL2 g l β)) v x := by
    change (formCoefficientLinear X l v (β -
      frameMeanProjection g X hframe horth l (toFormL2 g l β))) x = _
    rw [map_sub]
    rfl
  simp only [hc]
  rw [exteriorDerivative_meanProjection_two_coefficient g X hframe horth,
    mean_d_mean g X hframe horth, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
