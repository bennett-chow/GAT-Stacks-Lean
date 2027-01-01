/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Abel

/-! # First derivatives of a weighted update under a coordinate change

The same composed map and literal weighted comparator satisfy the exact
chain/product calculation and its operator-norm bound. The center error and
subpartition term remain explicit. Cutoff derivatives are measured in fixed
coordinates. Actual chart-domain and geometric bounds are separate inputs
to subsequent applications. Source: Chow--Jiang--Naber, Chapter6, V189.
-/

noncomputable section

open scoped BigOperators

namespace WeightedTransition

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_weighted_update_apply
    (s : Finset ι) (a : ι → E → ℝ) (p : ι → E → E) (x v : E)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (p i) x) :
    fderiv ℝ (fun y => y + ∑ i ∈ s, a i y • (p i y - y)) x v =
      (1 - ∑ i ∈ s, a i x) • v +
        ∑ i ∈ s, ((fderiv ℝ (a i) x v) • (p i x - x) +
          a i x • fderiv ℝ (p i) x v) := by
  have hterm (i : ι) (hi : i ∈ s) :
      DifferentiableAt ℝ (fun y => a i y • (p i y - y)) x :=
    (ha i hi).smul ((hp i hi).sub differentiableAt_fun_id)
  have hD (i : ι) (hi : i ∈ s) :
      fderiv ℝ (fun y => a i y • (p i y - y)) x v =
        a i x • (fderiv ℝ (p i) x v - v) +
          (fderiv ℝ (a i) x v) • (p i x - x) := by
    have hsub : DifferentiableAt ℝ (fun y : E => p i y - y) x :=
      (hp i hi).sub differentiableAt_fun_id
    rw [fderiv_fun_smul (ha i hi) hsub,
      fderiv_fun_sub (f := p i) (g := fun y : E => y)
        (hp i hi) differentiableAt_fun_id]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
      fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hexpand :
      fderiv ℝ (fun y => y + ∑ i ∈ s, a i y • (p i y - y)) x v =
        v + ∑ i ∈ s, (a i x • (fderiv ℝ (p i) x v - v) +
          (fderiv ℝ (a i) x v) • (p i x - x)) := by
    rw [fderiv_fun_add differentiableAt_fun_id (DifferentiableAt.fun_sum hterm),
      fderiv_fun_sum hterm]
    simp only [add_apply, sum_apply, fderiv_fun_id, ContinuousLinearMap.id_apply]
    congr 1
    exact Finset.sum_congr rfl hD
  rw [hexpand]
  simp only [smul_sub, sub_smul, one_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_smul]
  abel

/-- Exact first-order commutator for the literal weighted comparator and the
same map transported by `G` and `Gamma`. In a chart application `Gamma` is the
inverse transition; the exact algebra only requires `Gamma z = 0` and `G 0 = z`.
The center error is retained explicitly and is not assumed to vanish. -/
private theorem fderiv_transition_weighted_update_sub
    (s : Finset ι) (a : ι → E → ℝ) (p : ι → E → E)
    (G Gamma S : E → E) (z : E)
    (hGamma0 : Gamma z = 0) (hG0 : G 0 = z)
    (hGamma : DifferentiableAt ℝ Gamma z)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) 0)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (p i) 0)
    (hGp : ∀ i ∈ s, DifferentiableAt ℝ G (p i 0))
    (hS : DifferentiableAt ℝ S 0)
    (hS0 : S 0 = ∑ i ∈ s, a i 0 • p i 0)
    (hGbar : DifferentiableAt ℝ G (∑ i ∈ s, a i 0 • p i 0)) :
    let ybar := ∑ i ∈ s, a i 0 • p i 0
    let K := fderiv ℝ G ybar
    let H := fderiv ℝ Gamma z
    let theta := ∑ i ∈ s, a i 0
    let sigma := fun x => x + ∑ i ∈ s, a i x • (p i x - x)
    let sigmaB := fun x => x + ∑ i ∈ s,
      a i (Gamma x) • (G (p i (Gamma x)) - x)
    let SB := fun x => G (S (Gamma x))
    fderiv ℝ SB z - fderiv ℝ sigmaB z =
      K.comp ((fderiv ℝ S 0 - fderiv ℝ sigma 0).comp H) +
        (1 - theta) • (K.comp H - ContinuousLinearMap.id ℝ E) +
        (∑ i ∈ s, (fderiv ℝ (fun x => a i (Gamma x)) z).smulRight
          (K (p i 0) - (G (p i 0) - G 0))) +
        ∑ i ∈ s, a i 0 • ((K - fderiv ℝ G (p i 0)).comp
          ((fderiv ℝ (p i) 0).comp H)) := by
  let ybar := ∑ i ∈ s, a i 0 • p i 0
  let K := fderiv ℝ G ybar
  let H := fderiv ℝ Gamma z
  let aB := fun i x => a i (Gamma x)
  let pB := fun i x => G (p i (Gamma x))
  let sigma := fun x => x + ∑ i ∈ s, a i x • (p i x - x)
  let sigmaB := fun x => x + ∑ i ∈ s, aB i x • (pB i x - x)
  let SB := fun x => G (S (Gamma x))
  have haAt (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (a i) (Gamma z) := by
    rw [hGamma0]
    exact ha i hi
  have hpAt (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (p i) (Gamma z) := by
    rw [hGamma0]
    exact hp i hi
  have hGpAt (i : ι) (hi : i ∈ s) :
      DifferentiableAt ℝ G (p i (Gamma z)) := by
    rw [hGamma0]
    exact hGp i hi
  have haB (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (aB i) z :=
    (haAt i hi).comp z hGamma
  have hpB (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (pB i) z :=
    (hGpAt i hi).comp z ((hpAt i hi).comp z hGamma)
  have hdaB (i : ι) (hi : i ∈ s) (v : E) :
      fderiv ℝ (aB i) z v = fderiv ℝ (a i) 0 (H v) := by
    change fderiv ℝ (a i ∘ Gamma) z v = _
    rw [fderiv_comp z (haAt i hi) hGamma, hGamma0]
    rfl
  have hdpB (i : ι) (hi : i ∈ s) (v : E) :
      fderiv ℝ (pB i) z v =
        fderiv ℝ G (p i 0) (fderiv ℝ (p i) 0 (H v)) := by
    change fderiv ℝ (G ∘ (p i ∘ Gamma)) z v = _
    rw [fderiv_comp z (hGpAt i hi) ((hpAt i hi).comp z hGamma),
      fderiv_comp z (hpAt i hi) hGamma]
    change fderiv ℝ G (p i (Gamma z)) (fderiv ℝ (p i) (Gamma z) (H v)) = _
    rw [hGamma0]
  have hSAt : DifferentiableAt ℝ S (Gamma z) := by rw [hGamma0]; exact hS
  have hGAt : DifferentiableAt ℝ G (S (Gamma z)) := by
    rw [hGamma0, hS0]
    exact hGbar
  have hDSB (v : E) : fderiv ℝ SB z v = K (fderiv ℝ S 0 (H v)) := by
    change fderiv ℝ (G ∘ (S ∘ Gamma)) z v = _
    rw [fderiv_comp z hGAt (hSAt.comp z hGamma),
      fderiv_comp z hSAt hGamma]
    change fderiv ℝ G (S (Gamma z)) (fderiv ℝ S (Gamma z) (H v)) =
      fderiv ℝ G (∑ i ∈ s, a i 0 • p i 0) (fderiv ℝ S 0 (H v))
    rw [hGamma0, hS0]
  have hDsig (v : E) : fderiv ℝ sigma 0 (H v) =
      (1 - ∑ i ∈ s, a i 0) • H v +
        ∑ i ∈ s, ((fderiv ℝ (aB i) z v) • p i 0 +
          a i 0 • fderiv ℝ (p i) 0 (H v)) := by
    rw [fderiv_weighted_update_apply s a p 0 (H v) ha hp]
    simp only [sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdaB i hi]
  have hDsigB (v : E) : fderiv ℝ sigmaB z v =
      (1 - ∑ i ∈ s, a i 0) • v +
        ∑ i ∈ s, ((fderiv ℝ (aB i) z v) • (G (p i 0) - G 0) +
          a i 0 • fderiv ℝ G (p i 0) (fderiv ℝ (p i) 0 (H v))) := by
    rw [fderiv_weighted_update_apply s aB pB z v haB hpB]
    simp only [aB, pB, hGamma0]
    rw [hG0]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show fderiv ℝ (fun x => G (p i (Gamma x))) z v =
      fderiv ℝ G (p i 0) (fderiv ℝ (p i) 0 (H v)) from hdpB i hi v]
  dsimp only
  change fderiv ℝ SB z - fderiv ℝ sigmaB z = _
  ext v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  rw [hDSB, hDsigB, hDsig]
  dsimp only [K, H, ybar, aB]
  simp only [map_sub, map_add, map_smul, map_sum, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

/-- The operator-norm consequence of the actual chain/product calculation.
The four contributions are the transported center error, the subpartition
identity term, the fixed-coordinate cutoff term, and the endpoint derivative
term. Every quantity is an actual derivative or value of the supplied maps. -/
theorem norm_fderiv_transition_weighted_update_sub_le
    (s : Finset ι) (a : ι → E → ℝ) (p : ι → E → E)
    (G Gamma S : E → E) (z : E)
    (hGamma0 : Gamma z = 0) (hG0 : G 0 = z)
    (hGamma : DifferentiableAt ℝ Gamma z)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) 0)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (p i) 0)
    (hGp : ∀ i ∈ s, DifferentiableAt ℝ G (p i 0))
    (hS : DifferentiableAt ℝ S 0)
    (hS0 : S 0 = ∑ i ∈ s, a i 0 • p i 0)
    (hGbar : DifferentiableAt ℝ G (∑ i ∈ s, a i 0 • p i 0)) :
    let ybar := ∑ i ∈ s, a i 0 • p i 0
    let K := fderiv ℝ G ybar
    let H := fderiv ℝ Gamma z
    let theta := ∑ i ∈ s, a i 0
    let sigma := fun x => x + ∑ i ∈ s, a i x • (p i x - x)
    let sigmaB := fun x => x + ∑ i ∈ s,
      a i (Gamma x) • (G (p i (Gamma x)) - x)
    let SB := fun x => G (S (Gamma x))
    ‖fderiv ℝ SB z - fderiv ℝ sigmaB z‖ ≤
      ‖K‖ * ‖fderiv ℝ S 0 - fderiv ℝ sigma 0‖ * ‖H‖ +
        |1 - theta| * ‖K.comp H - ContinuousLinearMap.id ℝ E‖ +
        (∑ i ∈ s, ‖fderiv ℝ (fun x => a i (Gamma x)) z‖ *
          ‖K (p i 0) - (G (p i 0) - G 0)‖) +
        ∑ i ∈ s, |a i 0| * ‖K - fderiv ℝ G (p i 0)‖ *
          ‖(fderiv ℝ (p i) 0).comp H‖ := by
  dsimp only
  rw [fderiv_transition_weighted_update_sub s a p G Gamma S z
    hGamma0 hG0 hGamma ha hp hGp hS hS0 hGbar]
  let K := fderiv ℝ G (∑ i ∈ s, a i 0 • p i 0)
  let H := fderiv ℝ Gamma z
  let sigma := fun x => x + ∑ i ∈ s, a i x • (p i x - x)
  let C := fderiv ℝ S 0 - fderiv ℝ sigma 0
  have hcenter : ‖K.comp (C.comp H)‖ ≤ ‖K‖ * ‖C‖ * ‖H‖ := by
    calc
      _ ≤ ‖K‖ * ‖C.comp H‖ := K.opNorm_comp_le _
      _ ≤ ‖K‖ * (‖C‖ * ‖H‖) :=
        mul_le_mul_of_nonneg_left (C.opNorm_comp_le H) (norm_nonneg K)
      _ = _ := (mul_assoc _ _ _).symm
  have hcut :
      ‖∑ i ∈ s, (fderiv ℝ (fun x => a i (Gamma x)) z).smulRight
        (K (p i 0) - (G (p i 0) - G 0))‖ ≤
      ∑ i ∈ s, ‖fderiv ℝ (fun x => a i (Gamma x)) z‖ *
        ‖K (p i 0) - (G (p i 0) - G 0)‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖(fderiv ℝ (fun x => a i (Gamma x)) z).smulRight
          (K (p i 0) - (G (p i 0) - G 0))‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun _ _ => ContinuousLinearMap.norm_smulRight_apply _ _
  have hend :
      ‖∑ i ∈ s, a i 0 • ((K - fderiv ℝ G (p i 0)).comp
        ((fderiv ℝ (p i) 0).comp H))‖ ≤
      ∑ i ∈ s, |a i 0| * ‖K - fderiv ℝ G (p i 0)‖ *
        ‖(fderiv ℝ (p i) 0).comp H‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i 0 • ((K - fderiv ℝ G (p i 0)).comp
          ((fderiv ℝ (p i) 0).comp H))‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _hi => by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ |a i 0| * (‖K - fderiv ℝ G (p i 0)‖ *
              ‖(fderiv ℝ (p i) 0).comp H‖) :=
            mul_le_mul_of_nonneg_left
              ((K - fderiv ℝ G (p i 0)).opNorm_comp_le _) (abs_nonneg _)
          _ = _ := (mul_assoc _ _ _).symm
  have hid : ‖(1 - ∑ i ∈ s, a i 0) • (K.comp H - ContinuousLinearMap.id ℝ E)‖ =
      |1 - ∑ i ∈ s, a i 0| * ‖K.comp H - ContinuousLinearMap.id ℝ E‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  exact norm_add₄_le.trans
    (add_le_add (add_le_add (add_le_add hcenter hid.le) hcut) hend)

end WeightedTransition

end
