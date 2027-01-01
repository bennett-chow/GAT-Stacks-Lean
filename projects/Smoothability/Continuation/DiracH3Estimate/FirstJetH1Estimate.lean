import Continuation.DiracFirstJet.Donor.FirstJetImageBound
import Continuation.DiracH3Estimate.SecondMatrixJetBound

/-! Literal fixed-donor differentiated first-jet commutator and its uniform L2 bound.
Source IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
IndexTheory/Index/FirstJetH1Estimate.lean. Only imports/header changed;
no resource override or reference-connection hypothesis is retained or added. -/
noncomputable section
namespace IndexTheory.Index.FirstJetH1Estimate
open MeasureTheory Filter Set
open FirstOrderGraphMollification FirstOrderSmoothCommutator FirstOrderJetEstimate
open scoped ContDiff Topology
variable {n : ℕ} {V W ι : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A further derivative of the actual commutator retains all coefficient
terms. No derivative of a nonsmooth input or desired bound is assumed. -/
theorem derivative_firstJet_expression
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ContDiff ℝ ∞ b)
    {u : E → V} (hu : ContDiff ℝ ∞ u) (r w x : E) :
    fderiv ℝ (firstOrder a b v (fun y => fderiv ℝ u y r)) x w =
      fderiv ℝ (fun y => fderiv ℝ (firstOrder a b v u) y r) x w -
      (∑ j, ((fderiv ℝ (a j) x r) (fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w) +
        (fderiv ℝ (fun y => fderiv ℝ (a j) y r) x w) (fderiv ℝ u x (v j)))) -
      ((fderiv ℝ b x r) (fderiv ℝ u x w) +
        (fderiv ℝ (fun y => fderiv ℝ b y r) x w) (u x)) := by
  have hdu (z : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y z) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hda (j : ι) : ContDiff ℝ ∞ (fun y => fderiv ℝ (a j) y r) :=
    ((ha j).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdb : ContDiff ℝ ∞ (fun y => fderiv ℝ b y r) :=
    (hb.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hPu := contDiff_firstOrder a b v ha hb hu
  have hdPu : ContDiff ℝ ∞ (fun y => fderiv ℝ (firstOrder a b v u) y r) :=
    (hPu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have ht (j : ι) : DifferentiableAt ℝ
      (fun y => (fderiv ℝ (a j) y r) (fderiv ℝ u y (v j))) x :=
    ((hda j).clm_apply (hdu (v j))).differentiable (by simp) x
  have hs : DifferentiableAt ℝ
      (fun y => ∑ j, (fderiv ℝ (a j) y r) (fderiv ℝ u y (v j))) x :=
    DifferentiableAt.fun_sum fun j _ => ht j
  have he : firstOrder a b v (fun y => fderiv ℝ u y r) =
      fun y => fderiv ℝ (firstOrder a b v u) y r -
        (∑ j, (fderiv ℝ (a j) y r) (fderiv ℝ u y (v j))) -
          (fderiv ℝ b y r) (u y) := by
    funext y
    exact firstOrder_derivative a b v (fun j => (ha j).differentiable (by simp) y)
      (hb.differentiable (by simp) y) hu.contDiffAt r
  have hdiff : DifferentiableAt ℝ (fun y =>
      fderiv ℝ (firstOrder a b v u) y r -
        (∑ j, (fderiv ℝ (a j) y r) (fderiv ℝ u y (v j)))) x :=
    (hdPu.differentiable (by simp) x).sub hs
  rw [he, fderiv_fun_sub hdiff
    ((hdb.clm_apply hu).differentiable (by simp) x),
    fderiv_fun_sub (hdPu.differentiable (by simp) x) hs,
    fderiv_fun_sum (u := Finset.univ) (fun j _ => ht j),
    fderiv_clm_apply (hdb.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp_rw [fderiv_clm_apply ((hda _).differentiable (by simp) x)
    ((hdu _).differentiable (by simp) x)]
  simp only [sub_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-- Direct L2 control of one derivative of P applied to a first derivative.
Only second derivatives of u and of Pu occur. The constant is produced from
fixed compact coefficient fields before the smooth compact input. -/
theorem exists_firstJet_image_derivative_bound
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (r w : E)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (fun x => fderiv ℝ
        (firstOrder a b v (fun y => fderiv ℝ u y r)) x w) 2 volume).toReal ≤
      B * ((eLpNorm u 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ u x w) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b v u) y r) x w)
          2 volume).toReal +
        ∑ j, ((eLpNorm (fun x => fderiv ℝ u x (v j)) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w) 2 volume).toReal)) := by
  classical
  choose K hK hk using fun j => SecondMatrixProduct.exists_secondJet_bound (a j) (ha j) (hac j) r w
  obtain ⟨K₀,hK₀,hk₀⟩ := SecondMatrixProduct.exists_secondJet_bound b hb hbc r w
  let B := 1 + K₀ + ∑ j, K j
  have hsumK : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK j
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hKb : K₀ ≤ B := by dsimp only [B]; linarith
  have hKa (j : ι) : K j ≤ B := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hK k) (Finset.mem_univ j)
    dsimp only [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro u hu huc
  have hdu (z : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y z) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hduL (z : E) : MemLp (fun y => fderiv ℝ u y z) 2 volume :=
    (hdu z).continuous.memLp_of_hasCompactSupport (huc.fderiv_apply ℝ z)
  have hdduL (z : E) : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y z) x w) 2 volume :=
    (((hdu z).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((huc.fderiv_apply ℝ z).fderiv_apply ℝ w)
  have hum : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hPu := contDiff_firstOrder a b v ha hb hu
  have hPuc : HasCompactSupport (firstOrder a b v u) :=
    huc.of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v u)
  have hdPu : ContDiff ℝ ∞ (fun y => fderiv ℝ (firstOrder a b v u) y r) :=
    (hPu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hmain : MemLp
      (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b v u) y r) x w) 2 volume :=
    ((hdPu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hPuc.fderiv_apply ℝ r).fderiv_apply ℝ w)
  have hPduc : HasCompactSupport (firstOrder a b v (fun y => fderiv ℝ u y r)) :=
    (huc.fderiv_apply ℝ r).of_isClosed_subset (isClosed_tsupport _)
      (SupportedMollification.tsupport_firstOrder_subset a b v _)
  have hout : MemLp
      (fun x => fderiv ℝ (firstOrder a b v (fun y => fderiv ℝ u y r)) x w) 2 volume :=
    (((contDiff_firstOrder a b v ha hb (hdu r)).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        (hPduc.fderiv_apply ℝ w)
  let f : Fin 2 × Option ι → E → ℝ := fun i => match i.2 with
    | none => if i.1 = 0 then fun x => ‖fderiv ℝ u x w‖ else
      fun x => ‖fderiv ℝ (fun y => fderiv ℝ (firstOrder a b v u) y r) x w‖
    | some j => if i.1 = 0 then fun x => ‖fderiv ℝ u x (v j)‖ else
      fun x => ‖fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w‖
  have hfm (i : Fin 2 × Option ι) : MemLp (f i) 2 volume := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> cases j
    · exact (hduL w).norm
    · exact (hduL _).norm
    · exact hmain.norm
    · exact (hdduL _).norm
  have hpoint (x : E) :
      ‖fderiv ℝ (firstOrder a b v (fun y => fderiv ℝ u y r)) x w‖ ≤
        B * (‖‖u x‖‖ + ∑ i, ‖f i x‖) := by
    rw [derivative_firstJet_expression a b v ha hb hu r w]
    have hj (j : ι) :
        ‖(fderiv ℝ (a j) x r) (fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w) +
          (fderiv ℝ (fun y => fderiv ℝ (a j) y r) x w) (fderiv ℝ u x (v j))‖ ≤
        B * (‖fderiv ℝ u x (v j)‖ + ‖fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w‖) := by
      have h₁ := ((fderiv ℝ (a j) x r).le_opNorm (fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w)).trans
        (mul_le_mul_of_nonneg_right ((hk j x).2.1.trans (hKa j)) (norm_nonneg _))
      have h₂ := ((fderiv ℝ (fun y => fderiv ℝ (a j) y r) x w).le_opNorm (fderiv ℝ u x (v j))).trans
        (mul_le_mul_of_nonneg_right ((hk j x).2.2.2.trans (hKa j)) (norm_nonneg _))
      exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
    have hjb : ‖(fderiv ℝ b x r) (fderiv ℝ u x w) +
        (fderiv ℝ (fun y => fderiv ℝ b y r) x w) (u x)‖ ≤
        B * (‖u x‖ + ‖fderiv ℝ u x w‖) := by
      have h₁ := ((fderiv ℝ b x r).le_opNorm (fderiv ℝ u x w)).trans
        (mul_le_mul_of_nonneg_right ((hk₀ x).2.1.trans hKb) (norm_nonneg _))
      have h₂ := ((fderiv ℝ (fun y => fderiv ℝ b y r) x w).le_opNorm (u x)).trans
        (mul_le_mul_of_nonneg_right ((hk₀ x).2.2.2.trans hKb) (norm_nonneg _))
      exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
    have hjs := (norm_sum_le (s := Finset.univ) (fun j =>
      (fderiv ℝ (a j) x r) (fderiv ℝ (fun y => fderiv ℝ u y (v j)) x w) +
      (fderiv ℝ (fun y => fderiv ℝ (a j) y r) x w) (fderiv ℝ u x (v j)))).trans
        (Finset.sum_le_sum fun j _ => hj j)
    rw [← Finset.mul_sum] at hjs
    have hm := mul_le_mul_of_nonneg_right hB1
      (norm_nonneg (fderiv ℝ (fun y => fderiv ℝ (firstOrder a b v u) y r) x w))
    rw [one_mul] at hm
    have hnorm := (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hm hjs)) hjb)
    apply hnorm.trans_eq
    simp only [f,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Fintype.sum_option,Fin.isValue,Fin.succ_ne_zero,ite_true,ite_false,norm_norm,add_zero]
    rw [Finset.sum_add_distrib]
    ring
  have hh := Spin4.DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    hB hout.aestronglyMeasurable hum.norm hfm hpoint
  simp only [f,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fintype.sum_option,Fin.isValue,Fin.succ_ne_zero,ite_true,ite_false,add_zero] at hh
  rw [eLpNorm_norm _ hum.aestronglyMeasurable,eLpNorm_norm _ (hduL w).aestronglyMeasurable,
    eLpNorm_norm _ hmain.aestronglyMeasurable] at hh
  simp_rw [eLpNorm_norm _ (hduL _).aestronglyMeasurable,
    eLpNorm_norm _ (hdduL _).aestronglyMeasurable] at hh
  convert hh using 1
  rw [Finset.sum_add_distrib]
  ring

end IndexTheory.Index.FirstJetH1Estimate
