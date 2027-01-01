/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Cutoff
import DifferentialGeometry.Topology.Diffeomorph.Perturbation

/-! Extend an equivariant transition from a middle annulus to an ambient diffeomorphism. -/
noncomputable section
open Set Function Metric Filter Manifold
open scoped Topology NNReal ContDiff Manifold
namespace DifferentialGeometry.FourManifold
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "Id" => ContinuousLinearMap.id ℝ E

/-- Multiplying the local displacement by a supported cutoff gives a global smooth
perturbation. No derivative of the transition outside the cutoff support is needed. -/
private theorem cutoff_displacement (w : E → ℝ) (T : E → E) (hw : ContDiff ℝ ∞ w)
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hw₁ : ∀ x, w x ∈ Icc 0 1)
    (hdw : ∀ x ∈ tsupport w, ‖fderiv ℝ w x‖ ≤ C)
    (ht : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ T x ∧
      ‖T x - x‖ ≤ e ∧ ‖fderiv ℝ T x - Id‖ ≤ e) :
    let b := fun x => w x • (T x - x)
    ContDiff ℝ ∞ b ∧ (∀ x, ‖b x‖ ≤ e) ∧ ∀ x, ‖fderiv ℝ b x‖ ≤ (1+C)*e := by
  let b := fun x => w x • (T x - x)
  have off (x : E) (hx : x ∉ tsupport w) : b =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change w y • (T y-y) = 0
    rw [show w y = 0 from hy,zero_smul]
  have smooth : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ tsupport w
    · exact hw.contDiffAt.smul ((ht x hx).1.sub contDiffAt_id)
    · exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq (off x hx)
  refine ⟨smooth,?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport w
    · change ‖w x • (T x - x)‖ ≤ e
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw₁ x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ x).2).trans (ht x hx).2.1
    · change ‖b x‖ ≤ e
      simpa only [(off x hx).self_of_nhds,Pi.zero_apply,norm_zero] using he
  · intro x
    by_cases hx : x ∈ tsupport w
    · obtain ⟨hT,hval,hder⟩ := ht x hx
      have ds := hT.differentiableAt (by simp)
      have ds' : DifferentiableAt ℝ (fun y => T y-y) x := ds.sub differentiableAt_id
      change ‖fderiv ℝ (fun y => w y • (T y-y)) x‖ ≤ _
      rw [fderiv_fun_smul (hw.differentiable (by simp) x) ds']
      apply (norm_add_le _ _).trans
      have hsub : fderiv ℝ (fun y => T y-y) x = fderiv ℝ T x - Id :=
        (ds.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw₁ x).1,
        ContinuousLinearMap.norm_smulRight_apply,hsub]
      calc
        _ ≤ 1 * e + C * e :=
          add_le_add (mul_le_mul (hw₁ x).2 hder (norm_nonneg _) zero_le_one)
            (mul_le_mul (hdw x hx) hval (norm_nonneg _) hC)
        _ = _ := by ring
    · change ‖fderiv ℝ b x‖ ≤ _
      rw [(off x hx).fderiv_eq,fderiv_zero,Pi.zero_apply,norm_zero]
      exact mul_nonneg (by linarith) he

/-- Every sufficiently close smooth equivariant overlap map agrees on the middle annulus
with a global equivariant diffeomorphism. The diffeomorphism is the identity off the larger
band. Displacement and first-derivative bounds apply on all of Euclidean four-space. -/
theorem exists_equivariant_neck_correction {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ K ≥ (1 : ℝ), ∀ (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) (T : E → E) (e : ℝ), 0 ≤ e → K*e < 1 →
    (∀ x : E, ‖x‖ ∈ Icc a d →
      ContDiffAt ℝ ∞ T x ∧ ‖T x - x‖ ≤ e ∧ ‖fderiv ℝ T x - Id‖ ≤ e) →
    (∀ (A : Γ) x, ‖x‖ ∈ Icc a d → T (A.val x) = A.val (T x)) →
    ∃ F : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E,
      (∀ x : E, ‖x‖ ∈ Icc b c → F x = T x) ∧ (∀ x : E, ‖x‖ ∉ Icc a d → F x = x) ∧
      (∀ (A : Γ) x, F (A.val x) = A.val (F x)) ∧
      (∀ x, ‖F x - x‖ ≤ e) ∧ ∀ x, ‖fderiv ℝ F x - Id‖ ≤ K*e := by
  obtain ⟨w,C,hC,hw,h01,hinv,hm,hs,hd⟩ := exists_radial_neck_cutoff ha hab hbc hcd
  refine ⟨1+C,by linarith,?_⟩
  intro Γ T e he hsmall ht heq
  let b' := fun x => w x • (T x - x)
  obtain ⟨hb,hv,hD⟩ := cutoff_displacement w T hw hC he h01 hd (fun x hx => ht x (hs x hx))
  let K : ℝ≥0 := ⟨(1+C)*e,mul_nonneg (by linarith) he⟩
  have hLip : LipschitzWith K b' := lipschitzWith_of_nnnorm_fderiv_le
    (hb.differentiable (by simp)) (fun x => by exact_mod_cast hD x)
  let F := Diffeomorph.addLipschitz hb hLip (show K < 1 from hsmall)
  have hF (x : E) : F x = x+b' x := rfl
  have hz (x : E) (hx : ‖x‖ ∉ Icc a d) : w x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs x h))).self_of_nhds
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hF,show b' x = T x - x by simp [b',hm x hx]]
    abel
  · intro x hx
    simp [hF,b',hz x hx]
  · intro A x
    simp only [hF,b',hinv,map_add,map_smul,map_sub]
    by_cases h : ‖x‖ ∈ Icc a d
    · rw [heq A x h]
    · rw [hz x h,zero_smul,zero_smul]
  · intro x
    simpa only [hF,add_sub_cancel_left] using hv x
  · intro x
    have dF : fderiv ℝ F x = Id + fderiv ℝ b' x :=
      (hasFDerivAt_id x |>.add ((hb.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [dF,add_sub_cancel_left]
    exact hD x

end DifferentialGeometry.FourManifold
