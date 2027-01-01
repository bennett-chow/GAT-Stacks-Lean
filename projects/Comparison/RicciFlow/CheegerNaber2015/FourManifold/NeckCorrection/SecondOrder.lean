/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.ProductJets
import DifferentialGeometry.Topology.Diffeomorph.Perturbation

/-! A supported equivariant coordinate change with simultaneous control of both derivatives. -/
noncomputable section
open Set Function Metric Filter Manifold
open scoped Topology NNReal ContDiff Manifold
namespace DifferentialGeometry.FourManifold
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "Id" => ContinuousLinearMap.id ℝ E

/-- A displacement smooth only on the overlap gives a global diffeomorphism that realizes
the prescribed change on the middle band. Its second derivative is controlled by both the
first-jet error and the original second-derivative bound. -/
theorem exists_second_order_neck_correction {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) : ∃ C ≥ (1 : ℝ),
    ∀ (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) (f : E → E) (U : Set E) (η ζ : ℝ),
      IsOpen U → (∀ x : E, ‖x‖ ∈ Icc a d → x ∈ U) → ContDiffOn ℝ ∞ f U →
      0 ≤ η → 0 ≤ ζ → C*η < 1 →
      (∀ x : E, ‖x‖ ∈ Icc a d → ‖f x‖ ≤ η ∧ ‖fderiv ℝ f x‖ ≤ η ∧
        ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ζ) →
      (∀ (A : Γ) x, ‖x‖ ∈ Icc a d → f (A.val x) = A.val (f x)) →
      ∃ F : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E,
        (∀ x : E, ‖x‖ ∈ Icc b c → F x = x + f x) ∧ (∀ x : E, ‖x‖ ∉ Icc a d → F x = x) ∧
        (∀ (A : Γ) x, F (A.val x) = A.val (F x)) ∧
        (∀ x, ‖F x - x‖ ≤ η) ∧ (∀ x, ‖fderiv ℝ F x - Id‖ ≤ C*η) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C*η + ζ := by
  obtain ⟨w,B,hB,hw,h01,hinv,hm,hs,hD⟩ := exists_radial_neck_cutoff ha hab hbc hcd
  have hw' : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  obtain ⟨B',hD'⟩ := (isCompact_closedBall (0:E) d).exists_bound_of_continuousOn
    (hw'.continuous_fderiv (by simp)).continuousOn
  let C := 1+2*B+max B' 0
  have hC : 1 ≤ C := by dsimp [C]; linarith [le_max_right B' 0]
  refine ⟨C,hC,?_⟩
  intro Γ f U η ζ ho hU hf hη hζ hsmall hjet heq
  let q (x : E) := w x • f x
  have hoff (x : E) (hx : x ∉ tsupport w) : q =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change w y • f y = 0
    rw [show w y = 0 from hy,zero_smul]
  have smooth : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ tsupport w
    · exact hw.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds (hU _ (hs _ hx))))
    · exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq (hoff x hx)
  have hbound (x : E) : ‖q x‖ ≤ η ∧ ‖fderiv ℝ q x‖ ≤ C*η ∧
      ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ C*η+ζ := by
    by_cases hx : x ∈ tsupport w
    · obtain ⟨hv,h₁,h₂⟩ := hjet x (hs x hx)
      have H := neck_cutoff_product_jets ho (hU x (hs x hx)) hw hf
      have hw₁ : ‖w x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (h01 x).1]; exact (h01 x).2
      have h₂w : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ max B' 0 :=
        (hD' x (by simpa only [mem_closedBall,dist_zero_right] using (hs x hx).2)).trans
          (le_max_left ..)
      refine ⟨?_,H.1.trans ?_,H.2.trans ?_⟩
      · exact (norm_smul (w x) (f x)).le.trans
          ((mul_le_of_le_one_left (norm_nonneg _) hw₁).trans hv)
      · have h := add_le_add (mul_le_mul hw₁ h₁ (norm_nonneg _) zero_le_one)
          (mul_le_mul (hD x hx) hv (norm_nonneg _) hB)
        exact h.trans (by dsimp [C]; nlinarith [mul_nonneg hB hη,mul_nonneg (le_max_right B' 0) hη])
      · have h := add_le_add (add_le_add (mul_le_mul hw₁ h₂ (norm_nonneg _) zero_le_one)
          (mul_le_mul (mul_le_mul_of_nonneg_left (hD x hx) (by norm_num : (0:ℝ) ≤ 2)) h₁
            (norm_nonneg _) (by positivity)))
          (mul_le_mul h₂w hv (norm_nonneg _) (le_max_right B' 0))
        exact h.trans (by dsimp [C]; linarith)
    · have hz := hoff x hx
      have hd := hz.fderiv (𝕜 := ℝ)
      have hz' : fderiv ℝ q =ᶠ[𝓝 x] 0 := by simpa only [fderiv_zero] using hd
      rw [show q x = 0 from hz.self_of_nhds, show fderiv ℝ q x = 0 from hz'.self_of_nhds,
        hz'.fderiv_eq,fderiv_zero,Pi.zero_apply,norm_zero,norm_zero,norm_zero]
      exact ⟨hη,mul_nonneg (zero_le_one.trans hC) hη,by positivity⟩
  let k : ℝ≥0 := ⟨C*η,mul_nonneg (zero_le_one.trans hC) hη⟩
  have hLip : LipschitzWith k q := lipschitzWith_of_nnnorm_fderiv_le
    (smooth.differentiable (by simp)) (fun x => by exact_mod_cast (hbound x).2.1)
  let F := Diffeomorph.addLipschitz smooth hLip (show k < 1 from hsmall)
  have hF (x : E) : F x = x+q x := rfl
  have dF (x : E) : fderiv ℝ F x = Id + fderiv ℝ q x :=
    ((hasFDerivAt_id x).add ((smooth.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hz (x : E) (hx : ‖x‖ ∉ Icc a d) : w x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs x h))).self_of_nhds
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro x hx; simp [hF,q,hm x hx]
  · intro x hx; simp [hF,q,hz x hx]
  · intro A x
    simp only [hF,q,hinv,map_add,map_smul]
    by_cases hx : ‖x‖ ∈ Icc a d
    · rw [heq A x hx]
    · rw [hz x hx,zero_smul,zero_smul]
  · intro x; simpa only [hF,add_sub_cancel_left] using (hbound x).1
  · intro x; simpa only [dF,add_sub_cancel_left] using (hbound x).2.1
  · intro x
    rw [show fderiv ℝ F = fun y => Id + fderiv ℝ q y from funext dF,fderiv_const_add]
    exact (hbound x).2.2

end DifferentialGeometry.FourManifold
