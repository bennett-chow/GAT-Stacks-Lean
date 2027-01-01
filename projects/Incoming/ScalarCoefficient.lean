/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarPlane
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Ring

/-! # Initial-current coefficients give the scalar plane tests

All coefficients are twice the evaluation on (v,Jv). Thus χ contributes
a fixed coefficient s, and the positive-time coefficient of ω(t) − A
is the real plane Hessian of φ(t) plus t s. We only differentiate φ(t)
inside the chart and never differentiate the initial potential u.
-/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {f η : E → ℝ}

private theorem scalar_chart_extension (hf : ContDiffOn ℝ ∞ f (interior K))
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ interior K) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ tsupport η, F =ᶠ[𝓝 x] f := by
  obtain ⟨U, hu, hwu, hus, huc⟩ :=
    exists_open_between_and_isCompact_closure (show IsCompact (tsupport η) from hk)
      isOpen_interior hs
  obtain ⟨V, hv, huv, hvs, _⟩ :=
    exists_open_between_and_isCompact_closure huc isOpen_interior hus
  obtain ⟨b, hb, _, he, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure huv
  have ht : tsupport b ⊆ interior K := by rw [tsupport, he]; exact hvs
  refine ⟨fun y => b y * f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport b
    · exact hb.contDiffAt.mul (hf.contDiffAt (isOpen_interior.mem_nhds (ht hx)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change b y = 0 at hy
    rw [hy, zero_mul]
  · intro x hx
    filter_upwards [hu.mem_nhds (hwu hx)] with y hy
    rw [(h1 y).mp (subset_closure hy), one_mul]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Only the support of η needs the positive-time ddᶜ identity. -/
theorem scalar_coefficient_parts (v j : E) (hf : ContDiffOn ℝ ∞ f (interior K))
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ interior K)
    {a : E → ℝ} (ha : ∀ x ∈ tsupport η, a x =
      fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ (fderiv ℝ f) x j j) :
    (∫ x in K, f x * scalarPlane v j η x ∂μ) = ∫ x in K, a x * η x ∂μ := by
  obtain ⟨F, hF, he⟩ := scalar_chart_extension hf hk hs
  have hs' := hs.trans interior_subset
  have hl (x : E) (hx : x ∉ K) : f x * scalarPlane v j η x = 0 := by
    rw [scalarPlane_zero_off v j (fun h => hx (hs' h)), mul_zero]
  have hr (x : E) (hx : x ∉ K) : a x * η x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs' h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  refine Eq.trans ?_ ((scalarPlane_parts (μ := μ) hF hη hk v j).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change f x * scalarPlane v j η x = F x * scalarPlane v j η x
    by_cases hx : x ∈ tsupport η
    · rw [(he x hx).eq_of_nhds]
    rw [scalarPlane_zero_off v j hx, mul_zero, mul_zero]
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change scalarPlane v j F x * η x = a x * η x
    by_cases hx : x ∈ tsupport η
    · rw [ha x hx, scalarPlane_hessian hF, ((he x hx).fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

/-- w is the coefficient of ω(t) − A. The weak initial-current pairing
with η has limit ⟨ddᶜ u, η⟩ in the same real plane convention. -/
theorem scalar_coefficient_limit (v j : E) (hK : IsCompact K)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior K)
    {φ w : ℝ → E → ℝ} {u s : E → ℝ}
    (hu : IntegrableOn u K μ) (hc : ContinuousOn s K)
    (hφ : ∀ᶠ t in 𝓝[>] 0, ContinuousOn (φ t) K ∧ ContDiffOn ℝ ∞ (φ t) (interior K) ∧
      ContinuousOn (w t) K ∧ ∀ x ∈ interior K, w t x =
        fderiv ℝ (fderiv ℝ (φ t)) x v v + fderiv ℝ (fderiv ℝ (φ t)) x j j + t * s x)
    (hw : Tendsto (fun t => ∫ x in K, w t x * η x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in K, u x * scalarPlane v j η x ∂μ))) :
    Tendsto (fun t => (∫ x in K, (φ t x - u x) * scalarPlane v j η x ∂μ) +
      t * ∫ x in K, s x * η x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hk : HasCompactSupport η :=
    hK.of_isClosed_subset (isClosed_tsupport η) (hs.trans interior_subset)
  have hp := (scalarPlane_smooth hη v j).continuous
  obtain ⟨B, hB⟩ := hK.bddAbove_image hp.norm.continuousOn
  have hb : ∀ᵐ x ∂μ.restrict K, ‖scalarPlane v j η x‖ ≤ B :=
    (ae_restrict_mem hK.measurableSet).mono (fun x hx => hB (mem_image_of_mem _ hx))
  have hi := hu.integrable.mul_bdd hp.aestronglyMeasurable hb
  have h := hw.sub_const (∫ x in K, u x * scalarPlane v j η x ∂μ)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hφ] with t ht
  obtain ⟨ht, hd, hwt, he⟩ := ht
  have hparts := scalar_coefficient_parts (μ := μ) v j hd hη hk hs
    (a := fun x => w t x - t * s x) (fun x hx => by rw [he x (hs hx), add_sub_cancel_right])
  have hf : Integrable (fun x => φ t x * scalarPlane v j η x) (μ.restrict K) :=
    (ht.mul hp.continuousOn).integrableOn_compact hK
  have hw' : Integrable (fun x => w t x * η x) (μ.restrict K) :=
    (hwt.mul hη.continuous.continuousOn).integrableOn_compact hK
  have hs' : Integrable (fun x => s x * η x) (μ.restrict K) :=
    (hc.mul hη.continuous.continuousOn).integrableOn_compact hK
  simp only [sub_mul, mul_assoc t] at hparts ⊢
  rw [integral_sub hw' (hs'.const_mul t), integral_const_mul] at hparts
  rw [integral_sub hf hi, hparts]
  ring

end MMPCheck
end
