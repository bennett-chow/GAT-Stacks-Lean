/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TriangularEuler.Basic
import RicciFlow.Analysis.ODE.EulerIntegral.Operator

/-! # The Green map as a bounded operator on continuous triples -/

noncomputable section
open Set EulerIntegral

namespace TriangularEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def greenLinear {d : ℝ} (hd : 0 ≤ d) :
    C(Icc (-d) d, E × E × E) →ₗ[ℝ] C(Icc (-d) d, E × E × E) where
  toFun F := ⟨fun s => green (IccExtend (neg_le_self hd) F) s,
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_green_Icc (neg_nonpos.mpr hd) hd F.continuous.Icc_extend'.continuousOn)⟩
  map_add' F G := by
    apply ContinuousMap.ext
    intro s
    apply Prod.ext
    · exact primitive_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd
        F.continuous.Icc_extend'.continuousOn.fst
        G.continuous.Icc_extend'.continuousOn.fst s.property
    · apply Prod.ext
      · exact primitive_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd
          F.continuous.Icc_extend'.continuousOn.snd.fst
          G.continuous.Icc_extend'.continuousOn.snd.fst s.property
      · exact coupled_add_Icc (by norm_num) (neg_nonpos.mpr hd) hd (1 / 2)
          F.continuous.Icc_extend'.continuousOn.snd.snd
          F.continuous.Icc_extend'.continuousOn.snd.fst
          G.continuous.Icc_extend'.continuousOn.snd.snd
          G.continuous.Icc_extend'.continuousOn.snd.fst s.property
  map_smul' c F := by
    apply ContinuousMap.ext
    intro s
    apply Prod.ext
    · exact primitive_smul 0 c (fun t => (IccExtend (neg_le_self hd) F t).1) s
    · apply Prod.ext
      · exact primitive_smul (3 / 2) c (fun t => (IccExtend (neg_le_self hd) F t).2.1) s
      · exact coupled_smul (3 / 2) (1 / 2) c
          (fun t => (IccExtend (neg_le_self hd) F t).2.2)
          (fun t => (IccExtend (neg_le_self hd) F t).2.1) s

private theorem norm_greenLinear_le {d : ℝ} (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E × E × E)) : ‖greenLinear hd F‖ ≤ d * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact (norm_green_le_Icc (neg_nonpos.mpr hd) hd
    (fun t _ => F.norm_coe_le_norm (projIcc (-d) d (neg_le_self hd) t)) s.property).trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr s.property) (norm_nonneg F))

/-- The actual three-row Green operator on the standard space of continuous
triples. This function space is complete whenever the target is complete. -/
def greenCLM {d : ℝ} (hd : 0 ≤ d) :
    C(Icc (-d) d, E × E × E) →L[ℝ] C(Icc (-d) d, E × E × E) :=
  (greenLinear (E := E) hd).mkContinuous d (norm_greenLinear_le (E := E) hd)

/-- Exact evaluation, tying the bundled map to the integral producer. -/
theorem greenCLM_apply {d : ℝ} (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E × E × E)) (s : Icc (-d) d) :
    greenCLM hd F s = green (IccExtend (neg_le_self hd) F) s := rfl

/-- Restricting an original locally continuous forcing and applying the
bundled operator gives its original integral solution, regardless of values outside. -/
theorem greenCLM_apply_restrict {d : ℝ} (hd : 0 ≤ d) {F : ℝ → E × E × E}
    (hF : ContinuousOn F (Icc (-d) d)) (s : Icc (-d) d) :
    greenCLM hd ⟨(Icc (-d) d).domRestrict F,
      continuousOn_iff_continuous_domRestrict.mp hF⟩ s = green F s := by
  apply green_congrOn_Icc (neg_nonpos.mpr hd) hd _ s.property
  intro t ht
  exact IccExtend_of_mem (neg_le_self hd) _ ht

/-- The maximum product norm gives the radius as the operator bound. -/
theorem norm_greenCLM_le {d : ℝ} (hd : 0 ≤ d) : ‖greenCLM (E := E) hd‖ ≤ d :=
  (greenLinear (E := E) hd).mkContinuous_norm_le hd (norm_greenLinear_le (E := E) hd)

/-- The bound is on differences of actual inputs, as required by contraction. -/
theorem norm_greenCLM_sub_le {d : ℝ} (hd : 0 ≤ d)
    (F G : C(Icc (-d) d, E × E × E)) :
    ‖greenCLM hd F - greenCLM hd G‖ ≤ d * ‖F - G‖ := by
  have h : ‖greenCLM hd (F - G)‖ ≤ d * ‖F - G‖ := norm_greenLinear_le hd (F - G)
  simpa only [map_sub] using h

/-- Radius zero gives the zero operator, not an exceptional nonempty-radius assumption. -/
theorem greenCLM_zero_radius : greenCLM (E := E) (d := 0) le_rfl = 0 := by
  exact norm_le_zero_iff.mp (norm_greenCLM_le (E := E) le_rfl)

end TriangularEuler
