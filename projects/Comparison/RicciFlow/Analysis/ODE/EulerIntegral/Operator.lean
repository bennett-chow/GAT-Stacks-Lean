/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Linear
import Mathlib.Topology.ContinuousMap.Compact

/-! # Continuous linear Euler operators on a compact interval -/

noncomputable section
open Set

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def averageLinear {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    C(Icc (-d) d, E) →ₗ[ℝ] C(Icc (-d) d, E) where
  toFun F := ⟨fun s => average l (IccExtend (neg_le_self hd) F) s,
    (continuous_average hl F.continuous.Icc_extend').comp continuous_subtype_val⟩
  map_add' F G := by
    ext s
    exact average_add_Icc hl (neg_nonpos.mpr hd) hd
      F.continuous.Icc_extend'.continuousOn G.continuous.Icc_extend'.continuousOn s.property
  map_smul' c F := by
    ext s
    exact average_smul l c (IccExtend (neg_le_self hd) F) s

private theorem norm_averageLinear_le {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E)) : ‖averageLinear hl hd F‖ ≤ (l + 1)⁻¹ * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have h := norm_average_le_Icc hl (neg_nonpos.mpr hd) hd
    (F := IccExtend (neg_le_self hd) F)
    (fun t _ => F.norm_coe_le_norm (projIcc (-d) d (neg_le_self hd) t)) s.property
  simpa only [averageLinear, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    div_eq_mul_inv, mul_comm] using h

/-- The actual weighted average, bundled with its exact linear laws and
continuity in the sup norm on the protected interval. -/
def averageCLM {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    C(Icc (-d) d, E) →L[ℝ] C(Icc (-d) d, E) :=
  (averageLinear (E := E) hl hd).mkContinuous (l + 1)⁻¹ (norm_averageLinear_le (E := E) hl hd)

/-- Evaluation of the bundled average uses the canonical clamped extension. -/
theorem averageCLM_apply {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E)) (s : Icc (-d) d) :
    averageCLM hl hd F s = average l (IccExtend (neg_le_self hd) F) s := rfl

/-- Sharp upper bound for the average operator in the standard sup norm. -/
theorem norm_averageCLM_le {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    ‖averageCLM (E := E) hl hd‖ ≤ (l + 1)⁻¹ :=
  (averageLinear (E := E) hl hd).mkContinuous_norm_le (by positivity)
    (norm_averageLinear_le (E := E) hl hd)

private def primitiveLinear {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    C(Icc (-d) d, E) →ₗ[ℝ] C(Icc (-d) d, E) where
  toFun F := ⟨fun s => primitive l (IccExtend (neg_le_self hd) F) s,
    (continuous_primitive hl F.continuous.Icc_extend').comp continuous_subtype_val⟩
  map_add' F G := by
    ext s
    exact primitive_add_Icc hl (neg_nonpos.mpr hd) hd
      F.continuous.Icc_extend'.continuousOn G.continuous.Icc_extend'.continuousOn s.property
  map_smul' c F := by
    ext s
    exact primitive_smul l c (IccExtend (neg_le_self hd) F) s

private theorem norm_primitiveLinear_le {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E)) : ‖primitiveLinear hl hd F‖ ≤ (d / (l + 1)) * ‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have h := norm_primitive_le_Icc hl (neg_nonpos.mpr hd) hd
    (F := IccExtend (neg_le_self hd) F)
    (fun t _ => F.norm_coe_le_norm (projIcc (-d) d (neg_le_self hd) t)) s.property
  calc
    _ ≤ |(s : ℝ)| * (‖F‖ / (l + 1)) := h
    _ ≤ d * (‖F‖ / (l + 1)) := mul_le_mul_of_nonneg_right
      (abs_le.mpr s.property) (by positivity)
    _ = _ := by ring

/-- The canonical primitive is a genuine continuous linear map on continuous
functions, including the collapsed interval of radius zero. -/
def primitiveCLM {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    C(Icc (-d) d, E) →L[ℝ] C(Icc (-d) d, E) :=
  (primitiveLinear (E := E) hl hd).mkContinuous (d / (l + 1))
    (norm_primitiveLinear_le (E := E) hl hd)

/-- Evaluation of the bundled primitive is the original Euler integral. -/
theorem primitiveCLM_apply {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (F : C(Icc (-d) d, E)) (s : Icc (-d) d) :
    primitiveCLM hl hd F s = primitive l (IccExtend (neg_le_self hd) F) s := rfl

/-- The exact upper bound supplying the contraction factor. -/
theorem norm_primitiveCLM_le {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    ‖primitiveCLM (E := E) hl hd‖ ≤ d / (l + 1) :=
  (primitiveLinear (E := E) hl hd).mkContinuous_norm_le (by positivity)
    (norm_primitiveLinear_le (E := E) hl hd)

end EulerIntegral
