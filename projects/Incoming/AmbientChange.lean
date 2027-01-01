/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed reference forms.
-/
import IncomingEndpointClasses

/-! # Changing a local potential by a holomorphic real part

The real part has zero Levi form. Polarization in one fixed preferred
chart gives equality on every ordered pair of tangent vectors.
-/

noncomputable section

open Filter Manifold DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped ContDiff Manifold Topology
open private ambient_real_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient
open private levi_slots from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

namespace MMPCheck.Projective

open private gauge_model_add from GaugeSlope

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem real_part_slots {G : F → ℂ} {z : F} (hg : ContDiffAt ℂ ∞ G z) (u w : F) :
    modelDdc (Complex.reCLM ∘ G) z u w = 0 := by
  have hr : ContDiffAt ℝ 2 (Complex.reCLM ∘ G) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z ((hg.of_le (by simp)).restrict_scalars ℝ)
  have hzero := ambient_real_zero G (Complex.reCLM ∘ G) z (hg.of_le (by simp)) EventuallyEq.rfl
  have he := levi_slots _ z hr u w
  rw [hzero, hzero, hzero] at he
  linarith only [he]

variable [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- The second potential is smooth at the center and gives the same
two-form there. Only equality near this point is required. -/
theorem ambient_change_ddc {x : V} {H K : V → ℝ} {g : V → ℂ}
    (hH : ContMDiffAt II 𝓘(ℝ) ∞ H x) (hg : ContMDiffAt IC 𝓘(ℂ) ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, K y - H y = (g y).re) :
    ContMDiffAt II 𝓘(ℝ) ∞ K x ∧
      ∀ u w : TangentSpace II x, localDdc K x u w = localDdc H x u w := by
  have hgr : ContMDiffAt II 𝓘(ℝ, ℂ) ∞ g x := by
    rw [contMDiffAt_iff] at hg ⊢
    refine ⟨hg.1, ?_⟩
    simpa only [mfld_simps] using hg.2.restrict_scalars ℝ
  have hr : ContMDiffAt II 𝓘(ℝ) ∞ (Complex.reCLM ∘ g) x :=
    Complex.reCLM.contDiff.contDiffAt.contMDiffAt.comp x hgr
  have hK : K =ᶠ[𝓝 x] (fun y => H y + (Complex.reCLM ∘ g) y) := by
    filter_upwards [he] with y hy
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)
  refine ⟨(hH.add hr).congr_of_eventuallyEq hK, ?_⟩
  let c := chartAt F x
  have hx := mem_chart_source F x
  have hP : ContDiffAt ℝ ∞ (H ∘ c.symm) (c x) := by
    have hc := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) x) (c.map_source hx)
    have h : ContMDiffAt II 𝓘(ℝ) ∞ H (c.symm (c x)) := by rwa [c.left_inv hx]
    exact (h.comp (c x) hc).contDiffAt
  have hG : ContDiffAt ℂ ∞ (g ∘ c.symm) (c x) := by
    have hc := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x) (c.map_source hx)
    have h : ContMDiffAt IC 𝓘(ℂ) ∞ g (c.symm (c x)) := by rwa [c.left_inv hx]
    exact (h.comp (c x) hc).contDiffAt
  have hQ : ContDiffAt ℝ ∞ (Complex.reCLM ∘ (g ∘ c.symm)) (c x) :=
    Complex.reCLM.contDiff.contDiffAt.comp (c x) (hG.restrict_scalars ℝ)
  intro u w
  rw [localDdc_congr hK, localDdc_eq_modelDdc, localDdc_eq_modelDdc]
  exact (gauge_model_add hP hQ u w).trans
    ((congrArg (modelDdc (H ∘ c.symm) (c x) u w + ·) (real_part_slots hG u w)).trans
      (add_zero _))

end MMPCheck.Projective
end
