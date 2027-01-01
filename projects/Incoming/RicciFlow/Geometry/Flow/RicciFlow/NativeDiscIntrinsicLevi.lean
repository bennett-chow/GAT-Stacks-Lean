/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPowerComparison

/-! # Intrinsic Levi forms in the disc normalization -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Recover the disc Hessian of any representative of a
smooth scalar germ pulled through a holomorphic map, with
the original real tangent pairing on the manifold. -/
def nativeDiscIntrinsicLeviContract (f : Sc) : Prop :=
  ∀ (ψ : E → M) (x : E) (u : E → ℝ),
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ x → u =ᶠ[𝓝 x] (⇑f ∘ ψ) →
    let d := mfderiv II II ψ x
    ContDiffAt ℝ 2 u x ∧ ∀ w,
      nativeDiscLevi u x w = manifoldDdc J f f.contMDiff (ψ x) ![d w, J (ψ x) (d w)]

open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

/-- Pass through a standard chart only to compute the intrinsic
form. The rotation of the second slot and scalar restriction
give exactly the derivative used by the disc pullback. -/
theorem native_disc_intrinsic_levi (f : Sc) : nativeDiscIntrinsicLeviContract f := by
  intro ψ x u hψ hu d
  let a := modelIso E
  let c := linearChart a (ψ x)
  let F := c ∘ ψ
  let b := ⇑f ∘ c.symm
  have hc := isStandardChartFor_linearChart a (ψ x)
  have hx : ψ x ∈ c.source := mem_linearChart_source _ _
  have hF : ContDiffAt ℂ ∞ F x := by
    have h₁ := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) (ψ x))).contMDiffAt
      ((chartAt E (ψ x)).open_source.mem_nhds (mem_chart_source E (ψ x)))
    have h₂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Model (Module.finrank ℂ E)) ∞ a := a.contDiff.contMDiff
    exact contMDiffAt_iff_contDiffAt.mp ((h₂ _).comp x (h₁.comp x hψ))
  have hb : ContDiffAt ℝ ∞ b (F x) :=
    (hc.contDiffOn_comp_symm f.contMDiff).contDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have he : u =ᶠ[𝓝 x] b ∘ F := by
    filter_upwards [hu, hψ.continuousAt (c.open_source.mem_nhds hx)] with y hy hz
    simpa only [b, F, Function.comp_apply, c.left_inv hz] using hy
  obtain ⟨hreg, hp⟩ := native_disc_pullback F b x (hF.of_le (by simp)) (hb.of_le (by simp))
  refine ⟨hreg.congr_of_eventuallyEq he, ?_⟩
  intro w
  have hd : fderiv ℂ F x w =
      mfderiv II 𝓘(ℝ, Model (Module.finrank ℂ E)) c (ψ x) (d w) := by
    have hh := mfderiv_comp x
      ((hc.1.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      (ComplexManifold.mdifferentiableAt_real_of_complex (hψ.mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at hh
    have hr : fderiv ℝ F x w =
        mfderiv II 𝓘(ℝ, Model (Module.finrank ℂ E)) c (ψ x) (d w) := DFunLike.congr_fun hh w
    rw [(hF.differentiableAt (by simp)).fderiv_restrictScalars ℝ] at hr
    exact hr
  have hl : nativeDiscLevi u x w = nativeDiscLevi (b ∘ F) x w := by
    unfold nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [hl, hp w, hd, manifoldDdc_apply_of_isStandardChartFor J hc f.contMDiff hx,
    hc.2.2 (ψ x) hx (d w)]
  exact (ddC_complex_diagonal b (F x)
    (mfderiv II 𝓘(ℝ, Model (Module.finrank ℂ E)) c (ψ x) (d w))).symm

end DifferentialGeometry.PDE.RicciFlow
end
