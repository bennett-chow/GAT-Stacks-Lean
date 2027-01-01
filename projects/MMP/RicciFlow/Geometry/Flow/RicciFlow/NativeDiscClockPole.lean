/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockCurvature

/-! # A single initial pole for all positive restarts -/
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

/-- One smooth germ on a chart about each point suffices.
The affine combination with the terminal form resizes the
pole without changing the spatial locus. -/
def nativeDiscClockPoleContract (A : Form E M 2) : Prop :=
  ∀ (χ : Form E M 2) (T : ℝ) (L : M → ℝ),
    (∀ z : ℝ, IsCompact {x | z ≤ L x}) → (∀ x, L x ≤ 0) →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    (∀ x : M, ∃ (c : OpenPartialHomeomorph M E) (z : E) (l : E → ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧ z ∈ c.target ∧ c.symm z = x ∧
      l =ᶠ[𝓝 z] L ∘ c.symm ∧ ContDiffAt ℝ ∞ l z ∧
      ∀ w, let u := mfderiv II II c.symm z w
        0 ≤ A (c.symm z) ![u, J (c.symm z) u] + nativeDiscLevi l z w) →
    ∀ r ∈ Ioo 0 T, ∃ P : Sc, (∀ x, P x = (1 - r / T) * L x) ∧
      (∀ z : ℝ, IsCompact {x | z ≤ P x}) ∧ (∀ x, P x ≤ 0) ∧
      ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ A x e + r * χ x e + manifoldDdc J P P.contMDiff x e

private lemma clock_form_mix (a y z T r : ℝ) (hr : r ∈ Ioo 0 T)
    (h₀ : 0 ≤ a + z) (hT : 0 ≤ a + T * y) :
    0 ≤ a + r * y + (1 - r / T) * z := by
  have ht := hr.1.trans hr.2
  have h₁ := mul_nonneg (sub_nonneg.mpr ((div_lt_one ht).mpr hr.2).le) h₀
  have h₂ := mul_nonneg (div_nonneg hr.1.le ht.le) hT
  have he : r / T * T = r := div_mul_cancel₀ _ ht.ne'
  linarith only [h₁, h₂, congrArg (fun c => c * y) he]

/-- Recover the intrinsic Hessian at the given point by an
inverse chart. Only the chart has to have full rank. -/
theorem native_disc_clock_pole (A : Form E M 2) : nativeDiscClockPoleContract A := by
  intro χ T L hc hn ht hp r hr
  have hL : ContMDiff II 𝓘(ℝ) ∞ L := by
    intro x
    obtain ⟨c, z, l, hchart, hz, rfl, he, hd, _⟩ := hp x
    have h₁ : ContMDiffAt II 𝓘(ℝ) ∞ (L ∘ c.symm) (c (c.symm z)) := by
      rw [c.right_inv hz]
      exact contMDiffAt_iff_contDiffAt.mpr (hd.congr_of_eventuallyEq he.symm)
    have h₂ := contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hchart)
      (c.map_target hz)
    apply (h₁.comp _ h₂).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds (c.map_target hz)] with y hy
    simp only [Function.comp_apply, c.left_inv hy]
  let F : Sc := ⟨L, hL⟩
  have h₀ (x : M) (u : TangentSpace II x) :
      0 ≤ A x ![u, J x u] + manifoldDdc J F F.contMDiff x ![u, J x u] := by
    obtain ⟨c, z, l, hchart, hz, rfl, he, _, hpos⟩ := hp x
    have hreal := ComplexManifold.maximalAtlas_real hchart
    have hh : c.MDifferentiable II II :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hreal).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hreal).mdifferentiableOn (by simp)⟩
    obtain ⟨w, rfl⟩ := (hh.symm.mfderiv_bijective hz).2 u
    have heq := (native_disc_intrinsic_levi F c.symm z l
      (contMDiffAt_symm_of_mem_maximalAtlas hchart hz) he).2 w
    exact (show 0 ≤ _ from by rw [← heq]; exact hpos w)
  let a := 1 - r / T
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (hr.1.trans hr.2)).mpr hr.2)
  refine ⟨a • F, fun _ => rfl, ?_, fun x => mul_nonpos_of_nonneg_of_nonpos ha.le (hn x),
    ?_⟩
  · intro s
    have he : {x | s ≤ (a • F) x} = {x | s / a ≤ L x} := by
      ext x
      change s ≤ a * L x ↔ s / a ≤ L x
      rw [div_le_iff₀ ha, mul_comm]
    rw [he]
    exact hc _
  intro x u
  have he : manifoldDdc J (a • F) (a • F).contMDiff = a • manifoldDdc J F F.contMDiff :=
    manifoldDdc_smul J a F.contMDiff (a • F).contMDiff
  dsimp only
  rw [he]
  exact clock_form_mix _ _ _ T r hr (h₀ x u) (ht x u)

end DifferentialGeometry.PDE.RicciFlow
end
