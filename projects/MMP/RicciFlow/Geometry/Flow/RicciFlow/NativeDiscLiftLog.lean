/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermHessian

/-! # Lifting the negative of the heat logarithm to the compact carrier -/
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
variable [T2Space M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Lift the negative logarithm to the ambient space. Only the
superlevels on the nested open and the smooth germs there enter. -/
def nativeDiscLiftLogContract (Ω : TopologicalSpace.Opens M) : Prop :=
  ∀ (hn : Nonempty Ω) (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ),
    nativeProperLog (E := E) W L →
    let j := fun x : W => (x.val.val : M)
    ∃ l : M → ℝ, (∀ x : W, l (j x) = -L x.val) ∧
      (∀ z : ℝ, IsCompact {x : M | x ∈ range j ∧ z ≤ l x}) ∧
      ∀ c : OpenPartialHomeomorph M E,
        let S := c.subtypeRestr hn
        S ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Ω →
        ∀ z ∈ c.target, c.symm z ∈ range j →
          z ∈ S.target ∧ S.symm z ∈ W ∧ ContDiffAt ℝ ∞ (l ∘ c.symm) z ∧
          ∀ w, nativeDiscLevi (l ∘ c.symm) z w = -nativeDiscLevi (L ∘ S.symm) z w

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- The extension away from the carrier can be arbitrary.
On each selected chart the negative sign holds on a neighborhood. -/
theorem native_disc_lift_log (Ω : TopologicalSpace.Opens M) :
    nativeDiscLiftLogContract (E := E) Ω := by
  classical
  intro hn W L hp j
  let l := fun y : M => if h : y ∈ Ω then -L ⟨y, h⟩ else 0
  have he (x : Ω) : l x.val = -L x := dite_eq_left x.property
  refine ⟨l, fun x => he x.val, ?_, ?_⟩
  · intro z
    have eq : {y | y ∈ range j ∧ z ≤ l y} =
        Subtype.val '' {x : Ω | x ∈ (W : Set Ω) ∧ L x ≤ -z} := by
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        change z ≤ l x.val.val at hx
        rw [he] at hx
        exact ⟨x.val, ⟨x.property, by linarith only [hx]⟩, rfl⟩
      rintro ⟨x, ⟨hx, ht⟩, rfl⟩
      refine ⟨⟨⟨x, hx⟩, rfl⟩, ?_⟩
      rw [he]
      linarith only [ht]
    rw [eq]
    exact (hp.2.2 (-z)).image continuous_subtype_val
  intro c S hc z hz hj
  obtain ⟨x, hx⟩ := hj
  have hxt : z ∈ S.target := by
    change x.val.val = c.symm z at hx
    have hs : x.val.val ∈ c.source := hx.symm ▸ c.map_target hz
    have ht : c x.val.val ∈ S.target := c.map_subtype_source hn (x := x.val) hs
    rwa [hx, c.right_inv hz] at ht
  have htw : S.symm z ∈ W := by
    have eq : S.symm z = x.val :=
      Subtype.ext ((c.subtypeRestr_symm_apply hn hxt).trans hx.symm)
    exact eq.symm ▸ x.property
  let u := L ∘ S.symm
  have hd : ContDiffAt ℝ ∞ u z := by
    have hL := hp.1.contMDiffAt (W.isOpen.mem_nhds htw)
    exact contMDiffAt_iff_contDiffAt.mp (hL.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hxt))
  have hag : l ∘ c.symm =ᶠ[𝓝 z] (fun y => -u y) := by
    filter_upwards [S.open_target.mem_nhds hxt] with y hy
    exact (congrArg l (c.subtypeRestr_symm_apply hn hy).symm).trans (he _)
  refine ⟨hxt, htw, hd.neg.congr_of_eventuallyEq hag, fun w => ?_⟩
  have ha : l ∘ c.symm =ᶠ[𝓝 z] (fun y => u y + (-2) * u y + 0) := by
    filter_upwards [hag] with y hy
    rw [hy]
    ring
  have h₂ : ContDiffAt ℝ 2 u z := hd.of_le (by simp)
  have hlev : nativeDiscLevi (l ∘ c.symm) z w =
      nativeDiscLevi (fun y => u y + (-2) * u y + 0) z w := by
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [hlev, (native_disc_affine_levi u u z (-2) 0 h₂ h₂).2 w]
  change _ = -nativeDiscLevi u z w
  ring

end DifferentialGeometry.PDE.RicciFlow
end
