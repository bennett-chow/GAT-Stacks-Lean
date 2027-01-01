/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted retention of the geometric witnesses used before the initial trace.
-/
import AffineInitial
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

/-! # Geometric inputs for identifying the initial current

These hypotheses make no reference to the positive-time solution or the
limiting potential. All pullbacks use the same map on the resolution open.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback pullback_add pullback_smul)
open scoped Manifold ContDiff
open private principal_full from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace E Y]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)

/-- The inputs concerning the resolution, before any initial value is given. -/
def InitialResolution (Ω : TopologicalSpace.Opens Y) (j : Ω → V)
    (A B : DifferentialForm II V 2) : Prop :=
  (∃ k : SmoothRiemannianMetric II Y, CanonicalKahlerPotential.IsKahler k) ∧
  ConnectedSpace Ω ∧ DenseRange j ∧ nativeDiscPrincipalRange E (range j) ∧
  ∀ hj : ContMDiff II II ∞ j,
  let P := pullback j hj A
  let R := pullback j hj B
  (∃ H K : DifferentialForm II Y 2,
    P = pullback (fun x : Ω => (x : Y)) contMDiff_subtype_val H ∧
    R = pullback (fun x : Ω => (x : Y)) contMDiff_subtype_val K) ∧
  ∀ T : ℝ, 0 < T → ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, Ω; ℝ⟯,
    (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧ (∀ x, L x ≤ 0) ∧
    ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
      0 ≤ P x e + r * (T⁻¹ • (R - P)) x e + manifoldDdc J L L.contMDiff x e

omit [FiniteDimensional ℂ E] in
/-- The affine background commutes with pullback before taking time slices. -/
theorem pullback_affine_slope (j : Y → V) (hj : ContMDiff II II ∞ j)
    (A B : DifferentialForm II V 2) (T : ℝ) :
    pullback j hj (T⁻¹ • (B - A)) = T⁻¹ • (pullback j hj B - pullback j hj A) := by
  rw [pullback_smul, sub_eq_add_neg, ← neg_one_smul ℝ A, pullback_add, pullback_smul,
    neg_one_smul, sub_eq_add_neg]

variable [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
/-- The image has full measure for any of the candidate smooth metrics. -/
theorem resolution_range_full (Ω : TopologicalSpace.Opens Y) (j : Ω → V)
    (hj : nativeDiscPointForward E j) (hd : DenseRange j)
    (hp : nativeDiscPrincipalRange E (range j)) (q : SmoothRiemannianMetric II V) :
    ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ range j := by
  obtain ⟨D, _, he, _⟩ := hj.2
  have hd' : Dense (D : Set V) := he.symm ▸ (show Dense (range j) from hd)
  have hp' : nativeDiscPrincipalRange E (D : Set V) := he.symm ▸ hp
  rw [← he]
  exact principal_full D hd' hp' q

end MMPCheck
end
