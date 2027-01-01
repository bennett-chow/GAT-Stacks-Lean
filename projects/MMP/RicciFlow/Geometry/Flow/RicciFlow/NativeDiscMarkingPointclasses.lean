/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointaffine

/-! # Endpoint Bott–Chern identities for the original affine ray -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Equality up to the restriction of a global smooth ddᶜ. A primitive merely
on the deleted open is insufficient for the uniform bounds of the affine gauge. -/
def nativeDiscPointEquivalent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (Ω : TopologicalSpace.Opens Y) (A B : Form F Ω 2) : Prop :=
  ∃ a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯, A + nativeDiscPointShift Ω a = B

/-- Restrict smooth Bott–Chern identities and recover the whole prescribed
reference line from just its two endpoint classes. -/
def nativeDiscMarkingPointclassesContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (Ω : TopologicalSpace.Opens Y),
    let R := fun A : Form F Y 2 =>
      DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val A
    (∀ A C : Form F Y 2, (∃ a : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯,
      A + manifoldDdc J a a.contMDiff = C) → nativeDiscPointEquivalent Ω (R A) (R C)) ∧
    ∀ T : ℝ, 0 < T → ∀ A χ B₀ B₁ : Form F Ω 2,
      (nativeDiscPointEquivalent Ω A B₀ ∧ nativeDiscPointEquivalent Ω (A + T • χ) B₁) ↔
      ∃ a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯, A + nativeDiscPointShift Ω a = B₀ ∧
        B₀ + T • (χ + nativeDiscPointShift Ω b) = B₁ ∧
        ∀ t : ℝ, A + t • χ + nativeDiscPointShift Ω (a + t • b) =
          (1 - t / T) • B₀ + (t / T) • B₁

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma shift_line (Ω : TopologicalSpace.Opens Y)
    (a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (t : ℝ) :
    nativeDiscPointShift Ω (a + t • b) =
      nativeDiscPointShift Ω a + t • nativeDiscPointShift Ω b := by
  have ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x : Ω => a x.val) :=
    a.contMDiff.comp contMDiff_subtype_val
  have hb : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x : Ω => b x.val) :=
    b.contMDiff.comp contMDiff_subtype_val
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (t • fun x : Ω => b x.val) := contMDiff_const.mul hb
  exact (manifoldDdc_add J ha hs (ha.add hs)).trans
    (congrArg (manifoldDdc J _ ha + ·) (manifoldDdc_smul J t hb hs))

private lemma background_line (Ω : TopologicalSpace.Opens Y) (A χ : Form F Ω 2)
    (a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (t : ℝ) :
    A + t • χ + nativeDiscPointShift Ω (a + t • b) =
      A + nativeDiscPointShift Ω a + t • (χ + nativeDiscPointShift Ω b) := by
  rw [shift_line, smul_add]
  abel

/-- Interpolate primitives on the compact model before restricting. The resulting
identity holds for every real parameter, without interpreting a quotient at zero. -/
theorem native_disc_marking_pointclasses : nativeDiscMarkingPointclassesContract := by
  intro F _ _ _ Y _ _ _ Ω R
  constructor
  · rintro A C ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    dsimp only [R]
    rw [DifferentialForm.pullback_add,
      LocalPotentialEnergyConvergence.manifoldDdc_pullback_subtypeVal]
    rfl
  intro T hT A χ B₀ B₁
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    let b := T⁻¹ • (c - a)
    have he : a + T • b = c := by
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, add_sub_cancel]
    have hend : B₀ + T • (χ + nativeDiscPointShift Ω b) = B₁ := by
      rw [← ha, ← background_line, he]
      exact hc
    refine ⟨a, b, ha, hend, ?_⟩
    intro t
    rw [background_line, ha, ← hend, smul_add (t / T), smul_smul, div_mul_cancel₀ _ hT.ne']
    module
  · rintro ⟨a, b, ha, he, -⟩
    refine ⟨⟨a, ha⟩, a + T • b, ?_⟩
    rw [background_line, ha, he]

end DifferentialGeometry.PDE.RicciFlow
end
