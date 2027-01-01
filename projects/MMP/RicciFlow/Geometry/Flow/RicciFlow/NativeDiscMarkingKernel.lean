/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFinite

/-! # Parametrizing the selected zero set in the kernel -/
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
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Give both parameter directions at a regular zero of the
selected equations. The dimension is fixed by this selection. -/
def nativeDiscMarkingKernelContract : Prop :=
  ∀ {n k : ℕ} (F : (Fin n → ℂ) → Fin k → ℂ) (x : Fin n → ℂ),
    F x = 0 → ContDiffAt ℂ 2 F x → Function.Surjective (fderiv ℂ F x) →
    let D := EuclideanSpace ℂ (Fin (n - k))
    ∃ (G : D → Fin n → ℂ) (L : (Fin n → ℂ) → D),
      G 0 = x ∧ L x = 0 ∧ ContDiffAt ℂ 2 G 0 ∧ ContDiff ℂ 2 L ∧
      (∀ᶠ z in 𝓝 (0 : D), F (G z) = 0 ∧ L (G z) = z) ∧
      ∀ᶠ y in 𝓝 x, F y = 0 → G (L y) = y

/-- Split the differential, straighten the selected map and
identify the kernel with one fixed Euclidean space. -/
theorem native_disc_marking_kernel : nativeDiscMarkingKernelContract := by
  intro n k F x hx hf hs D
  let A := fderiv ℂ F x
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  have hA (v) : A (L v) = v := hL v
  let P := fun y => y - L (A y)
  let H := fun y => P y + L (F y)
  have hP : ContDiff ℂ 2 P :=
    contDiff_id.sub (L.contDiff.comp A.contDiff)
  have hH : ContDiffAt ℂ 2 H x := hP.contDiffAt.add (L.contDiff.contDiffAt.comp x hf)
  have hD : HasFDerivAt H
      ((ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) x := by
    have h₀ := (hasFDerivAt_id (𝕜 := ℂ) x).sub
      (L.hasFDerivAt.comp x A.hasFDerivAt)
    have h₁ := h₀.add (L.hasFDerivAt.comp x (hf.differentiableAt (by decide)).hasFDerivAt)
    simp only [A, sub_add_cancel] at h₁
    exact h₁
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : (e : (Fin n → ℂ) → Fin n → ℂ) = H := rfl
  have hpx : P x = H x := by simp [H, hx]
  have hi : ContDiffAt ℂ 2 e.symm (P x) := by
    rw [hpx]
    exact hH.to_localInverse hD hn
  have he₀ : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have he₁ : P x ∈ e.target := hpx ▸ e.map_source he₀
  have ha (y) : A (H y) = F y := by simp [H, P, map_add, map_sub, hA]
  have hb (y) : A (P y) = 0 := by simp [P, map_sub, hA]
  have hk : Module.finrank ℂ A.ker = n - k := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at h
    change Module.finrank ℂ A.toLinearMap.ker = n - k
    omega
  let Z : D ≃L[ℂ] A.ker := ContinuousLinearEquiv.ofFinrankEq (by simp [D, hk])
  let B : (Fin n → ℂ) →L[ℂ] A.ker :=
    (ContinuousLinearMap.id ℂ _ - L.comp A).codRestrict A.ker hb
  let R := fun z => P x + (Z z).val
  let U := fun y => Z.symm (B y - B x)
  have hR : ContDiff ℂ 2 R := contDiff_const.add (A.ker.subtypeL.contDiff.comp Z.contDiff)
  have hu : ContDiff ℂ 2 U := Z.symm.contDiff.comp (B.contDiff.sub contDiff_const)
  have hR₀ : R 0 = P x := by simp [R]
  refine ⟨e.symm ∘ R, U, ?_, by simp [U], ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hR₀, hpx, ← he, e.left_inv he₀]
  · exact (hR₀.symm ▸ hi : ContDiffAt ℂ 2 e.symm (R 0)).comp 0 hR.contDiffAt
  · exact hu
  · filter_upwards [hR.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hR₀.symm ▸ he₁ : R 0 ∈ e.target))] with z hz
    have heq : H (e.symm (R z)) = R z := e.right_inv hz
    have hF : F (e.symm (R z)) = 0 := by
      rw [← ha, heq]
      exact (map_add A (P x) (Z z).val).trans (by rw [hb, zero_add]; exact (Z z).property)
    refine ⟨hF, ?_⟩
    have hB : B (e.symm (R z)) = B x + Z z := by
      apply Subtype.ext
      change P (e.symm (R z)) = R z
      simpa only [H, hF, _root_.map_zero, add_zero] using heq
    simp [U, hB]
  filter_upwards [e.open_source.mem_nhds he₀] with y hy hfy
  have hu' : R (U y) = P y := by
    unfold R U
    rw [Z.apply_symm_apply]
    change P x + (P y - P x) = P y
    abel
  rw [Function.comp_apply, hu', show P y = H y by simp [H, hfy], ← he, e.left_inv hy]

end DifferentialGeometry.PDE.RicciFlow
end
