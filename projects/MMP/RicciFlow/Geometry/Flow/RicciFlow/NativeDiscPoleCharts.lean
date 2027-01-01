/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInverseWeight

/-! # Holomorphic evaluation on a standard projective chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

open Classical in
/-- Use the given local point in the standard chart.
The arbitrary value outside that chart is invisible at its interior. -/
def nativeDiscPatchEval {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {E : Type*}
    (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (f : A) (a : Away 𝒜 f) (y : E) : ℂ :=
  if h : i (m y) ∈ Proj.basicOpen 𝒜 f then
    ε y (M.presheaf.germ (i ⁻¹ᵁ Proj.basicOpen 𝒜 f) (m y) h
      (i.app (Proj.basicOpen 𝒜 f) (Proj.awayToSection 𝒜 f a)))
  else 0

/-- The ground scalars are locally constant and the ordinary
degree-one coordinates are holomorphic near the center. -/
def nativeDiscRegularPatch {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*}
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (m : E → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (x : E) (b : β) : Prop :=
  let T := nativeDiscPatchEval 𝒜 i m ε (v b)
  (∀ᶠ y in 𝓝 x, i (m y) ∈ Proj.basicOpen 𝒜 (v b)) ∧
  (∀ c : 𝒜 0, ∀ᶠ y in 𝓝 x, T (algebraMap (𝒜 0) (Away 𝒜 (v b)) c) y =
    T (algebraMap (𝒜 0) (Away 𝒜 (v b)) c) x) ∧
  ∀ k, ContDiffAt ℂ ∞ (T (Away.isLocalizationElem (hv b) (hv k))) x

/-- Arbitrary degree-zero fractions inherit holomorphicity
from the chart coordinates. -/
def nativeDiscPoleChartsContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1), Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (x : E) (b : β),
      nativeDiscRegularPatch 𝒜 i v hv m ε x b →
      ∀ a : Away 𝒜 (v b), ContDiffAt ℂ ∞ (nativeDiscPatchEval 𝒜 i m ε (v b) a) x

/-- Propagate holomorphicity through the generated algebra
on the same open germ. No regularity of the chosen row is used. -/
theorem native_disc_pole_charts : nativeDiscPoleChartsContract 𝒜 := by
  intro M i β _ v hv ha E _ _ m ε x b h a
  have hx : a ∈ Algebra.adjoin (𝒜 0)
      (Set.range fun j => Away.isLocalizationElem (hv b) (hv j)) := by
    rw [native_disc_proj_span 𝒜 v hv ha b]
    exact Algebra.mem_top
  obtain ⟨ho, hc, hz⟩ := h
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    exact hz j
  | algebraMap r =>
    exact contDiffAt_const.congr_of_eventuallyEq (hc r)
  | add a b _ _ h₁ h₂ =>
    apply (h₁.add h₂).congr_of_eventuallyEq
    filter_upwards [ho] with y hy
    simp only [nativeDiscPatchEval, dite_eq_left hy, map_add]
  | mul a b _ _ h₁ h₂ =>
    apply (h₁.mul h₂).congr_of_eventuallyEq
    filter_upwards [ho] with y hy
    simp only [nativeDiscPatchEval, dite_eq_left hy, map_mul]

end DifferentialGeometry.PDE.RicciFlow
end
