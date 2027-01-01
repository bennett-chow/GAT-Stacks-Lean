/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLevi
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPoleCharts

/-! # The chart denominator is positive and log smooth -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- The distinguished degree-one coordinate has nonzero value.
Consequently the logarithmic denominator is smooth even
where every entry of the open-defining tuple vanishes. -/
def nativeDiscLogDenominatorContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : E → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)] (x : E) (b : β),
    nativeDiscRegularPatch 𝒜 i v hv m ε x b →
    let Z := nativeDiscPatchEval 𝒜 i m ε (v b)
    let t := fun y => ∑ k, ‖Z (Away.isLocalizationElem (hv b) (hv k)) y‖ ^ 2
    0 < t x ∧ ContDiffAt ℝ ∞ (Real.log ∘ t) x

/-- The chart coordinate itself supplies the positive summand,
independently of the sections defining the smaller open. -/
theorem native_disc_log_denominator : nativeDiscLogDenominatorContract 𝒜 := by
  intro M i β _ v hv E _ _ m ε _ x b h Z t
  have ht : ContDiffAt ℝ ∞ t x :=
    ContDiffAt.sum fun k _ => ((h.2.2 k).restrict_scalars ℝ).norm_sq ℂ
  have hx := h.1.self_of_nhds
  have hz : Z (Away.isLocalizationElem (hv b) (hv b)) x ≠ 0 := by
    simp only [Z, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 i (m x) (ε x) (hv b) hx (hv b) Nat.one_pos).1.mpr hx
  have hp : 0 < t x :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨b, Finset.mem_univ _, by positivity⟩
  exact ⟨hp, ht.log hp.ne'⟩

end DifferentialGeometry.PDE.RicciFlow
end
