/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartAnalytic
import OriginalDiscDivisorProductSources

/-! # Analytic normalized lifts from regular degree-one patches -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- Obtain the analytic normalized lifts from the regular
degree-one patch condition of the pole construction. -/
def nativeDiscRegularLiftsContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (U : Set E) (b : β), IsOpen U →
      (∀ x ∈ U, nativeDiscRegularPatch 𝒜 i v hv m ε x b) →
      let W := fun x j => nativeDiscPatchEval 𝒜 i m ε (v b)
        (Away.isLocalizationElem (hv b) (hv j)) x
      AnalyticOnNhd ℂ W U ∧ (∀ x ∈ U, W x b = 1) ∧
      ∀ x ∈ U, ∀ k, (W x k ≠ 0 ↔ i (m x) ∈ Proj.basicOpen 𝒜 (v k)) ∧
        ∀ h : i (m x) ∈ Proj.basicOpen 𝒜 (v k), ∀ j,
          W x j = W x k * nativeDiscProjValue 𝒜 i (m x) (ε x) (hv k) h (hv j)

/-- Analyticity is inherited from the same complex coordinates
used in the strict pole. The transition law is evaluated at
the original stalk, including the case of a zero numerator. -/
theorem native_disc_regular_lifts : nativeDiscRegularLiftsContract 𝒜 := by
  intro M i β _ v hv E _ _ m ε _ U b hu h W
  have hd (x) (hx : x ∈ U) : i (m x) ∈ Proj.basicOpen 𝒜 (v b) :=
    (h x hx).1.self_of_nhds
  have he (x) (hx : x ∈ U) (j) :
      W x j = nativeDiscProjValue 𝒜 i (m x) (ε x) (hv b) (hd x hx) (hv j) := by
    simp only [W, nativeDiscPatchEval, dite_eq_left (hd x hx), nativeDiscProjValue]
  have ht (x) (hx : x ∈ U) (k) :
      (W x k ≠ 0 ↔ i (m x) ∈ Proj.basicOpen 𝒜 (v k)) ∧
        ∀ hk : i (m x) ∈ Proj.basicOpen 𝒜 (v k), ∀ j,
          W x j = W x k * nativeDiscProjValue 𝒜 i (m x) (ε x) (hv k) hk (hv j) := by
    rw [he x hx k]
    have hr := fun j => native_disc_row_value 𝒜 i (m x) (ε x) (hv b) (hd x hx)
      (hv j) Nat.one_pos
    refine ⟨(hr k).1, ?_⟩
    intro hk j
    rw [he x hx j]
    simpa only [pow_one] using (hr j).2 (hv k) hk
  refine ⟨?_, ?_, ht⟩
  · apply native_disc_chart_analytic W U hu
    intro x hx
    exact contDiffAt_pi.mpr fun j => (h x hx).2.2 j
  · intro x hx
    have hn := (ht x hx b).1.mpr (hd x hx)
    have hm := (ht x hx b).2 (hd x hx) b
    rw [← he x hx b] at hm
    exact mul_left_cancel₀ hn (hm.symm.trans (mul_one _).symm)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_regular_lifts))

end DifferentialGeometry.PDE.RicciFlow
end
