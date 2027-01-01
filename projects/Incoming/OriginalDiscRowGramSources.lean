/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowGram
import OriginalDiscRowDerivativeSources

/-! # Tangential rank at the branch point -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- Apply the branch kernel to the tangential restriction of
the actual transposed chart field using the same affine differential. -/
def nativeDiscRowRankContract [Algebra ℂ A] (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
  ∀ n : ℕ, Algebra.trdeg ℂ A ≤ ↑(n + 2) →
    ∀ (m : ℕ) (e : Model (n + 1) → A →ₐ[ℂ] ℂ) (z : Fin m → A) (y : Model (n + 1))
      (L : Model (n + 1) →L[ℂ] (Fin m → ℂ)),
      HasStrictFDerivAt (fun w i => e w (z i)) L y →
      (∀ a ∈ nativeDiscDenominators A x, ∀ i, ∀ b : A, algebraMap A K b = a • x i →
        ∀ᶠ w in 𝓝 y, e w b = 0) →
      ∀ (B : Semipositive.Field (n + 1)) (i : Fin (n + 2)),
        let p := tangentInclusion n y
        let F := B (swapCoord n i p)
        let b := tangentBilinear (swappedField B i p)
        (∀ v w, F (complexJ (n + 2) v) (complexJ (n + 2) w) = F v w) →
        ∀ H : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ,
          (∀ u v, b u v = H (L u) (L v)) →
          (complexGram b).rank ≤ n

/-- The active coordinate is moved to the normal slot before
restricting. The affine derivative is taken on the remaining slots. -/
theorem native_disc_row_rank [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] [Finite ι] [Algebra ℂ A] (x : ι → K) :
    nativeDiscRowRankContract A x := by
  intro hx n hn m e z y L hd h B i p F b hF H he
  have hb (u v) : b (complexJ (n + 1) u) (complexJ (n + 1) v) = b u v := by
    let T := (swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (tangentInclusion n)
    change F (T (Complex.I • u)) (T (Complex.I • v)) = F (T u) (T v)
    rw [map_smul T, map_smul T]
    exact hF _ _
  obtain ⟨v, hv, hv'⟩ := native_disc_row_kernel A x hx (n + 1) hn m e z y L hd h
  apply native_disc_row_gram n b hb
  refine ⟨v, hv, ?_⟩
  intro u
  rw [he, hv', map_zero]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_rank))

end DifferentialGeometry.PDE.RicciFlow
end
