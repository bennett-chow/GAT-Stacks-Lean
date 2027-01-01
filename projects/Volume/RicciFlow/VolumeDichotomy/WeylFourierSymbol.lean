/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Tensor.Coordinates.ModelBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The complex parabolic principal symbol in the original chart basis -/

noncomputable section
open Set Function Matrix DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private abbrev Idx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)

/-- Principal part of the transpose heat operator on the negative Fourier character.
The real and imaginary parts respectively have parabolic weights two and two. -/
def parabolicPrincipalSymbol (A : Matrix (Idx E) (Idx E) ℝ)
    (τ : ℝ) (ξ : E →L[ℝ] ℝ) : ℂ :=
  let v := fun i => ξ (chartModelBasis E i)
  ((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) + Complex.I * (τ : ℂ)

theorem parabolicPrincipalSymbol_ne_zero {A : Matrix (Idx E) (Idx E) ℝ}
    (hA : A.PosDef) {τ : ℝ} {ξ : E →L[ℝ] ℝ} (hne : (τ, ξ) ≠ 0) :
    parabolicPrincipalSymbol A τ ξ ≠ 0 := by
  intro h
  let v : Idx E → ℝ := fun i => ξ (chartModelBasis E i)
  change ((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) + Complex.I * (τ : ℂ) = 0 at h
  have ht : τ = 0 := by simpa using congrArg Complex.im h
  have hz : v ⬝ᵥ (A *ᵥ v) = 0 := by simpa using congrArg Complex.re h
  have hv : v = 0 := by
    by_contra hbad
    have hp : 0 < v ⬝ᵥ (A *ᵥ v) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hbad
    exact hp.ne' hz
  have hlin : ξ.toLinearMap = 0 := (chartModelBasis E).ext fun i => congrFun hv i
  apply hne
  exact Prod.ext ht (by ext x; exact LinearMap.congr_fun hlin x)

/-- Smooth dependence on the base point, time frequency, and spatial covector. -/
theorem contDiffOn_parabolicPrincipalSymbol {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {A : P → Matrix (Idx E) (Idx E) ℝ} {τ : P → ℝ} {ξ : P → E →L[ℝ] ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) S)
    (hτ : ContDiffOn ℝ ∞ τ S) (hξ : ContDiffOn ℝ ∞ ξ S) :
    ContDiffOn ℝ ∞ (fun p => parabolicPrincipalSymbol (A p) (τ p) (ξ p)) S := by
  have hcoord (i : Idx E) : ContDiffOn ℝ ∞ (fun p => ξ p (chartModelBasis E i)) S :=
    hξ.clm_apply contDiffOn_const
  have hreal : ContDiffOn ℝ ∞ (fun p =>
      ∑ i, ξ p (chartModelBasis E i) * ∑ j, A p i j * ξ p (chartModelBasis E j)) S :=
    ContDiffOn.sum fun i _ => (hcoord i).mul (ContDiffOn.sum fun j _ => (hA i j).mul (hcoord j))
  change ContDiffOn ℝ ∞ (fun p =>
    Complex.ofRealCLM ((fun i => ξ p (chartModelBasis E i)) ⬝ᵥ
      (A p *ᵥ fun i => ξ p (chartModelBasis E i))) + Complex.I * Complex.ofRealCLM (τ p)) S
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).add
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hτ))

end RicciFlow.VolumeDichotomy
