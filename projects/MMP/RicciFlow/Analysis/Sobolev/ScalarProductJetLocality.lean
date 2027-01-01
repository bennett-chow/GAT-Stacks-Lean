/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-! # Locality of classical mixed product jets -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Classical mixed jets agree on the same open set as their underlying functions. -/
def productJetLocalityContract {n : ℕ}
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ w, EqOn (coefficientJet f w) (coefficientJet g w) Ω

/-- Locality of the actual Fréchet derivative, iterated through every mixed word. -/
def productJetLocalityProducer : Prop :=
  ∀ (n : ℕ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))), IsOpen Ω →
    ∀ (f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ), EqOn f g Ω →
      productJetLocalityContract Ω f g

/-- Every mixed classical derivative depends only on the function near its evaluation point. -/
theorem coefficientJet_eqOn {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hfg : EqOn f g Ω) :
    productJetLocalityContract Ω f g := by
  intro w
  induction w with
  | nil => exact hfg
  | cons d w ih =>
    intro p hp
    have he : coefficientJet f w =ᶠ[𝓝 p] coefficientJet g w :=
      Filter.eventually_of_mem (hΩ.mem_nhds hp) (fun x hx => ih hx)
    exact congrArg (fun L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ =>
      L (jetDirection d)) (he.fderiv_eq (𝕜 := ℝ))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
