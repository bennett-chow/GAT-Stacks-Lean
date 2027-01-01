import Continuation.SignatureRealCup.All

/-! Independent scalings of the two cochains retain their signs on arbitrary chains. -/
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology IndexTheory.DeRham
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralRealCupPairing
open scoped Simplicial

example {X : Type*} [TopologicalSpace X] (p q : ℕ)
    (φ : integralSingularCochain p X) (ψ : integralSingularCochain q X)
    (c : (integralSingularChains X).X (p + q)) :
    ssetKronecker _ (p + q)
      (ssetCupTo (p + q) rfl ((2 : ℝ) • coefficientCochain p φ) ((-3 : ℝ) • coefficientCochain q ψ))
      (IntegralRealHomology.coefficientChain (p + q) c) =
      -6 * ((ψ (integralSingularCapProduct p q φ c)).down : ℝ) := by
  rw [coefficientCochain_cup_kronecker_smul]
  norm_num
