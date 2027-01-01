import IndexTheory.Index.OriginalNegativeIntersection4
import IndexTheory.Index.OriginalSmoothCoefficientHomology
import Mathlib.Tactic.Linter

/-! Derive the actual self-dual harmonic vanishing from the original negative
integral intersection form and supplied-u calibration. The Hodge and de Rham
theorems are consumed from the owners' checked modules; no Coulomb inverse
or numerical signature is assumed or constructed here. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CalibratedNegativeHodge4
open Module TensorProduct Module.End
open scoped Manifold ContDiff TensorProduct
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open ProSignatureCarrierConsumer OriginalNegativeIntersection4
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]
  [SimplyConnectedSpace M]
  (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
  (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
  (hneg : PositiveDefinite (-intersectionForm u))
  (hcal : IsDeRhamFundamentalClass g o
    (OriginalSmoothCoefficientHomology.smoothCoefficientHomology I₄ 4 u))

include hu hneg hcal in
theorem deRham_negative :
    (-(LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o))).PosDef := by
  let Ψ := IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu
  intro a ha
  have hy : Ψ.symm a ≠ 0 := by
    intro h
    apply ha
    exact Ψ.symm.injective (h.trans Ψ.symm.map_zero.symm)
  have h := real_negative u hu hneg (Ψ.symm a) hy
  have he := IntegralRealDeRhamPairing4.integralRealDeRhamEquiv4_pairing_of_calibration
    g o u hu hcal (Ψ.symm a) (Ψ.symm a)
  change deRhamTwoFormPairing g o (Ψ (Ψ.symm a)) (Ψ (Ψ.symm a)) =
    realIntersection u (Ψ.symm a) (Ψ.symm a) at he
  rw [Ψ.apply_symm_apply] at he
  change 0 < -deRhamTwoFormPairing g o a a
  rw [he]
  exact h

include hu hneg hcal in
theorem selfDual_harmonic_finrank_zero :
    Module.finrank ℝ (eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap 1) = 0 := by
  let : FiniteDimensional ℝ (deRhamCohomology (IM := I₄) (M := M) 2) :=
    deRhamCohomology_two_finiteDimensional g o
  rw [← deRhamTwoFormPairing_sigPos g o]
  exact (IntegralRealNegativeInertia.negative_inertia
    (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o))
    (deRham_negative g o u hu hneg hcal)).1

include hu hneg hcal in
theorem selfDual_harmonic_eq_zero
    (α : (metricHodgeLaplacianTwoForm g o).ker)
    (hα : metricHodgeStarHarmonicTwoForm g o α = α) : α = 0 := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  have hb : eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap 1 = ⊥ :=
    Submodule.finrank_eq_zero.mp (selfDual_harmonic_finrank_zero g o u hu hneg hcal)
  have hm : α ∈ eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap 1 := by
    rw [mem_eigenspace_iff]
    change metricHodgeStarHarmonicTwoForm g o α = (1 : ℝ) • α
    rw [one_smul]
    exact hα
  rw [hb] at hm
  exact hm

end IndexTheory.Index.CalibratedNegativeHodge4
#lint- only unusedArguments simpNF checkType synTaut
