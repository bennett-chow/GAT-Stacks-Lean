/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialDistribution
import RicciFlow.VolumeDichotomy.WeylFourierTests

/-! # Complex compact tests for the literal smooth-potential distributional equation -/

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "I" => Fin (Module.finrank ℝ E)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

/-- The real distributional equation acts on complex compact tests by its two
real projections. The potential is retained with its actual sign. -/
theorem integral_potential_adjoint_eq_zero {Ω : Set X} (op : IsOpen Ω)
    {A : X → Matrix I I ℝ} {β : X → I → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω)
    (weak : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    {φ : X → ℂ} (sφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) :
    (∫ z in Ω, (u z : ℂ) * (adjoint A β φ z + (c z : ℂ) * φ z) ∂μ) = 0 := by
  let full := fun z => adjoint A β φ z + (c z : ℂ) * φ z
  have support : tsupport full ⊆ tsupport φ :=
    (tsupport_add _ _).trans (union_subset (adjoint_tsupport A β φ) tsupport_mul_subset_right)
  have smooth : ContDiffOn ℝ ∞ full Ω :=
    (adjoint_smoothOn op sA sB sφ.contDiffOn).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn sc).mul sφ.contDiffOn)
  have hi : IntegrableOn (fun z => (u z : ℂ) * full z) Ω μ :=
    (integrable_test compact sub weak.1 (smooth.continuousOn.mono sub) support).integrableOn
  have project (L : ℂ →L[ℝ] ℝ) : L (∫ z in Ω, (u z : ℂ) * full z ∂μ) = 0 := by
    rw [← L.integral_comp_comm hi]
    have sl : tsupport (fun z => L (φ z)) ⊆ tsupport φ :=
      tsupport_comp_subset (map_zero L) φ
    have realZero := weak.2 (fun z => L (φ z)) (L.contDiff.comp sφ)
      (compact.of_isClosed_subset (isClosed_tsupport _) sl) (sl.trans sub)
    have ss := stationaryPotentialAdjoint_support A β c (fun z => L (φ z))
    have zeroOn : (∫ z in Ω, u z * stationaryPotentialAdjoint A β c
        (fun y => L (φ y)) z ∂μ) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact realZero
      · intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (sub (sl (ss h)))),mul_zero]
    refine (setIntegral_congr_fun op.measurableSet fun z hz => ?_).trans zeroOn
    have linear := adjoint_linear L op hz sA sB sφ
    have potential : L ((c z : ℂ) * φ z) = c z * L (φ z) := by
      simpa only [Complex.real_smul,smul_eq_mul] using L.map_smul (c z) (φ z)
    calc
      L ((u z : ℂ) * full z) = u z * L (full z) := by
        simpa only [Complex.real_smul,smul_eq_mul] using L.map_smul (u z) (full z)
      _ = _ := by simp only [full,map_add,linear,potential,stationaryPotentialAdjoint]
  exact Complex.ext (project Complex.reCLM) (project Complex.imCLM)

end RicciFlow.VolumeDichotomy.Closing
