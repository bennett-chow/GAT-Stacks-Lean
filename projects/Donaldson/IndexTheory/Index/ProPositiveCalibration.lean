import IndexTheory.Index.GeometricChoices4
import IndexTheory.SpinCIndex.Applications.IntegralPositiveFundamentalClass4
import Mathlib.Tactic.Linter

/-!
Exact compatibility with the unmodified Pro geometric-choice producer.
The coefficient-one Euclidean model is independently proved primitive by Air.
The same supplied u is retained, with actual chart/translation and tangent maps.
Only the final downstream Donaldson orientation-existence application uses
simple connectivity; the calibration equivalence and public index do not.
This compatibility client receives zero duplicate mathematical credit.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Set Bundle
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open DifferentialGeometry.Topology.Manifold
open IndexTheory.SpinCIndex
open IntegralEuclideanModelSimplex IntegralPositiveFundamentalClass4
open IntegralTangentChartOrientation4 LocalHomologyTransition
open scoped Manifold ContDiff
namespace SpinCIndexProPositiveCalibration

private theorem transport_orientation_condition
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} (h : Module.finrank ℝ E = n)
    (o : ManifoldOrientation 𝓘(ℝ, E) M n)
    (omega : Orientation ℝ E (Fin n)) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet) :
    (Orientation.map _ (tangentChartEquiv 𝓘(ℝ, E) M p x hx)
      ((h.symm ▸ o : ManifoldOrientation 𝓘(ℝ, E) M (Module.finrank ℝ E)).orientation x) =
      Orientation.reindex ℝ E (finCongr h).symm omega) ↔
    Orientation.map _ (tangentChartEquiv 𝓘(ℝ, E) M p x hx) (o.orientation x) = omega := by
  subst n
  simp only [finCongr_refl, Equiv.refl_symm, Orientation.reindex_refl, Equiv.refl_apply]

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

omit [IsManifold I₄ ∞ M] in
theorem normalizedChartLocalHomologyEquiv_eq (n : ℕ) (p x : M)
    (hx : x ∈ (chartAt E₄ p).source) :
    IndexTheory.Index.normalizedChartLocalHomologyEquiv n p x hx =
      (normalizedLocalHomologyIso n (chartAt E₄ p) x hx).toLinearEquiv := rfl

theorem pro_calibration_iff_air_calibration
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M) :
    IndexTheory.Index.IsCalibratedFundamentalClass
      (Orientation.reindex ℝ E₄ (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
      (integralEuclideanModelSimplex 3)
      (smoothOrientationOfManifoldOrientation I₄
        ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm ▸ o)) u ↔
      IntegralTangentChartCalibration4 o u := by
  unfold IndexTheory.Index.IsCalibratedFundamentalClass IntegralTangentChartCalibration4
  have hdim : Module.finrank ℝ E₄ = 4 := finrank_euclideanSpace_fin
  have hc (p x : M) (hx : x ∈ (chartAt E₄ p).source) :=
    transport_orientation_condition hdim o
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation p x hx
  simp only [smoothOrientationOfManifoldOrientation, normalizedChartLocalHomologyEquiv_eq]
  constructor
  · intro h p x hx
    have hh := h p x hx
    erw [hc p x hx] at hh
    exact hh
  · intro h p x hx
    erw [hc p x hx]
    exact h p x hx

theorem isDeRhamFundamentalClass_of_pro_calibration [CompactSpace M]
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M)
    (hcal : IndexTheory.Index.IsCalibratedFundamentalClass
      (Orientation.reindex ℝ E₄ (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
      (integralEuclideanModelSimplex 3)
      (smoothOrientationOfManifoldOrientation I₄
        ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm ▸ o)) u) :
    IsDeRhamFundamentalClass g o
      (IntegralRealSmoothHomology.integralRealSmoothHomology I₄ 4 u) :=
  isDeRhamFundamentalClass_of_integralTangentChartCalibration4 g o u
    ((pro_calibration_iff_air_calibration o u).mp hcal)

omit [T2Space M] in
private theorem transport_back {n m : ℕ} (h : n = m)
    (o : ManifoldOrientation I₄ M n) :
    h.symm ▸ (Eq.mp (congrArg (fun n : ℕ => ManifoldOrientation I₄ M n) h) o) = o := by
  subst m
  rfl

theorem exists_analytic_orientation_for_supplied_u [CompactSpace M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IndexTheory.Donaldson.IsFundamentalClass4 u) :
    ∃ o : ManifoldOrientation I₄ M 4,
      IntegralTangentChartCalibration4 o u ∧
        ∀ g : SmoothRiemannianMetric I₄ M,
          IsDeRhamFundamentalClass g o
            (IntegralRealSmoothHomology.integralRealSmoothHomology I₄ 4 u) := by
  let hd : Module.finrank ℝ E₄ = 4 := finrank_euclideanSpace_fin
  let omega := Orientation.reindex ℝ E₄ (finCongr hd).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  obtain ⟨s, hs⟩ := IndexTheory.Index.exists_smoothOrientation_calibratedFundamentalClass_of_finrank_eq
    hd omega (integralEuclideanModelSimplex 3) (integralEuclideanModelSimplex_generator 3) u hu
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I₄ s
  let o : ManifoldOrientation I₄ M 4 := Eq.mp (congrArg (fun n : ℕ => ManifoldOrientation I₄ M n) hd) O
  have hcast : hd.symm ▸ o = O := transport_back hd O
  have hsame : smoothOrientationOfManifoldOrientation I₄ (hd.symm ▸ o) = s := by
    rw [hcast]
    apply Subtype.ext
    exact hO
  have hc : IntegralTangentChartCalibration4 o u := by
    apply (pro_calibration_iff_air_calibration o u).mp
    change IndexTheory.Index.IsCalibratedFundamentalClass omega
      (integralEuclideanModelSimplex 3)
      (smoothOrientationOfManifoldOrientation I₄ (hd.symm ▸ o)) u
    rw [hsame]
    exact hs
  exact ⟨o, hc, fun g => isDeRhamFundamentalClass_of_integralTangentChartCalibration4 g o u hc⟩

end SpinCIndexProPositiveCalibration

#lint- only unusedArguments simpNF checkType synTaut
