import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.ChartJacobian
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula

/-! Sharp volume upper bounds for coordinate images of parameterized source pieces. -/

noncomputable section
open Manifold Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace (Euc n) := borel _
private local instance : BorelSpace (Euc n) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A dimension-matched map with componentwise gradient bounds expands volume
on an injectively parameterized source piece by at most Kⁿ. The map into
Euclidean space may have multiple preimages. -/
theorem volume_image_le_of_gradient_bound_on_parameterized_piece
    (g : SmoothRiemannianMetric (𝓡 n) M) (ψ : Euc n → M) (F : M → Euc n)
    {U A : Set (Euc n)} (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) 1 ψ U) (hinj : InjOn ψ A)
    (hF : ∀ z ∈ A, MDifferentiableAt (𝓡 n) (𝓡 n) F (ψ z)) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ z ∈ A, ∀ i : Fin n, Real.sqrt (normGradSqFun g (fun x => F x i) (ψ z)) ≤ K) :
    volume (F '' (ψ '' A)) ≤
      ENNReal.ofReal (K ^ n) * riemannianVolumeMeasure (𝓡 n) M g (ψ '' A) := by
  let c : ℝ := Measure.addHaarScalarFactor (modelHaar (E := Euc n)) volume
  let ρ := paramDensity g ψ
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hHaar : modelHaar (E := Euc n) = ENNReal.ofReal c • (volume : Measure (Euc n)) := by
    let b := stdOrthonormalBasis ℝ (Euc n)
    dsimp [c]
    rw [modelHaar_addHaarScalarFactor_eq_abs_det b]
    exact modelHaar_eq_det_smul_volume b
  have himg := riemannianVolumeMeasure_image_eq g hU hA hAU hψ hinj
  rw [hHaar, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at himg
  have hd (z : Euc n) (hz : z ∈ A) := (hψ.contMDiffAt
    (hU.mem_nhds (hAU hz))).mdifferentiableAt (by norm_num)
  have hcomp (z : Euc n) (hz : z ∈ A) : DifferentiableAt ℝ (F ∘ ψ) z :=
    mdifferentiableAt_iff_differentiableAt.mp ((hF z hz).comp z (hd z hz))
  rw [← image_comp, himg, ← mul_assoc, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply (addHaar_image_le_lintegral_abs_det_fderiv volume hA
    (fun z hz => (hcomp z hz).hasFDerivAt.hasFDerivWithinAt)).trans
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  rw [mul_assoc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (pow_nonneg hK n)]
  exact ENNReal.ofReal_le_ofReal
    (abs_det_fderiv_tuple_comp_le_paramDensity g F ψ z (hd z hz) (hF z hz) hK (hgrad z hz))

end DifferentialGeometry
