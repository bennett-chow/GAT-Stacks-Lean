/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGibbsProbe
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Gaussian mass on an incomplete regular chart -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Tensor.Coordinates
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- No completeness or curvature bound is used in this local mass comparison. -/
def nativeGaussianMassContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := Module.finrank ℝ E
  IsFiniteMeasure μ →
    ∀ (q J δ : ℝ) (f : M → ℝ) (κ : E → M) (Ω : Set E),
      0 < q → 0 ≤ J → 0 < δ → Continuous f → (∀ x, 0 ≤ f x) →
      IsOpen Ω → ContMDiffOn 𝓘(ℝ, E) I 1 κ Ω → InjOn κ Ω → MeasurableSet (κ '' Ω) →
      (∀ u ∈ Ω, paramDensity g κ u ≤ J) →
      (∀ u ∈ Ω, ‖toEuclidean u‖ ^ 2 ≤ f (κ u)) → (∀ x ∉ κ '' Ω, δ ≤ f x) →
      (∫ x, Real.exp (-(m / 2) * Real.log q - f x / q) ∂μ) ≤
        J * Real.pi ^ (m / 2) + Real.exp (-(m / 2) * Real.log q - δ / q) * μ.real univ

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma model_gaussian {q : ℝ} (hq : 0 < q) :
    let m : ℝ := Module.finrank ℝ E
    let F := fun u : E => Real.exp (-(m / 2) * Real.log q - ‖toEuclidean u‖ ^ 2 / q)
    Integrable F modelHaar ∧ (∫ u, F u ∂modelHaar) = Real.pi ^ (m / 2) := by
  intro m F
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let G := fun v : Eucl => Real.exp (-(q⁻¹) * ‖v‖ ^ 2)
  have heq : F = fun u => Real.exp (-(m / 2) * Real.log q) * G (e u) := by
    funext u
    unfold F G e
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass : (∫ u, F u ∂modelHaar) = Real.pi ^ (m / 2) := by
    have hg : (∫ v, G v) = (Real.pi * q) ^ (m / 2) := by
      simpa only [div_inv_eq_mul, finrank_euclideanSpace_fin, m, G] using
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Eucl) (inv_pos.mpr hq)
    rw [heq, integral_const_mul, he.integral_comp hm G, hg,
      Real.mul_rpow Real.pi_pos.le hq.le, Real.rpow_def_of_pos hq,
      mul_left_comm, ← Real.exp_add]
    rw [show -(m / 2) * Real.log q + Real.log q * (m / 2) = 0 by ring,
      Real.exp_zero, mul_one]
  refine ⟨?_, hmass⟩
  by_contra h
  exact (Real.rpow_pos_of_pos Real.pi_pos (m / 2)).ne'
    (hmass.symm.trans (integral_undef h))

omit [I.Boundaryless] in
/-- On the chart use its physical Jacobian. Outside use the full finite volume. -/
theorem native_gaussian_mass (g : SmoothRiemannianMetric I M) :
    nativeGaussianMassContract g := by
  unfold nativeGaussianMassContract
  intro μ m hμ q J δ f κ Ω hq hJ _ hf hn ho hk hi he hd hu hout
  let : IsFiniteMeasure μ := hμ
  let B := -(m / 2) * Real.log q
  let w := fun x => Real.exp (B - f x / q)
  let F := fun u : E => Real.exp (B - ‖toEuclidean u‖ ^ 2 / q)
  have hw : Integrable w μ := by
    refine (integrable_const (Real.exp B)).mono'
      (continuous_const.sub (hf.div_const q)).rexp.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (hn x) hq.le))
  have hw' : IntegrableOn w (κ '' Ω) μ := hw.integrableOn
  have hlocal : (∫ x in κ '' Ω, w x ∂μ) ≤ J * Real.pi ^ (m / 2) := by
    have hm := hw'.aestronglyMeasurable
    have hI := (integrableOn_image_iff_paramDensity_smul g ho ho.measurableSet
      (Subset.refl Ω) hk hi w hm).mp hw'
    obtain ⟨hF, hmass⟩ := model_gaussian (E := E) hq
    change Integrable F modelHaar at hF
    rw [integral_image_eq_integral_paramDensity_smul g ho ho.measurableSet
      (Subset.refl Ω) hk hi w hm]
    calc
      _ ≤ ∫ u in Ω, J * F u ∂modelHaar := by
        apply setIntegral_mono_on hI (hF.const_mul J).integrableOn ho.measurableSet
        intro u h
        rw [smul_eq_mul]
        exact mul_le_mul (hd u h) (Real.exp_le_exp.mpr (sub_le_sub_left
          (div_le_div_of_nonneg_right (hu u h) hq.le) B)) (Real.exp_pos _).le hJ
      _ ≤ ∫ u, J * F u ∂modelHaar :=
        setIntegral_le_integral (hF.const_mul _) (ae_of_all _ fun _ =>
          mul_nonneg hJ (Real.exp_pos _).le)
      _ = _ := by rw [integral_const_mul, hmass]
  have htail : (∫ x in (κ '' Ω)ᶜ, w x ∂μ) ≤ Real.exp (B - δ / q) * μ.real univ := by
    let A := Real.exp (B - δ / q)
    have hA : Integrable (fun _ : M => A) μ := integrable_const _
    calc
      _ ≤ ∫ _ in (κ '' Ω)ᶜ, A ∂μ := by
        apply setIntegral_mono_on hw.integrableOn hA.integrableOn he.compl
        intro x hx
        exact Real.exp_le_exp.mpr (sub_le_sub_left
          (div_le_div_of_nonneg_right (hout x hx) hq.le) B)
      _ ≤ ∫ _ : M, A ∂μ := setIntegral_le_integral hA (ae_of_all _ fun _ => (Real.exp_pos _).le)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [← integral_add_compl he hw]
  exact add_le_add hlocal htail

end DifferentialGeometry.PDE.RicciFlow
end
