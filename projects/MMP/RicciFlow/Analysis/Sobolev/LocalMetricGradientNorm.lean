/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalMetricWeightedEnergy
import RicciFlow.Analysis.Sobolev.VectorGradientPhysicalLocality
import RicciFlow.Analysis.Sobolev.VectorWeightedEnergyLocalCongruence
import RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison

/-! # Moving physical gradient norm compatibility from reference cutoff gluing -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Reference cutoff gluing determines the actual moving gradient norm on the observation. -/
def nativeLocalMetricGradientNormContract
    (q g : SmoothRiemannianMetric I M) (φ χ ψ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aχ Bqχ Aψ Bqψ : ℝ)
    (hAχ : 0 ≤ Aχ) (hBqχ : 0 ≤ Bqχ)
    (hAψ : 0 ≤ Aψ) (hBqψ : 0 ≤ Bqψ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbqχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bqχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbqψ : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ Bqψ) : Prop :=
  let Wχ := vectorH1Mul q χ hχ Aχ Bqχ hAχ hBqχ haχ hbqχ
  let Wψ := vectorH1Mul q ψ hψ Aψ Bqψ hAψ hBqψ haψ hbqψ
  ∀ (B U V : TopologicalSpace.Opens M) (_hUB : U ≤ B) (_hVB : V ≤ B),
    let : SigmaCompactSpace B := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I B.isOpen)
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let qB := q.restrictOpen B
    let qU := q.restrictOpen U
    let qV := q.restrictOpen V
    let gB := g.restrictOpen B
    let gU := g.restrictOpen U
    let gV := g.restrictOpen V
    ∀ {CB CU CV KB KU KV : ℝ}
      (_hbB : MetricUniformEquivalentOn (univ : Set B) qB gB CB)
      (_hAB : VectorConnectionBound qB gB KB)
      (hbU : MetricUniformEquivalentOn (univ : Set U) qU gU CU)
      (hAU : VectorConnectionBound qU gU KU)
      (hbV : MetricUniformEquivalentOn (univ : Set V) qV gV CV)
      (hAV : VectorConnectionBound qV gV KV),
      let HU := vectorH1MetricEquiv qU gU hbU hAU
      let HV := vectorH1MetricEquiv qV gV hbV hAV
      ∀ (a : TensorH1Compl qU 1 0) (b : TensorH1Compl qV 1 0),
        Wψ (vectorOpenH1Isometry q U a) = Wχ (vectorOpenH1Isometry q V b) →
        let NU := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm gU).choose
        let NV := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm gV).choose
        (fun x => |φ x| * scalarOpenL2Isometry g U
          (NU (tensorCovGradL2Compl gU 1 0 (HU a))) x) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => |φ x| * scalarOpenL2Isometry g V
            (NV (tensorCovGradL2Compl gV 1 0 (HV b))) x

open private restricted_gradient_bound from
  RicciFlow.Analysis.Sobolev.LocalMetricWeightedEnergy in
open private h1_mul_extension h1_mul_metric from
  RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison in
/-- Original local metric transports preserve compatible physical gradient norm densities. -/
theorem native_local_metric_gradient_norm
    (q g : SmoothRiemannianMetric I M) (φ χ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aφ Aχ Bqχ Bgχ Aψ Bqψ Bgψ : ℝ)
    (hAχ : 0 ≤ Aχ) (hBqχ : 0 ≤ Bqχ) (hBgχ : 0 ≤ Bgχ)
    (hAψ : 0 ≤ Aψ) (hBqψ : 0 ≤ Bqψ) (hBgψ : 0 ≤ Bgψ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbqχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bqχ)
    (hbgχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bgχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbqψ : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ Bqψ)
    (hbgψ : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ Bgψ)
    (hnearχ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (hnearψ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, ψ y = 1) :
    nativeLocalMetricGradientNormContract q g φ χ ψ hχ hψ
      Aχ Bqχ Aψ Bqψ hAχ hBqχ hAψ hBqψ haχ hbqχ haψ hbqψ := by
  unfold nativeLocalMetricGradientNormContract
  intro Wχ Wψ B U V hUB hVB _σB _σU _σV qB qU qV gB gU gV
    CB CU CV KB KU KV hbB hAB hbU hAU hbV hAV HU HV a b hab NU NV
  have hbqψU := restricted_gradient_bound q U ψ hψ Bqψ hbqψ
  have hbgψU := restricted_gradient_bound g U ψ hψ Bgψ hbgψ
  have hbqχV := restricted_gradient_bound q V χ hχ Bqχ hbqχ
  have hbgχV := restricted_gradient_bound g V χ hχ Bgχ hbgχ
  let a' := vectorH1Mul qU (fun x : U => ψ x) (hψ.comp contMDiff_subtype_val)
    Aψ Bqψ hAψ hBqψ (fun x => haψ x) hbqψU a
  let b' := vectorH1Mul qV (fun x : V => χ x) (hχ.comp contMDiff_subtype_val)
    Aχ Bqχ hAχ hBqχ (fun x => haχ x) hbqχV b
  have heq : vectorOpenH1Isometry q U a' = vectorOpenH1Isometry q V b' :=
    (h1_mul_extension q U ψ hψ Aψ Bqψ hAψ hBqψ haψ hbqψ hbqψU a).symm.trans
      (hab.trans (h1_mul_extension q V χ hχ Aχ Bqχ hAχ hBqχ haχ hbqχ hbqχV b))
  have heg := native_local_metric_extension_congruence q g B U V hUB hVB
    hbB hAB hbU hAU hbV hAV a' b' heq
  let Gχ := vectorH1Mul g χ hχ Aχ Bgχ hAχ hBgχ haχ hbgχ
  let Gψ := vectorH1Mul g ψ hψ Aψ Bgψ hAψ hBgψ haψ hbgψ
  have hmU : vectorOpenH1Isometry g U (HU a') =
      Gψ (vectorOpenH1Isometry g U (HU a)) := by
    exact (congrArg (vectorOpenH1Isometry g U)
      (h1_mul_metric qU gU hbU hAU (fun x : U => ψ x) (hψ.comp contMDiff_subtype_val)
        Aψ Bqψ Bgψ hAψ hBqψ hBgψ (fun x => haψ x) hbqψU hbgψU a)).trans
      (h1_mul_extension g U ψ hψ Aψ Bgψ hAψ hBgψ haψ hbgψ hbgψU (HU a)).symm
  have hmV : vectorOpenH1Isometry g V (HV b') =
      Gχ (vectorOpenH1Isometry g V (HV b)) := by
    exact (congrArg (vectorOpenH1Isometry g V)
      (h1_mul_metric qV gV hbV hAV (fun x : V => χ x) (hχ.comp contMDiff_subtype_val)
        Aχ Bqχ Bgχ hAχ hBqχ hBgχ (fun x => haχ x) hbqχV hbgχV b)).trans
      (h1_mul_extension g V χ hχ Aχ Bgχ hAχ hBgχ haχ hbgχ hbgχV (HV b)).symm
  have he : Gψ (vectorOpenH1Isometry g U (HU a)) =
      Gχ (vectorOpenH1Isometry g V (HV b)) := hmU.symm.trans (heg.trans hmV)
  have hn := vector_gradient_norm_compatible g φ χ hφ hχ Aφ Aχ Bgχ hAχ hBgχ
    haφ haχ hbgχ hnearχ ψ hψ Aψ Bgψ hAψ hBgψ haψ hbgψ hnearψ
    (vectorOpenH1Isometry g U (HU a)) (vectorOpenH1Isometry g V (HV b)) he
  simpa only [vector_open_gradient_physical_norm] using hn

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
