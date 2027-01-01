/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePrescribedQuotientAction
import RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource
import RicciFlow.Analysis.Sobolev.VectorWeightedCutoff
import RicciFlow.Analysis.Sobolev.VectorSupportedH1Localization

/-! # Local native H1 control by actual moving quotient energy -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Actual quotient weighted mass is the moving energy, and controls the
supported local native H1 field together with its weighted covariant energy. -/
def nativeLocalizedQuotientEnergyContract
    (q g : SmoothRiemannianMetric I M) {C K : ℝ}
    (hmetric : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hconn : VectorConnectionBound q g K)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (Ak Ai Bi : ℝ) (hAk : 0 ≤ Ak) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (hak : ∀ x, |k x| ≤ Ak) (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (q.inner x (gradFun q (fun y => (k y)⁻¹) x)
      (gradFun q (fun y => (k y)⁻¹) x)) ≤ Bi)
    (U : TopologicalSpace.Opens M) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Af Bf : ℝ) (hAf : 0 ≤ Af) (hBf : 0 ≤ Bf) (haf : ∀ x, |φ x| ≤ Af)
    (hbf : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ Bf)
    (hsupp : tsupport φ ⊆ (U : Set M)) (C₀ C₁ : ℝ≥0) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let hi := k.contMDiff.inv₀ (fun x => (hpos x).ne')
  let W := vectorH1Mul q (fun x => (k x)⁻¹) hi Ai Bi hAi hBi hai hbi
  let L := vectorL2Mul q (fun x => (k x)⁻¹) hi Ai hAi hai
  let H₁ := vectorH1MetricEquiv q g hmetric hconn
  let H₂ := vectorL2MetricEquiv q g hmetric
  let Local := (exists_unique_vectorH1_cutoff_localization g U φ hφ
    Af Bf hAf hBf haf hbf hsupp).choose
  ∀ a : TensorH1Compl q 1 0,
    let v := TensorH1ComplToTensorL2 q 1 0 a
    let z := H₁ (W a)
    let u := TensorH1ComplToTensorL2 g 1 0 z
    let G := tensorCovGradL2Compl g 1 0 z
    let Energy := ⟪H₂ (L v), H₂ v⟫_ℝ
    let Diss := ⟪tensor11L2Mul g k k.contMDiff Ak hAk hak G, G⟫_ℝ
    ⟪vectorL2Mul g k k.contMDiff Ak hAk hak u, u⟫_ℝ = Energy ∧
      ‖Local z‖ ^ 2 ≤ ((C₀ : ℝ) + 2 * (C₁ : ℝ)) * Energy + 2 * (C₀ : ℝ) * Diss

open private l2_weight_transport from
  RicciFlow.Geometry.Flow.RicciFlow.NativePrescribedQuotientAction in
open private inverse_multiplier from RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource in
/-- The same native quotient field has exact weighted mass and supported local H1 control. -/
theorem native_localized_quotient_energy
    (q g : SmoothRiemannianMetric I M) {C K : ℝ}
    (hmetric : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hconn : VectorConnectionBound q g K)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (Ak Ai Bi : ℝ) (hAk : 0 ≤ Ak) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (hak : ∀ x, |k x| ≤ Ak) (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (q.inner x (gradFun q (fun y => (k y)⁻¹) x)
      (gradFun q (fun y => (k y)⁻¹) x)) ≤ Bi)
    (U : TopologicalSpace.Opens M) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Af Bf : ℝ) (hAf : 0 ≤ Af) (hBf : 0 ≤ Bf) (haf : ∀ x, |φ x| ≤ Af)
    (hbf : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ Bf)
    (hsupp : tsupport φ ⊆ (U : Set M)) (C₀ C₁ : ℝ≥0)
    (hval : ∀ x, φ x ^ 2 ≤ (C₀ : ℝ) * k x)
    (hgrad : ∀ x, g.inner x (gradFun g φ x) (gradFun g φ x) ≤ (C₁ : ℝ) * k x) :
    nativeLocalizedQuotientEnergyContract q g hmetric hconn k hpos
      Ak Ai Bi hAk hAi hBi hak hai hbi U φ hφ Af Bf hAf hBf haf hbf hsupp C₀ C₁ := by
  unfold nativeLocalizedQuotientEnergyContract
  intro _σ hi W L H₁ H₂ Local a v z u G Energy Diss
  have hu : u = H₂ (L v) := by
    exact (DFunLike.congr_fun (vectorH1MetricEquiv_toL2 q g hmetric hconn) (W a)).trans
      (congrArg H₂ (DFunLike.congr_fun
        (vectorH1Mul_toL2 q (fun x => (k x)⁻¹) hi Ai Bi hAi hBi hai hbi) a))
  have hku : vectorL2Mul g k k.contMDiff Ak hAk hak u = H₂ v := by
    rw [hu]
    change vectorL2Mul g k k.contMDiff Ak hAk hak
      (vectorL2MetricEquiv q g hmetric
        (vectorL2Mul q (fun x => (k x)⁻¹) hi Ai hAi hai v)) = _
    rw [l2_weight_transport]
    exact inverse_multiplier g k hpos Ak Ai hAk hAi hak hai (H₂ v)
  have hm : ⟪vectorL2Mul g k k.contMDiff Ak hAk hak u, u⟫_ℝ = Energy := by
    rw [hku, hu]
    exact real_inner_comm _ _
  refine ⟨hm, ?_⟩
  have hn := (exists_unique_vectorH1_cutoff_localization g U φ hφ
    Af Bf hAf hBf haf hbf hsupp).choose_spec.1.2.2 z
  change ‖Local z‖ = ‖vectorH1Mul g φ hφ Af Bf hAf hBf haf hbf z‖ at hn
  rw [hn]
  have hbound := vectorH1Mul_weighted_bound_sq g k φ k.contMDiff hφ
    Ak Af Bf hAk hAf hBf hak haf hbf C₀ C₁ hval hgrad z
  change ‖vectorH1Mul g φ hφ Af Bf hAf hBf haf hbf z‖ ^ 2 ≤
    ((C₀ : ℝ) + 2 * (C₁ : ℝ)) *
      ⟪vectorL2Mul g k k.contMDiff Ak hAk hak u, u⟫_ℝ + 2 * (C₀ : ℝ) * Diss at hbound
  rw [hm] at hbound
  exact hbound

end DifferentialGeometry.PDE.RicciFlow
end
