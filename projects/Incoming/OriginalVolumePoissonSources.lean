/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVolumePoisson
import OriginalSquareTraceSources

/-! # Complex trace velocity in the original reference volume -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

/-- The current form Ω and the starting form θ are measured
relative to h. The target B is a density relative to the same h.
The equation uses the current volume, even at intermediate steps. -/
def nativeSquareVelocityContract (h θ Ω : DifferentialForm II M 2) : Prop :=
  ∀ (hh : IsReal11 h) (hhp : ∀ x, PosAt h x),
  IsReal11 θ → (∀ x, PosAt θ x) →
  ∀ (ho : IsReal11 Ω) (hop : ∀ x, PosAt Ω x),
  DifferentialForm.exteriorDerivative Ω = 0 →
  let J := canonicalRealTangentJ (E := E) (M := M)
  let q := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hhp
  let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hop
  let μ := riemannianVolumeMeasure II M q
  let ν := riemannianVolumeMeasure II M g
  let A := volumeRatio θ h
  let G := volumeRatio Ω h
  ∀ B : Sc, (∫ x, B x ∂μ) = ∫ x, A x ∂μ →
    ∃ w : Sc, (∫ x, w x ∂ν) = 0 ∧
      (∀ x, ΔG g w x = 2 * (B x - A x) / G x) ∧
      ∀ x, G x * relTrace Ω (manifoldDdc J w w.contMDiff) x = B x - A x

open private support_trace_eq from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportGain

/-- The velocity is mean zero in the changing form. Its trace
gives the prescribed density derivative in the fixed units. -/
theorem native_square_velocity :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
    let _ : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
    ∀ h θ Ω : DifferentialForm 𝓘(ℝ, E) M 2, nativeSquareVelocityContract h θ Ω := by
  intro E _ _ _ _ M _ _ _ _ _ _ _ h θ Ω
  unfold nativeSquareVelocityContract
  intro hh hhp ht htp ho hop hc J q g μ ν A G B hmass
  let q₀ := metricOfPositiveReal11Form J θ canonicalRealTangentJ_sq ht htp
  have ha : riemannianVolumeDensity q q₀ = A := funext
    (MixedTrace.gram_compatibility E M θ h h ht hh hh htp hhp).2.1
  have hG : riemannianVolumeDensity q g = G := funext
    (MixedTrace.gram_compatibility E M Ω h h ho hh hh hop hhp).2.1
  have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A := ha ▸ riemannianVolumeDensity_contMDiff q q₀
  let D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => B x - A x, B.contMDiff.sub hA⟩
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hD : (∫ x, D x ∂μ) = 0 := by
    have hB : Integrable B μ := B.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hi : Integrable A μ := hA.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    change (∫ x, B x - A x ∂μ) = 0
    rw [integral_sub hB hi, hmass, sub_self]
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  obtain ⟨w, ⟨hw, hΔ⟩, _⟩ := native_volume_poisson q g D hD
  have he (x : M) : ΔG g w x = 2 * (B x - A x) / G x := by
    rw [← hG]
    exact hΔ x
  refine ⟨w, hw, he, ?_⟩
  have hg : CanonicalKahler.Hermitian g :=
    metricOfPositiveReal11Form_J_isometry J Ω canonicalRealTangentJ_sq ho hop
  have hform : canonicalFundamentalForm g = Ω :=
    (canonicalFundamentalForm_unique g hg Ω
      (metricOfPositiveReal11Form_inverse_form J Ω canonicalRealTangentJ_sq ho hop)).symm
  have hd : DifferentialForm.exteriorDerivative (canonicalDC w) =
      manifoldDdc J w w.contMDiff := by
    unfold manifoldDdc
    rw [eq_manifoldDc_of_apply J w.contMDiff (canonicalDC_apply w)]
  intro x
  have htr := support_trace_eq g hg _ (isReal11_manifoldDdc w.contMDiff) x
  rw [hform] at htr
  have hl := covariantLaplacian_canonicalDC g hg (hform.symm ▸ hc) w x
  have hΔ' : laplacian (LeviCivita g) g w x = ΔG g w x := laplacian_levi_eq g w.contMDiff x
  rw [hΔ', he, hd, ← htr] at hl
  have hp : 0 < G x := volumeRatio_pos ho (hop x) hh (hhp x)
  field_simp at hl
  linarith only [hl]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_square_velocity))

end DifferentialGeometry.PDE.RicciFlow
end
