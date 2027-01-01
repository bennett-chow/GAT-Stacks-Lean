/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricCompactTestLocality
import RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily

/-! # Compact-test localization for the original proper-domain vector evolution -/
noncomputable section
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
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


/-- Cutoff localization preserves all actual moving pairings against every admitted compact test. -/
def nativeCompactVectorTestLocalityContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T) : Prop :=
  ∀ V : {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))},
    let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let q := (S.family.metric c).restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
      ∀ (χ : V.val → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (_hcomp : HasCompactSupport χ),
        ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
          ∃ haχ : ∀ x, |χ x| ≤ Aχ,
          ∃ hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ,
            let W := vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
            ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
              (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ y = 1) →
              let z := smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩
              ∀ (t : Icc (c - T) c) (a : TensorH1Compl q 1 0),
                vectorMetricFamilyMass q g F.metricBound F.connectionBound t (W a) z =
                  vectorMetricFamilyMass q g F.metricBound F.connectionBound t a z ∧
                vectorMetricFamilyEnergy q g F.metricBound F.connectionBound t (W a) z =
                  vectorMetricFamilyEnergy q g F.metricBound F.connectionBound t a z ∧
                vectorMetricFamilyRicci q g F.metricBound F.connectionBound F.ricciBound
                    t (W a) z =
                  vectorMetricFamilyRicci q g F.metricBound F.connectionBound F.ricciBound
                    t a z ∧
                vectorMetricFamilyFlux q g F.metricBound F.connectionBound F.ricciBound
                    t (W a) z =
                  vectorMetricFamilyFlux q g F.metricBound F.connectionBound F.ricciBound
                    t a z

open private proper_slab_evolution from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
/-- Original proper-slab geometry supplies every actual compact-test localization identity. -/
theorem native_compact_vector_test_locality
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCompactVectorTestLocalityContract (c := c) S hT := by
  unfold nativeCompactVectorTestLocalityContract
  intro V _σV q g
  obtain ⟨F⟩ := proper_slab_evolution S hS hT hKD V.val V.property
  refine ⟨F, ?_⟩
  intro χ hχ hcomp
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V.val => χ p.2) (univ ×ˢ (univ : Set V.val)) :=
    (hχ.comp contMDiff_snd).contMDiffOn
  obtain ⟨Aχ, Bχ, hAχ, hBχ, _hs, haχ, hbχ, _hcontinuous⟩ :=
    exists_vectorH1Weight_continuous q isOpen_univ hφ hcomp
      (fun _ _ => subset_rfl) (subset_univ (Icc (0 : ℝ) 1))
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  refine ⟨Aχ, Bχ, hAχ, hBχ, haχ t₀, hbχ t₀, ?_⟩
  intro W X hnear z t a
  exact vectorMetricFamily_compact_test_locality q g F.metricBound F.connectionBound
    F.ricciBound χ hχ Aχ Bχ hAχ hBχ (haχ t₀) (hbχ t₀) X hnear t a

end DifferentialGeometry.PDE.RicciFlow
end
