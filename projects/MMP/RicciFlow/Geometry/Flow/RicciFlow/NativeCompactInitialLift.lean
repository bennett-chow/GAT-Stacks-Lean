/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelApproximation

/-! # Restriction of a compact source and its physical energy -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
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

/-- A single minimal lift on the reference open set works at every
comparable physical metric. Its energy is the full ambient energy. -/
def nativeCompactInitialLiftContract (W : TopologicalSpace.Opens M) : Prop :=
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  ∀ (q : SmoothRiemannianMetric I W) (v : M → ℝ),
    ContMDiff I 𝓘(ℝ) ∞ v → HasCompactSupport v → tsupport v ⊆ (W : Set M) →
    let f := fun x : W => v (x : M)
    let μ := riemannianVolumeMeasure I W q
    HasCompactSupport f ∧ ∃ z : TensorH1Compl q 0 0,
      (scalarH1ToL2 q z : W → ℝ) =ᵐ[μ] f ∧
      ∀ (g : SmoothRiemannianMetric I M) (C : ℝ)
        (hb : MetricUniformEquivalentOn (univ : Set W) q (g.restrictOpen W) C),
        let h := g.restrictOpen W
        let b := scalarH1MetricEquiv q h hb z
        scalarMinimalEnergy h b b = ∫ x, normGradSqFun g v x ∂riemannianVolumeMeasure I M g ∧
          ∀ x : W, laplacian (LeviCivita h) h f x = laplacian (LeviCivita g) g v (x : M)

/-- Restrict the actual scalar without a boundary cutoff. Its gradient
is zero off the open set, so integrating loses no energy. -/
theorem native_compact_initial_lift (W : TopologicalSpace.Opens M) :
    nativeCompactInitialLiftContract (I := I) W := by
  unfold nativeCompactInitialLiftContract
  intro _σW q v hv hc hs f μ
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hv.comp contMDiff_subtype_val
  have hfc : HasCompactSupport f := by
    have hK := Topology.IsInducing.subtypeVal.isCompact_preimage' hc
      (show tsupport v ⊆ Set.range (Subtype.val : W → M) from
        fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ ((isClosed_tsupport v).preimage continuous_subtype_val)
    intro x hx
    exact subset_tsupport v hx
  refine ⟨hfc, smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q f hf hfc⟩, ?_, ?_⟩
  · rw [scalarH1ToL2_smoothToTensorH1Compl]
    have ht := (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q f hf hfc) 2).coeFn_toLp
    simpa only [SmoothCcTensor.scalar0_ofScalar] using ht
  intro g C hb h b
  refine ⟨?_, laplacian_restrictOpen g W v hv⟩
  have he : scalarMinimalEnergy h b b =
      ∫ x, normGradSqFun h f x ∂riemannianVolumeMeasure I W h := by
    unfold b
    rw [scalarH1MetricEquiv_ofScalar, scalarMinimalEnergy_smoothToTensorH1Compl]
    simp only [SmoothCcTensor.scalar0_ofScalar]
    rfl
  have hgrad (x : W) : normGradSqFun h f x = normGradSqFun g v (x : M) := by
    have hdu := gradFun_restrictOpen g W v x
      (hv.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hdu
    rw [normGradSqFun_def, normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show gradFun h f x = gradFun g v (x : M) from hdu]
  have hz (x : M) (hx : x ∉ (W : Set M)) : normGradSqFun g v x = 0 := by
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))]
    simp
  have hm : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g W, hm.integral_map]
  exact integral_congr_ae (ae_of_all _ hgrad)

end DifferentialGeometry.PDE.RicciFlow
end
