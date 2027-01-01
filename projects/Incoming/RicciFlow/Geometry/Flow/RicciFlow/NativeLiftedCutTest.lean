/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenCutSequence

/-! # The same compact test on the domain and the ambient space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Reference L² extensions and physical lifts represent the same
class for every smooth moving metric. Tests are supported in the open. -/
def nativeLiftedCutTestContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ W : TopologicalSpace.Opens M,
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let μ := riemannianVolumeMeasure II M g
    let ν := riemannianVolumeMeasure II W (g.restrictOpen W)
    (∀ (q : SmoothRiemannianMetric II M)
        (z : Lp ℝ 2 (riemannianVolumeMeasure II W (q.restrictOpen W))),
      (scalarOpenL2Isometry q W z : M → ℝ) =ᵐ[μ] nativeSublevelLift W z) ∧
    (∀ (f : W → ℝ) (B : ℝ), (∀ᵐ x ∂μ, |nativeSublevelLift W f x| ≤ B) →
      ∀ᵐ x ∂ν, |f x| ≤ B) ∧
    ∀ χ : C^∞⟮II, M; ℝ⟯, HasCompactSupport χ → tsupport (χ : M → ℝ) ⊆ (W : Set M) →
      let η : C^∞⟮II, W; ℝ⟯ := ⟨fun x => χ x, χ.contMDiff.comp contMDiff_subtype_val⟩
      HasCompactSupport η ∧
      (∫ x, |ΔG g χ x| ∂μ) = (∫ x, |ΔG (g.restrictOpen W) η x| ∂ν) ∧
      ∀ (a : M → ℝ) (d : W → ℝ), d =ᵐ[ν] (fun x : W => a x) →
        (∫ x, a x * χ x ∂μ) = ∫ x, d x * η x ∂ν

open private lap_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit
open private rawExtension_not_mem from
  RicciFlow.Analysis.Integration.L2.ScalarOpenExtension

/-- The restriction is evaluated on the same compact test, including
when the reference and integration metrics differ. -/
theorem native_lifted_cut_test (g : SmoothRiemannianMetric II M) :
    nativeLiftedCutTestContract g := by
  classical
  intro W _σ μ ν
  have hm := W.isOpenEmbedding'.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · intro q z
    have ha : μ ≪ riemannianVolumeMeasure II M q := by
      unfold μ
      rw [riemannianVolumeMeasure_eq_withDensity q g]
      exact withDensity_absolutelyContinuous _ _
    refine (ha.ae_eq (scalarOpenL2Isometry_coe q W z)).trans (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ W
    · exact (Subtype.val_injective.extend_apply (z : W → ℝ) 0 ⟨x, hx⟩).trans
        (show nativeSublevelLift W z x = z ⟨x, hx⟩ from dite_eq_left hx).symm
    exact (rawExtension_not_mem W z hx).trans
      (show nativeSublevelLift W z x = 0 from dite_eq_right hx).symm
  · intro f B hb
    have hu : ∀ᵐ x ∂μ.restrict (W : Set M), |nativeSublevelLift W f x| ≤ B :=
      ae_restrict_of_ae hb
    rw [← map_riemannianVolumeMeasure_restrictOpen g W, hm.ae_map_iff] at hu
    filter_upwards [hu] with x hx
    rwa [show nativeSublevelLift W f x = f x from dite_eq_left x.property] at hx
  intro χ hc hs η
  have ht := (native_compact_initial_lift (I := II) W (g.restrictOpen W)
    χ χ.contMDiff hc hs).1
  refine ⟨ht, lap_transfer g W η χ hs (fun _ => rfl), ?_⟩
  intro a d he
  have hz (x : M) (hx : x ∉ (W : Set M)) : a x * χ x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g W, hm.integral_map]
  exact integral_congr_ae (he.symm.mono fun x hx => congrArg (· * η x) hx)

end DifferentialGeometry.PDE.RicciFlow
end
