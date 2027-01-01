import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.Embedding

/-! Transport an actual harmonic function through the calibrated disk to the original metric. -/
noncomputable section
open Set Metric Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Analysis.Laplacian.MetricExtension
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))

theorem exists_original_function_of_calibrated_disk
    (Φ : PartialDiffeomorph 𝓘(ℝ, Std E) I (Std E) M ∞) {R : ℝ}
    (hR : ball (0 : Std E) R ⊆ Φ.source) (g : SmoothRiemannianMetric I M)
    (f : standardizedDisk E R → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ∃ w : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ w (calibratedImage Φ hR) ∧
      ∀ x : standardizedDisk E R, w (calibratedEmbedding Φ x) = f x ∧
        laplacian (LeviCivita g) g w (calibratedEmbedding Φ x) =
          laplacian (LeviCivita (calibratedPullbackMetric Φ hR g))
            (calibratedPullbackMetric Φ hR g) f x := by
  classical
  let U := calibratedImage Φ hR
  let e := calibratedDiffeomorph Φ hR
  let w (y : M) := if hy : y ∈ U then f (e.symm ⟨y,hy⟩) else 0
  have hw : (fun y : U => w y.val) = f ∘ e.symm := by
    funext y
    simp [w,y.property]
  have hws : ContMDiff I 𝓘(ℝ) ∞ (fun y : U => w y.val) := hw ▸ hf.comp e.symm.contMDiff
  have hwp (y : U) : ContMDiffAt I 𝓘(ℝ) ∞ w y.val := contMDiffAt_subtype_iff.mp (hws y)
  refine ⟨w, fun y hy => (hwp ⟨y,hy⟩).contMDiffWithinAt, fun x => ?_⟩
  have hcomp : (fun y : U => w y.val) ∘ e = f := by
    rw [hw]; funext z; simp
  refine ⟨congrFun hcomp x, ?_⟩
  change laplacian (LeviCivita g) g w (e x).val = _
  rw [← laplacian_restrictOpen_of_contMDiffAt g U ((hwp (e x)).of_le (by decide : 2 ≤ ∞)),
    ← laplacian_pullbackCross (g.restrictOpen U) e (hws.contMDiffAt.of_le (by decide : 2 ≤ ∞)),
    hcomp, calibratedPullbackMetric_eq]

end DifferentialGeometry
