import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.Transport
import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.Conductivity
import RicciFlow.CheegerNaber2015.CodimensionTwo.GeometricDirichlet.OriginalSolutions

/-! Harmonic affine-boundary replacements on the original embedded comparison disk. -/
universe u
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
  Analysis.Laplacian.MetricExtension
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))
local notation:max "Mat" e:arg => Matrix (Fin (Module.finrank ℝ e)) (Fin (Module.finrank ℝ e)) ℝ

theorem exists_replacements_in_calibrated_disk (hd : 2 ≤ Module.finrank ℝ E) {s r R : ℝ}
    (hr : 0 < r) (hsr : s < r) (hrR : r < R) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ 1 / 2 → ∃ δ > (0 : ℝ),
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M) (Φ : PartialDiffeomorph 𝓘(ℝ, Std E) I (Std E) M ∞),
      ball (0 : Std E) R ⊆ Φ.source →
      (∀ z ∈ ball (0 : Std E) r, ∀ i j, |pullbackMetricCoefficients g Φ z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) - (1 : Mat E) i j| < δ) →
      ∀ j : Fin (Module.finrank ℝ E), ∃ (w : M → ℝ) (v : Std E → ℝ),
        ContMDiffOn I 𝓘(ℝ) ∞ w (Φ '' ball 0 R) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        ContinuousOn v (closedBall 0 r) ∧ (∀ z ∈ sphere 0 r, v z = z j) ∧
        (∀ z ∈ closedBall 0 r, |v z| ≤ r) ∧ (∀ z ∈ closedBall (0 : Std E) s,
          w (Φ z) = v z ∧ laplacian (LeviCivita g) g w (Φ z) = 0) ∧
        (∫ z in ball (0 : Std E) r, ‖DeGiorgi.smoothGradField v z - EuclideanSpace.single j 1‖
          ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ C * ε ∧
        (eLpNorm (fun z => v z - z j) 2 (volume.restrict (ball 0 r))).toReal ≤ C * ε := by
  obtain ⟨C,hC,H⟩ := exists_harmonic_replacement_in_original_chart
    (I := 𝓘(ℝ,E)) (M := standardizedDisk E R) hd hr hsr hrR
  refine ⟨C,hC,fun ε hε he => ?_⟩
  obtain ⟨δ,hδ,Hδ⟩ := exists_conductivity_tolerance (Module.finrank ℝ E) hε
  refine ⟨δ,hδ,fun {M} _ _ _ _ g Φ hR hg j => ?_⟩
  let a : standardizedDisk E R := ⟨0,by
    change toEuclidean (0 : E) ∈ ball 0 R
    simpa using hr.trans hrR⟩
  let q := calibratedPullbackMetric Φ hR g
  have ha : ball (0 : Std E) R ⊆ chartTargetEuclid (I := 𝓘(ℝ,E)) a := by
    rw [chartTargetEuclid_standardizedDisk]
  have hA z (hz : z ∈ ball (0 : Std E) r) :
      ∀ ξ, ‖DeGiorgi.matMulE (Matrix.of (fun i j => weightedInvGramOnEuclid q a i j z)) ξ - ξ‖
        ≤ ε * ‖ξ‖ := by
    let G : Mat E := Matrix.of (fun i j => gramOnEuclid q a i j z)
    have hg' i j' : |G i j' - (1 : Mat E) i j'| < δ := by
      change |gramOnEuclid (calibratedPullbackMetric Φ hR g) a i j' z - _| < δ
      rw [calibratedPullbackMetric_gram Φ hR g a (ball_subset_ball hrR.le hz)]
      exact hg z hz i j'
    exact Hδ G hg'
  obtain ⟨f,v,hf,hv,hvc,hb,hsup,hgeom,hE,hF⟩ := H q a ha ε hε.le he hA j
  obtain ⟨w,hw,hcomp⟩ := exists_original_function_of_calibrated_disk Φ hR g f hf
  have hm : Φ '' ball 0 R ⊆ (calibratedImage Φ hR : Set M) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨(toEuclidean (E := E)).symm z, ?_, ?_⟩
    · change toEuclidean ((toEuclidean (E := E)).symm z) ∈ ball 0 R
      simpa using hz
    · change Φ (toEuclidean ((toEuclidean (E := E)).symm z)) = Φ z
      rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨w,v,hw.mono hm,hv,hvc,hb,hsup,fun z hz => ?_,hE,hF⟩
  have hzR := (closedBall_subset_ball (hsr.trans hrR)) hz
  let x := (extChartAt 𝓘(ℝ,E) a).symm ((toEuclidean (E := E)).symm z)
  have hx : calibratedEmbedding Φ x = Φ z := by
    change Φ (toEuclidean (x : E)) = Φ z
    rw [show (x : E) = _ from chartParameter_standardizedDisk a z hzR]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hval,hlap⟩ := hcomp x
  rw [hx] at hval hlap
  exact ⟨hval.trans (hgeom z hz).1,hlap.trans (hgeom z hz).2⟩

end DifferentialGeometry
