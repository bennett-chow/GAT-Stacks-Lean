/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPullback
import RicciFlow.Geometry.Operator.JointScalarConvergence

/-! # Limit of the terminal Laplacian on the actual prescribed slice maps -/
noncomputable section
open RicciFlow.Analysis.Compactness RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The spatial Laplacian of a varying scalar test converges with every
spatial derivative. This uses the same inverse metric and Christoffel jets
as the geometric convergence of the slice. -/
theorem closedTangent_laplacian_slice_jets
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (metric : MetricCInfConvergenceOnCompacts G g g) (p : M)
    (u : ℕ → M → ℝ) (v : M → ℝ) (hu : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u i))
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v)
    (jets : MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
      (fun i => scalarOnE (I := 𝓘(ℝ, E)) p (u i)) (scalarOnE (I := 𝓘(ℝ, E)) p v)) :
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
      (fun i => scalarOnE (I := 𝓘(ℝ, E)) p (laplacian (LeviCivita (G i)) (G i) (u i)))
      (scalarOnE (I := 𝓘(ℝ, E)) p (laplacian (LeviCivita g) g v)) := by
  let I := 𝓘(ℝ, E)
  let V := (extChartAt I p).target
  have op : IsOpen V := isOpen_extChartAt_target p
  let J := Fin (Module.finrank ℝ E)
  have smooth {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w V) (j : J) :
      ContDiffOn ℝ ∞ (partialDeriv j w) V :=
    (hw.fderiv_of_isOpen op (m := ∞) (by simp)).clm_apply contDiffOn_const
  have derivativeJets {w : ℕ → E → ℝ} {w₀ : E → ℝ} (hj : MapCInfConvergenceOnCompacts V w w₀)
      (hs : ∀ i, ContDiffOn ℝ ∞ (w i) V) (h₀ : ContDiffOn ℝ ∞ w₀ V) (j : J) :
      MapCInfConvergenceOnCompacts V (fun n => partialDeriv j (w n)) (partialDeriv j w₀) :=
    mapCInfConvergence_clm op (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E j))
      (hj.fderivOn op hs h₀) (fun n => (hs n).fderiv_of_isOpen op (m := ∞) (by simp))
      (h₀.fderiv_of_isOpen op (m := ∞) (by simp))
  have hs (n : ℕ) := scalarOnE_contDiffOn p (hu n)
  have h₀ := scalarOnE_contDiffOn p hv
  have hd (i : J) := derivativeJets jets hs h₀ i
  have hds (n : ℕ) (i : J) := smooth (hs n) i
  have hd₀s (i : J) := smooth h₀ i
  have hdd (i j : J) := derivativeJets (hd j) (fun n => hds n j) (hd₀s j) i
  have hdds (n : ℕ) (i j : J) := smooth (hds n j) i
  have hdd₀s (i j : J) := smooth (hd₀s j) i
  have gram (i j : J) := chartGram_mapCInf_of_metricConvergence G g g metric p i j
  have hA := mapCInfConvergence_chartInvGram_of_gram G g p op Subset.rfl gram
  have hΓ := mapCInfConvergence_chartChristoffel_of_gram G g p op Subset.rfl gram
  have gam (m : SmoothRiemannianMetric I M) (i j k : J) :
      ContDiffOn ℝ ∞ (chartChristoffel m p i j k) V :=
    (chartChristoffel_contDiffOn_interior m p i j k).mono op.interior_eq.ge
  have hΓs (n : ℕ) (i j k : J) := gam (G n) i j k
  have hΓ₀s (i j k : J) := gam g i j k
  have hAs (n : ℕ) (i j : J) := chartInvGramOnE_contDiffOn (G n) p i j
  have hA₀s (i j : J) := chartInvGramOnE_contDiffOn g p i j
  have hb (i j : J) := mapCInfConvergence_sum_on op
    (fun k => mapCInfConvergence_mul op (hΓ i j k) (hd k)
      (fun n => hΓs n i j k) (hΓ₀s i j k) (fun n => hds n k) (hd₀s k))
    (fun k n => (hΓs n i j k).mul (hds n k))
    (fun k => (hΓ₀s i j k).mul (hd₀s k))
  have hbs (n : ℕ) (i j : J) :=
    ContDiffOn.sum fun k (_ : k ∈ Finset.univ) => (hΓs n i j k).mul (hds n k)
  have hb₀s (i j : J) :=
    ContDiffOn.sum fun k (_ : k ∈ Finset.univ) => (hΓ₀s i j k).mul (hd₀s k)
  have hc := mapCInfConvergence_sum_on op
    (fun i => mapCInfConvergence_sum_on op
      (fun j => mapCInfConvergence_mul op (hA i j)
        (mapCInfConvergence_sub_on op (hdd i j) (hb i j)
          (fun n => hdds n i j) (hdd₀s i j) (fun n => hbs n i j) (hb₀s i j))
        (fun n => hAs n i j) (hA₀s i j)
        (fun n => (hdds n i j).sub (hbs n i j)) ((hdd₀s i j).sub (hb₀s i j)))
      (fun j n => (hAs n i j).mul ((hdds n i j).sub (hbs n i j)))
      (fun j => (hA₀s i j).mul ((hdd₀s i j).sub (hb₀s i j))))
    (fun i n => ContDiffOn.sum fun j _ =>
      (hAs n i j).mul ((hdds n i j).sub (hbs n i j)))
    (fun i => ContDiffOn.sum fun j _ =>
      (hA₀s i j).mul ((hdd₀s i j).sub (hb₀s i j)))
  have heq (a : SmoothRiemannianMetric I M) (w : M → ℝ)
      (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (z : E) (hz : z ∈ V) :
      laplacian (LeviCivita a) a w ((extChartAt I p).symm z) =
      ∑ i, ∑ j, chartInvGramOnE a p i j z *
        (partialDeriv i (partialDeriv j (scalarOnE (I := I) p w)) z -
          ∑ k, chartChristoffel a p i j k z *
            partialDeriv k (scalarOnE (I := I) p w) z) := by
    have hsrc : (extChartAt I p).symm z ∈ (chartAt E p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target hz
    rw [laplacian_eq_chart_hessian_trace a p hw hsrc]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def, (extChartAt I p).right_inv hz]
  exact hc.congr op (fun i z hz => heq (G i) (u i) (hu i) z hz) (fun z hz => heq g v hv z hz)

end RicciFlow.VolumeDichotomy
