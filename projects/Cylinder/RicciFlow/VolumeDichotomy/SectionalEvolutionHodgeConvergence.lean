import RicciFlow.VolumeDichotomy.RankOneCurvatureJets
import RicciFlow.VolumeDichotomy.SectionalEvolutionHodge

/-! Actual Hodge matrix convergence from smooth metric convergence and
convergence of the chosen tangent vectors in one chart trivialization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private theorem multilinear_eval_coordinate_sum
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r d : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin r => W) ℝ)
    (B : Fin d → W) (v : Fin r → W) (c : Fin r → Fin d → ℝ)
    (hv : ∀ k, v k = ∑ j, c k j • B j) :
    T v = ∑ slots : Fin r → Fin d, (∏ k, c k (slots k)) * T (fun k => B (slots k)) := by
  classical
  have heq : v = fun k => ∑ j, c k j • B j := funext hv
  rw [heq]
  change T.toMultilinearMap (fun k => ∑ j, c k j • B j) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro slots _
  exact T.toMultilinearMap.map_smul_univ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Actual components of a tangent vector in the fixed chart trivialization. -/
def sectionalChartVectorCoefficients (p y : M) (v : TangentSpace I y)
    (i : CoordinateIdx (𝕜 := ℝ) E) : ℝ :=
  (chartModelBasis E).repr ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y v) i

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem chart_vector_coordinate_expansion (p y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet) (v : TangentSpace I y) :
    v = ∑ i : CoordinateIdx (𝕜 := ℝ) E,
      sectionalChartVectorCoefficients p y v i • chartBasisVecFiber (I := I) p i y := by
  have hs := congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ y)
    ((chartModelBasis E).sum_repr
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y v))
  rw [map_sum] at hs
  simp only [map_smul] at hs
  rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hy] at hs
  exact hs.symm

/-- No curvature coefficient convergence is assumed: it is produced from the
smooth metric Gram convergence. The only frame convergence hypothesis concerns
actual tangent-vector components in the same chart trivialization. -/
theorem pointwiseHorizontalHodgeMatrix_tendsto_of_smooth_metric_charts
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (g n) p i j) (chartGramOnE g₀ p i j))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀))
    (b : ∀ n, Fin 3 → TangentSpace I ((extChartAt I p).symm (z n)))
    (b₀ : Fin 3 → TangentSpace I ((extChartAt I p).symm z₀))
    (hb : ∀ i j, Tendsto (fun n => sectionalChartVectorCoefficients p
      ((extChartAt I p).symm (z n)) (b n i) j) atTop
        (𝓝 (sectionalChartVectorCoefficients p ((extChartAt I p).symm z₀) (b₀ i) j))) :
    Tendsto (fun n => pointwiseHorizontalHodgeMatrix (g n)
      ((extChartAt I p).symm (z n)) (b n)) atTop
        (𝓝 (pointwiseHorizontalHodgeMatrix g₀ ((extChartAt I p).symm z₀) b₀)) := by
  let D := RealTimeInterval.univ 0
  let S (n : ℕ) : SolutionOn (I := I) (M := M) D := { base := { metric := fun _ => g n } }
  let S₀ : SolutionOn (I := I) (M := M) D := { base := { metric := fun _ => g₀ } }
  have hjets := Perelman.KappaSolutions.spatial_curvature_jets_mapCInf_of_gram
    S S₀ (fun _ => 0) 0 p hW hWt hgram 0
  have hcomponents (slots : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
      MapCInfConvergenceOnCompacts W
        (fun n y => metricRm04 (g n) ((extChartAt I p).symm y)
          (fun k => chartBasisVecFiber (I := I) p (slots k) ((extChartAt I p).symm y)))
        (fun y => metricRm04 g₀ ((extChartAt I p).symm y)
          (fun k => chartBasisVecFiber (I := I) p (slots k) ((extChartAt I p).symm y))) := by
    have h := mapCInf_apply hW hjets
      (fun n => contDiffOn_pi.mpr (fun v =>
        tensor_field_chart_components_contDiffOn (nablaKRm04Field (S n) 0 0) p hWt v))
      (contDiffOn_pi.mpr (fun v =>
        tensor_field_chart_components_contDiffOn (nablaKRm04Field S₀ 0 0) p hWt v)) slots
    simpa only [nablaKRm04Field_zero, SolutionFamily.rm04, S, S₀] using h
  have hzn : Tendsto z atTop (𝓝[K] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall hzK⟩
  have hx (y : E) (hy : y ∈ K) :
      (extChartAt I p).symm y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    have h := (extChartAt I p).map_target (hWt (hKW hy))
    simpa only [extChartAt_source_eq_chartAt_source, TangentBundle.trivializationAt_baseSet] using h
  have hc (slots : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
      Tendsto (fun n => metricRm04 (g n) ((extChartAt I p).symm (z n))
        (fun k => chartBasisVecFiber (I := I) p (slots k) ((extChartAt I p).symm (z n)))) atTop
      (𝓝 (metricRm04 g₀ ((extChartAt I p).symm z₀)
        (fun k => chartBasisVecFiber (I := I) p (slots k) ((extChartAt I p).symm z₀)))) :=
    (tendstoUniformlyOn_of_cPConvergence ((hcomponents slots) K hK hKW 0)).tendsto_comp
      (((tensor_field_chart_components_contDiffOn (metricRm04 g₀) p hWt slots).continuousOn.mono
        hKW) z₀ hz₀) hzn
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let order : Fin 4 → Fin 3 := ![(horizontalHodgePair i).1, (horizontalHodgePair i).2,
    (horizontalHodgePair j).2, (horizontalHodgePair j).1]
  have hl := tendsto_finsetSum Finset.univ (fun slots (_ : slots ∈ Finset.univ) =>
    (tendsto_finsetProd Finset.univ (fun k (_ : k ∈ Finset.univ) =>
      hb (order k) (slots k))).mul (hc slots))
  convert hl using 1
  · funext n
    exact multilinear_eval_coordinate_sum (metricRm04 (g n) ((extChartAt I p).symm (z n)))
      (fun q => chartBasisVecFiber (I := I) p q ((extChartAt I p).symm (z n)))
      (fun k => b n (order k)) _ (fun k =>
        chart_vector_coordinate_expansion p _ (hx (z n) (hzK n)) (b n (order k)))
  · congr 1
    exact (multilinear_eval_coordinate_sum (metricRm04 g₀ ((extChartAt I p).symm z₀))
      (fun q => chartBasisVecFiber (I := I) p q ((extChartAt I p).symm z₀))
      (fun k => b₀ (order k)) _ (fun k =>
        chart_vector_coordinate_expansion p _ (hx z₀ hz₀) (b₀ (order k))))

end RicciFlow.VolumeDichotomy
