/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredAmbientRicciLimit
import RicciFlow.VolumeDichotomy.CenteredLimitJets
import RicciFlow.VolumeDichotomy.ClosedKernelPotentialSliceJets
import RicciFlow.VolumeDichotomy.ClosedScalarChartDerivatives
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! # The full shrinking soliton tensor on a smoothly convergent slice -/
noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The simultaneous metric and positive kernel limits control the full norm
of Ric + Hess f − λg. Both the pole-time normalization c and the soliton
coefficient λ are fixed on the given slice. -/
theorem closedTangent_soliton_tensor_tendsto_of_density_jets
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hm : MetricCInfConvergenceOnCompacts G g R) (x : M) (k : ℕ → M → ℝ) (v : M → ℝ)
    (hk : ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (k n) ∧ ∀ y, 0 < k n y)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) (hp : ∀ y, 0 < v y)
    (hjets : MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) x).target
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) x (k n)) (scalarOnE (I := 𝓘(ℝ, E)) x v))
    (c coeff : ℝ) :
    let f (u : M → ℝ) (y : M) := -Real.log (u y) - c
    let A (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ) :=
      normSq0S m x 2 (metricRicciAt m x + hessTensorAt m (f u) x - coeff • metricTensor0S m x)
    Tendsto (fun i => A (G i) (k i)) atTop (𝓝 (A g v)) := by
  intro f A
  let V := (extChartAt 𝓘(ℝ, E) x).target
  let ξ := extChartAt 𝓘(ℝ, E) x x
  have hV : IsOpen V := isOpen_extChartAt_target x
  have hξ : ξ ∈ V := (extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x)
  let a (n : ℕ) := scalarOnE (I := 𝓘(ℝ, E)) x (k n)
  let b := scalarOnE (I := 𝓘(ℝ, E)) x v
  have hb : ContDiffOn ℝ ∞ b V := scalarOnE_contDiffOn x hv
  have ha : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) V ∧ MapsTo (a n) V (Ioi 0) :=
    hk.mono fun n hn => ⟨scalarOnE_contDiffOn x hn.1, fun y _ => hn.2 _⟩
  have h := closedKernelPotential_slice_coordinate_jets hV hjets ha hb (fun _ _ => hp _) c
  have H (u w : E) := closedScalar_slice_derivatives_of_smooth_convergence hV h
    (ha.mono fun n hn => ((hn.1.log (fun y hy => (hn.2 hy).ne')).neg.sub contDiffOn_const))
    ((hb.log (fun _ _ => (hp _).ne')).neg.sub contDiffOn_const) hξ u w
  have hΓ i j k' := tendsto_of_cInf (mapCInfConvergence_chartChristoffel_of_gram G g x
    hV Subset.rfl (fun l m => chartGram_mapCInf_of_metricConvergence G g R hm x l m) i j k') hξ
  have hH (u w : TangentSpace 𝓘(ℝ, E) x) := centeredLimit_hessian_of_coordinate_jets G g
    (fun i => f (k i)) (f v) x hΓ (fun i => (H (chartModelBasis E i) 0).1)
      (fun i j => (H (chartModelBasis E i) (chartModelBasis E j)).2) u w
  have hM (u w : TangentSpace 𝓘(ℝ, E) x) := centeredLimit_inner_tendsto G g R hm x
    (fun _ => u) (fun _ => w) u w tendsto_const_nhds tendsto_const_nhds
  let T (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ) :=
    metricRicciAt m x + hessTensorAt m (f u) x - coeff • metricTensor0S m x
  apply tendsto_normSq0S_of_chart_components G g x (fun i => T (G i) (k i)) (T g v)
    (fun i j => hM _ _)
  intro slots
  let e j := chartBasisVecFiber (I := 𝓘(ℝ, E)) x (slots j) x
  have he : e = vec2 (I := 𝓘(ℝ, E)) (e 0) (e 1) := by
    funext j
    fin_cases j <;> rfl
  have hRic := centeredLimit_ricci_tendsto G g R hm x (fun _ => e 0) (fun _ => e 1)
    (e 0) (e 1) tendsto_const_nhds tendsto_const_nhds
  have hval (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ) :
      (metricRicciAt m x + hessTensorAt m (f u) x - coeff • metricTensor0S m x) e =
        ricciTensor m x (e 0) (e 1) + hessFun m (f u) x (e 0) (e 1) -
          coeff * m.inner x (e 0) (e 1) := by
    conv_lhs => rw [he]
    simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
      smul_eq_mul, metricRicciAt_apply_eq_ricciTensor,
      hessTensorAt_apply, metricTensor0S_apply]
    rfl
  change Tendsto (fun i => T (G i) (k i) e) atTop (𝓝 (T g v e))
  simp only [T, hval]
  exact (hRic.add (hH (e 0) (e 1))).sub ((hM (e 0) (e 1)).const_mul coeff)

end RicciFlow.VolumeDichotomy
