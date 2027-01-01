/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredAmbientRicciLimit
import RicciFlow.VolumeDichotomy.CenteredFlowChartCurvature
import RicciFlow.VolumeDichotomy.CenteredLimitJets
import RicciFlow.VolumeDichotomy.ClosedKernelPotentialSliceJets
import RicciFlow.VolumeDichotomy.ClosedScalarChartDerivatives
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # The actual Perelman scalar bracket under smooth density and metric convergence

The logarithmic potential is computed from the same convergent positive
density. Its constant normalization c and the physical age tau are fixed
on this slice. No scalar-bracket convergence is assumed as a replacement.
The signs agree with Chow et al., Techniques and Applications III, chapter17
(source MSM163/tex/chapters/chapter17.tex), the bracket preceding equation
notes_and_commentary:lbl18 and the backward-age convention in lbl16.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Positive density jets and actual smooth metric convergence control all
terms of the differential Perelman bracket, including the physical Laplacian. -/
theorem closedTangent_scalar_bracket_tendsto_of_density_jets
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hm : MetricCInfConvergenceOnCompacts G g R) (x : M) (k : ℕ → M → ℝ) (v : M → ℝ)
    (hk : ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (k n) ∧ ∀ y, 0 < k n y)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) (hp : ∀ y, 0 < v y)
    (hjets : MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) x).target
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) x (k n)) (scalarOnE (I := 𝓘(ℝ, E)) x v))
    (c τ : ℝ) :
    let f (u : M → ℝ) (y : M) := -Real.log (u y) - c
    Tendsto (fun i => perelmanDifferentialBracket (G i) τ (f (k i)) x) atTop
      (𝓝 (perelmanDifferentialBracket g τ (f v) x)) := by
  intro f
  let V := (extChartAt 𝓘(ℝ, E) x).target
  let ξ := extChartAt 𝓘(ℝ, E) x x
  have hV : IsOpen V := isOpen_extChartAt_target x
  have hξ : ξ ∈ V := (extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x)
  have hleft := (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
  let a (n : ℕ) := scalarOnE (I := 𝓘(ℝ, E)) x (k n)
  let b := scalarOnE (I := 𝓘(ℝ, E)) x v
  have hb : ContDiffOn ℝ ∞ b V := scalarOnE_contDiffOn x hv
  have ha : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) V ∧ MapsTo (a n) V (Ioi 0) :=
    hk.mono fun n hn => ⟨scalarOnE_contDiffOn x hn.1, fun y _ => hn.2 _⟩
  have hpot := closedKernelPotential_slice_coordinate_jets hV hjets ha hb
    (fun _ _ => hp _) c
  have h (u w : E) := closedScalar_slice_derivatives_of_smooth_convergence hV hpot
    (ha.mono fun n hn => ((hn.1.log (fun y hy => (hn.2 hy).ne')).neg.sub contDiffOn_const))
    ((hb.log (fun _ _ => (hp _).ne')).neg.sub contDiffOn_const) hξ u w
  have hd i := (h (chartModelBasis E i) 0).1
  have hdd i j := (h (chartModelBasis E i) (chartModelBasis E j)).2
  have hΓ i j z := tendsto_of_cInf (mapCInfConvergence_chartChristoffel_of_gram G g x
    hV Subset.rfl (fun l m => chartGram_mapCInf_of_metricConvergence G g R hm x l m)
      i j z) hξ
  have hInv i j : Tendsto (fun n => chartInvGramMatrix (G n) x x i j) atTop
      (𝓝 (chartInvGramMatrix g x x i j)) := by
    simpa only [chartInvGramOnE_def, ξ, hleft] using
      tendsto_of_cInf (mapCInfConvergence_chartInvGram_of_gram G g x hV Subset.rfl
        (fun l m => chartGram_mapCInf_of_metricConvergence G g R hm x l m) i j) hξ
  have hH i j : Tendsto (fun n => chartHessianTensor (G n) x (f (k n)) i j x) atTop
      (𝓝 (chartHessianTensor g x (f v) i j x)) := by
    simp only [chartHessianTensor_def]
    exact (hdd i j).sub (tendsto_finsetSum Finset.univ (fun z _ => (hΓ i j z).mul (hd z)))
  have hsource : ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f (k n)) := by
    filter_upwards [hk] with n hn
    intro y
    exact (((Real.contDiffAt_log.mpr (hn.2 y).ne').comp_contMDiffAt
      (f := k n) (x := y) (hn.1 y)).neg.sub contMDiffAt_const)
  have hlimit : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f v) := by
    intro y
    exact (((Real.contDiffAt_log.mpr (hp y).ne').comp_contMDiffAt
      (f := v) (x := y) (hv y)).neg.sub contMDiffAt_const)
  have hLap : Tendsto (fun n => laplacian (LeviCivita (G n)) (G n) (f (k n)) x) atTop
      (𝓝 (laplacian (LeviCivita g) g (f v) x)) := by
    have htr := tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => (hInv i j).mul (hH i j)))
    rw [← laplacian_eq_chart_hessian_trace g x hlimit (mem_chart_source E x)] at htr
    apply htr.congr'
    filter_upwards [hsource] with n hn
    exact (laplacian_eq_chart_hessian_trace (G n) x hn (mem_chart_source E x)).symm
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source E x
  have hxint : ξ ∈ interior V := by simpa only [hV.interior_eq] using hξ
  have hGrad := centeredLimit_gradient_sq_of_coordinate_jets G g
    (fun n => f (k n)) (f v) x hxbase hxint hInv hd
  have hScalar := ((hm {x} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt
    isCompact_singleton).tendsto_at (mem_singleton x)
  have hValue : Tendsto (fun n => f (k n) x) atTop (𝓝 (f v x)) := by
    simpa only [scalarOnE, ξ, hleft, f] using tendsto_of_cInf hpot hξ
  simpa only [perelmanDifferentialBracket] using
    (((((hLap.const_mul 2).sub hGrad).add hScalar).const_mul τ).add hValue).sub_const
      (Module.finrank ℝ E : ℝ)

end RicciFlow.VolumeDichotomy
