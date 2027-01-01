/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeCoframeDevelopmentData
import RicciFlow.Geometry.Connection.MeanStructureEquation
import RicciFlow.Geometry.Connection.BilinearCoordinatesNorm
import RicciFlow.Analysis.Distribution.StructureApproximation

/-! # Lie identities of the actual geometric torsion-mean limit

Summable actual gauge corrections construct the nondegenerate coframe limit.
The actual coframe structure equation then proves skewness and Jacobi for the
negative torsion-mean limit when the genuine fluctuation tends uniformly to
zero. Neither chart convergence nor a structure equation is assumed.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual negative torsion-mean limit of summably corrected geometric
frames is skew and satisfies Jacobi. The limit and fluctuation assumptions
are on the genuine tensors in the actual coframes, not on formal structure
coefficients supplied independently of the geometry. -/
theorem torsion_mean_limit_skew_and_cyclic_jacobi
    (g : ℕ → SmoothRiemannianMetric I M)
    (D : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (hD : ∀ n i x, D n (X n i) x = 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (hsum : Summable δ)
    (b : M) (B : EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hB : Tendsto (fun n => -metricFrameBilinearCoordinates
      (g n) (X n) (hframe n) (horth n) b
      (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) b)) atTop (𝓝 B))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hfluct : ∀ n x, ContinuousLinearMap.orderedBilinearNorm
      ((g n).inner x) (fun i => X n i x)
      ((D n).torsion x - frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) x) ≤ ε n) :
    (∀ a c, B a c = -B c a) ∧
      ∀ a c d, B (B a c) d + B (B c d) a + B (B d a) c = 0 := by
  have : CompleteSpace (EuclideanSpace ℝ ι) := FiniteDimensional.complete ℝ _
  let q := fun n => metricFrameCoordinates (g n) (X n) (hframe n) (horth n)
  let T₀ := fun n => frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
    (frameTorsionForm (g n) (X n))
  let Bn := fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n)
    b (T₀ n b)
  let R := fun n x => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n)
    x ((D n).torsion x - T₀ n x)
  obtain ⟨omegaLim, C, hC, hc, hlower⟩ := exists_continuous_coframe_of_summable_gauges
    g X hframe horth φ hφ hg hX δ hδ0 hδ hsmall hsum
  let e := extChartAt I b
  let omega := fun n => oneFormInExtChart (fun x => (q n x).toContinuousLinearMap) b
  let omegaL := oneFormInExtChart (fun x => (omegaLim x).toContinuousLinearMap) b
  let r := fun n z u v => R n (e.symm z) (omega n z u) (omega n z v)
  have hR : TendstoUniformly R (fun _ => 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro t ht
    filter_upwards [hε.eventually (gt_mem_nhds ht)] with n hn
    intro x
    simpa only [dist_zero_left, R, norm_neg] using
      ((norm_metricFrameBilinearCoordinates_le_orderedBilinearNorm
        (g n) (X n) (hframe n) (horth n) x _).trans (hfluct n x)).trans_lt hn
  have hrlim (u v : E) : TendstoLocallyUniformlyOn (fun n z => r n z u v)
      (fun _ => 0) atTop e.target := by
    have hR' := (hR.comp e.symm).tendstoLocallyUniformly.tendstoLocallyUniformlyOn
      (s := e.target)
    have hlim := (hR'.prodMk (hc b).2).continuous_comp
      (continuousOn_const.prodMk (hc b).1)
      (show Continuous (fun z : (EuclideanSpace ℝ ι →L[ℝ]
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × (E →L[ℝ] EuclideanSpace ℝ ι) =>
        z.1 (z.2 u) (z.2 v)) by fun_prop)
    simpa only [Function.comp_apply, _root_.zero_apply] using hlim
  have hstructure (n : ℕ) (z : E) (hz : z ∈ e.target) (u v : E) :
      fderiv ℝ (omega n) z u v - fderiv ℝ (omega n) z v u =
        -(Bn n (omega n z u) (omega n z v) + r n z u v) := by
    have hh := metricFrameCoordinates_mean_structure_equation
      (g n) (D n) (X n) (hframe n) (horth n) (hD n) b b hz u v
    have hr : r n z u v = -q n (e.symm z)
        (((D n).torsion (e.symm z) - T₀ n (e.symm z))
          (mfderiv 𝓘(ℝ, E) I e.symm z u) (mfderiv 𝓘(ℝ, E) I e.symm z v)) := by
      change -q n (e.symm z)
        (((D n).torsion (e.symm z) - T₀ n (e.symm z))
          ((q n (e.symm z)).symm (q n (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z u)))
          ((q n (e.symm z)).symm (q n (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z v)))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hr]
    exact hh
  have honto : Function.Surjective (omegaL (e b)) := by
    intro a
    obtain ⟨v, hv⟩ := (omegaLim b).surjective a
    refine ⟨mfderiv I 𝓘(ℝ, E) e b v, ?_⟩
    have he := congrArg (fun A : TangentSpace I b →L[ℝ] EuclideanSpace ℝ ι => A v)
      (oneFormInExtChart_comp_mfderiv (fun x => (omegaLim x).toContinuousLinearMap)
        b (mem_extChartAt_source b))
    exact he.trans hv
  exact ContinuousLinearMap.skew_and_cyclic_jacobi_of_locally_uniform_approximation
    (isOpen_extChartAt_target b)
    (fun n => (contDiffOn_metricFrameCoordinates_in_chart
      (g n) (X n) (hframe n) (horth n) b).of_le (by simp))
    (hc b).2 hB.tendstoUniformly_const.tendstoLocallyUniformly.tendstoLocallyUniformlyOn
    hrlim hstructure (e.map_source (mem_extChartAt_source b)) honto

end DifferentialGeometry
