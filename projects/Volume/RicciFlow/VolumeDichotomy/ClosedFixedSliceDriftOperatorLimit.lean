/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTerminalWeightedLaplacian
import RicciFlow.VolumeDichotomy.ClosedSignedHeatSliceConvergence

/-! # Identifying the drift Laplacian of a limit of compact heat tests -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- On a fixed regular slice all spatial jets identify the locally uniform limit
of the actual age-weighted drift Laplacians, with the same fixed potential. -/
theorem closedRegularChart_weighted_laplacian_limit_of_slice_jets
    (g : SmoothRiemannianMetric (𝓡 d) M) (f : M → ℝ) (sf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f)
    (u : ℕ → M → ℝ) (v : M → ℝ) (su : ∀ n, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (u n))
    (sv : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ v) (τ : ℝ)
    (jets : ∀ p : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun n => scalarOnE (I := 𝓡 d) p (u n)) (scalarOnE (I := 𝓡 d) p v)) :
    let D (w : M → ℝ) (x : M) := τ * (laplacian (LeviCivita g) g w x -
      g.inner x (gradientFun g f x) (gradientFun g w x))
    TendstoLocallyUniformly (fun n => D (u n)) (D v) atTop := by
  intro D
  have mg : MetricCInfConvergenceOnCompacts (fun _ : ℕ => g) g g :=
    fun C _ j ε hε => ⟨0,fun _ _ => by simpa only [metricDerivNormSupOn_self] using hε⟩
  have lap := closedLine_locally_uniform_of_slice_jets
    (fun n => laplacian (LeviCivita g) g (u n)) (laplacian (LeviCivita g) g v)
    (fun p => closedTangent_laplacian_slice_jets (fun _ => g) g mg p u v su sv (jets p))
  let F : Fin 2 → ℕ → M → ℝ := ![fun _ => f,u]
  let b : Fin 2 → M → ℝ := ![f,v]
  have hF (j : Fin 2) (n : ℕ) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (F j n) := by
    fin_cases j
    · exact sf
    · exact su n
  have hb (j : Fin 2) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (b j) := by
    fin_cases j
    · exact sf
    · exact sv
  have hj (p : M) (j : Fin 2) : MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun n => scalarOnE (I := 𝓡 d) p (F j n)) (scalarOnE (I := 𝓡 d) p (b j)) := by
    fin_cases j
    · intro C _ _ r ε hε
      refine ⟨0,fun n _ k _ x _ => ?_⟩
      change mapDerivNorm k (scalarOnE (I := 𝓡 d) p f) (scalarOnE (I := 𝓡 d) p f) x ≤ ε
      simpa only [mapDerivNorm,sub_self,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero] using hε.le
    · exact jets p
  have grad := closedLine_locally_uniform_of_slice_jets
    (fun n x => g.inner x (gradientFun g f x) (gradientFun g (u n) x))
    (fun x => g.inner x (gradientFun g f x) (gradientFun g v x))
    (fun p => closedLine_smooth_directional_pairing_on_slice (fun _ => g) g g mg p F b hF hb (hj p))
  have combine : UniformContinuous (fun q : ℝ × ℝ => τ * (q.1 - q.2)) :=
    (uniformContinuous_const_smul (X := ℝ) τ).comp (uniformContinuous_fst.sub uniformContinuous_snd)
  exact combine.comp_tendstoLocallyUniformly (lap.prodMk grad)

end RicciFlow.VolumeDichotomy
