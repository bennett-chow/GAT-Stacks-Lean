/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTerminalChartLaplacian

/-! # Terminal values of the physical weighted Laplacian in comparison coordinates -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- On the prescribed later slice maps, the two spatial jet limits identify
the locally uniform limit of the physical age-weighted drift Laplacian. Field
zero is the logarithmic potential and field one is the evolving heat test. -/
theorem closedTangent_actual_terminal_weighted_laplacian
    (τ : ℝ) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (f : Fin 2 → ℕ → N → ℝ) (v : Fin 2 → M → ℝ)
    (hf : ∀ᶠ i in atTop, ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f j i))
    (hv : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (v j))
    (hj : ∀ (j : Fin 2) (p : M), MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (f j i ∘ e i)) (scalarOnE (I := 𝓡 d) p (v j))) :
    TendstoLocallyUniformly (fun i x => τ * (laplacian (LeviCivita (G i)) (G i) (f 1 i) (e i x) -
      (G i).inner (e i x) (gradientFun (G i) (f 0 i) (e i x)) (gradientFun (G i) (f 1 i) (e i x))))
      (fun x => τ * (laplacian (LeviCivita g) g (v 1) x -
        g.inner x (gradientFun g (v 0) x) (gradientFun g (v 1) x))) atTop := by
  classical
  let m i := localPullMetric (G i) (e i) (he i)
  let good i := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f 1 i)
  let u (i : ℕ) : M → ℝ := if good i then f 1 i ∘ e i else 0
  have smooth i : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (u i) := by
    by_cases hi : good i
    · simpa only [u,ite_eq_left hi] using hi.comp (he i).contMDiff
    · simpa only [u,ite_eq_right hi,Pi.zero_def] using
        (contMDiff_const : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)))
  have chart := closedLine_locally_uniform_of_slice_jets
    (fun i => laplacian (LeviCivita (m i)) (m i) (u i)) (laplacian (LeviCivita g) g (v 1))
    (fun p => closedTangent_laplacian_slice_jets m g hg p u (v 1) smooth (hv 1)
      ((hj 1 p).congr_eventually (isOpen_extChartAt_target p)
        (hf.mono fun i hi _ _ => by simp only [u,ite_eq_left (show good i from hi 1)])
        (fun _ _ => rfl)))
  have lap : TendstoLocallyUniformly
      (fun i x => laplacian (LeviCivita (G i)) (G i) (f 1 i) (e i x))
      (laplacian (LeviCivita g) g (v 1)) atTop := by
    apply chart.congr_inseparable
    filter_upwards [hf] with i hi x
    apply Inseparable.of_eq
    simp only [u,ite_eq_left (show good i from hi 1)]
    exact laplacian_localPull_cross_model (G i) (e i) (he i) (f 1 i) (hi 1) x
  have grad := closedLine_actual_later_gradient_pairing G g e he hg f v hf hv hj
  have combine : UniformContinuous (fun q : ℝ × ℝ => τ * (q.1 - q.2)) :=
    (uniformContinuous_const_smul (X := ℝ) τ).comp (uniformContinuous_fst.sub uniformContinuous_snd)
  exact combine.comp_tendstoLocallyUniformly (lap.prodMk grad)

end RicciFlow.VolumeDichotomy
