/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedDirectionalPairing
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # Original gradient pairings on the later comparison slice -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Smooth chart convergence on a spatial slice implies locally uniform
convergence of the actual signed fields on the manifold. -/
theorem closedLine_locally_uniform_of_slice_jets (f : ℕ → M → ℝ) (v : M → ℝ)
    (hj : ∀ p : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (f i)) (scalarOnE (I := 𝓡 d) p v)) :
    TendstoLocallyUniformly f v atTop := by
  intro U hU p
  let c := extChartAt (𝓡 d) p
  have hV : IsOpen c.target := isOpen_extChartAt_target p
  have hc : TendstoLocallyUniformlyOn (fun i => scalarOnE (I := 𝓡 d) p (f i))
      (scalarOnE (I := 𝓡 d) p v) atTop c.target :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr fun A hAV hA =>
      tendstoUniformlyOn_of_cPConvergence (hj p A hA hAV 0)
  obtain ⟨B, hB, hconv⟩ := hc U hU (c p) (mem_extChartAt_target p)
  rw [hV.nhdsWithin_eq (mem_extChartAt_target p)] at hB
  refine ⟨c.source ∩ c ⁻¹' B, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds hB), ?_⟩
  filter_upwards [hconv] with i hi y hy
  simpa only [c, scalarOnE_extChartAt _ _ hy.1] using hi (c y) hy.2

set_option maxHeartbeats 650000 in
-- Both gradient pullbacks and the finite family of chart jets are elaborated on the same domain.
/-- The inner product of gradients on the actual closed manifolds, evaluated
at the prescribed later embeddings, converges locally uniformly to the inner
product for the limiting metric. Both fields need be smooth only eventually. -/
theorem closedLine_actual_later_gradient_pairing
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (f : Fin 2 → ℕ → N → ℝ) (v : Fin 2 → M → ℝ)
    (hf : ∀ᶠ i in atTop, ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f j i))
    (hv : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (v j))
    (hj : ∀ (j : Fin 2) (p : M), MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (f j i ∘ e i)) (scalarOnE (I := 𝓡 d) p (v j))) :
    TendstoLocallyUniformly (fun i x => (G i).inner (e i x)
      (gradientFun (G i) (f 0 i) (e i x)) (gradientFun (G i) (f 1 i) (e i x)))
      (fun x => g.inner x (gradientFun g (v 0) x) (gradientFun g (v 1) x)) atTop := by
  classical
  let good (i : ℕ) := ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f j i)
  let F (j : Fin 2) (i : ℕ) : M → ℝ := if good i then f j i ∘ e i else 0
  let m i := localPullMetric (G i) (e i) (he i)
  have hF j i : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (F j i) := by
    by_cases h : good i
    · simpa only [F, ite_eq_left h] using (h j).comp (he i).contMDiff
    · simpa only [F, ite_eq_right h, Pi.zero_def] using
        (contMDiff_const : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)))
  have pair := closedLine_locally_uniform_of_slice_jets
    (fun i x => (m i).inner x (gradientFun (m i) (F 0 i) x) (gradientFun (m i) (F 1 i) x))
    (fun x => g.inner x (gradientFun g (v 0) x) (gradientFun g (v 1) x)) (fun p =>
      closedLine_smooth_directional_pairing_on_slice m g g hg p F v hF hv (fun j =>
        (hj j p).congr_eventually (isOpen_extChartAt_target p)
          (hf.mono fun i hi _ _ => by simp only [F, ite_eq_left (show good i from hi)])
          (fun _ _ => rfl)))
  apply pair.congr_inseparable
  filter_upwards [hf] with i h x
  apply Inseparable.of_eq
  simp only [m, F, ite_eq_left (show good i from h)]
  rw [gradientFun_localPull (G i) (e i) (he i) (f 0 i) x ((h 0).mdifferentiableAt (by simp)),
    gradientFun_localPull (G i) (e i) (he i) (f 1 i) x ((h 1).mdifferentiableAt (by simp)),
    localPullMetric_inner, ← (he i).mfderivToContinuousLinearEquiv_coe (by simp)]
  simp

end RicciFlow.VolumeDichotomy
