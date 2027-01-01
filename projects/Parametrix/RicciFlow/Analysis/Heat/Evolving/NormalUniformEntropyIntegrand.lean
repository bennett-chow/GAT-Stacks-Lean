/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalUniformWeights
import RicciFlow.Analysis.Heat.Evolving.UniformDensityContract
import RicciFlow.Geometry.Metric.Family.NormalRescalingUniformLimit
import RicciFlow.Analysis.Integration.UniformEntropyIntegrands

/-! # Actual normal entropy integrands with uniform terminal parameters -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {Λ E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The actual normal Jacobian, actual two-slice volume ratio, normalized
kernel entropy and signed moving weight converge jointly and uniformly to
the Gaussian entropy moment times the parameter-dependent pole weight. -/
theorem normal_entropy_integrand_uniform
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (N : NormalChartTube basis g J α) {a b : ℝ} {K : KernelFunction M}
    (hd : UniformClosedDensityControl g K a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCN : C ⊆ N.base)
    (hCab : C ⊆ Ioc a b ×ˢ univ)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hCJ₀ : ∀ q ∈ C, q.1 ∈ J₀)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) {A : ℝ} (hA : 0 < A) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C, ∀ v ∈ Metric.closedBall (0 : E) A,
      let y := expMap (g q.1) q.2
        (orthonormalFrameVector basis (coordinateMetricFrame g α) q (Real.sqrt τ • v))
      let z := normalizedTerminalDensity (Module.finrank ℝ E) K q.2 q.1 τ y
      |normalCoordinateDensity basis (coordinateMetricFrame g α) g q (Real.sqrt τ • v) *
          riemannianVolumeDensity (g q.1) (g (q.1 - τ)) y * -(z * Real.log z) * w i q τ y -
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4)) * w₀ i q| < ε := by
  let P := Λ × C
  let S : Set (P × E) := univ ×ˢ Metric.closedBall 0 A
  let Y (τ : ℝ) (q : ℝ × M) (v : E) := expMap (g q.1) q.2
    (orthonormalFrameVector basis (coordinateMetricFrame g α) q (Real.sqrt τ • v))
  let Z (τ : ℝ) (x : P × E) :=
    normalizedTerminalDensity (Module.finrank ℝ E) K x.1.2.val.2 x.1.2.val.1 τ (Y τ x.1.2.val x.2)
  let B (τ : ℝ) (x : P × E) :=
    normalCoordinateDensity basis (coordinateMetricFrame g α) g x.1.2.val (Real.sqrt τ • x.2) *
      riemannianVolumeDensity (g x.1.2.val.1) (g (x.1.2.val.1 - τ)) (Y τ x.1.2.val x.2)
  let W (τ : ℝ) (x : P × E) := w x.1.1 x.1.2.val τ (Y τ x.1.2.val x.2)
  let G (x : P × E) := Real.exp (-‖x.2‖ ^ 2 / 4)
  let L (x : P × E) := w₀ x.1.1 x.1.2.val
  have hCa : ∀ q ∈ C, a < q.1 := fun q hq => (hCab hq).1.1
  have hZ : TendstoUniformlyOn Z G (𝓝[>] 0) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hd.compact_terminal_pairs hC hCab hA ε hε] with τ hτ x hx
    let q := x.1.2.val
    let v := x.2
    let frame := orthonormalFrameVector basis (coordinateMetricFrame g α) q
    have hframe : (g q.1).inner q.2 (frame v) (frame v) = ‖v‖ ^ 2 := by
      rw [N.frame_inner (hCN x.1.2.property) hJ₀ hg (hCJ₀ q x.1.2.property),
        real_inner_self_eq_norm_sq]
    have hsmul : frame (Real.sqrt τ • v) = Real.sqrt τ • frame v := by
      simp only [frame, orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]
    have hv : ‖v‖ ≤ A := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hvq : (g q.1).inner q.2 (frame v) (frame v) ≤ A ^ 2 := by
      rw [hframe]
      exact (sq_le_sq₀ (norm_nonneg _) hA.le).mpr hv
    have h := hτ q x.1.2.property (frame v) hvq
    simpa only [Real.dist_eq, Z, G, Y, q, v, hframe, ← hsmul] using h
  have hB : TendstoUniformlyOn B (fun _ => (1 : ℝ)) (𝓝[>] 0) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(N.rescaled_volume_density_uniform_compact
      hC hCN hJ₀ hg hCJ₀ A ε hε).filter_mono nhdsWithin_le_nhds] with τ hτ x hx
    have hv : ‖x.2‖ ≤ A := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
    simpa only [Real.dist_eq, B, Y] using hτ x.1.2.val x.1.2.property x.2 hv
  have hW : TendstoUniformlyOn W L (𝓝[>] 0) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hw.rescaled_normal_uniform N hC hCN hCa A ε hε] with τ hτ x hx
    have hv : ‖x.2‖ ≤ A := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
    simpa only [Real.dist_eq, abs_sub_comm, W, L, Y] using
      hτ x.1.1 x.1.2.val x.1.2.property x.2 hv
  obtain ⟨C₀, _, hC₀⟩ := hw.limiting_bound hCa
  have hG : ∀ x ∈ S, |G x| ≤ 1 := by
    intro x _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x.2‖])
  have hu := RicciFlow.Analysis.Integration.uniform_entropy_integrand_limit Z B W G L
    hZ hB hW hG (fun x _ => hC₀ x.1.1 x.1.2.val x.1.2.property)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro ε hε
  filter_upwards [hu ε hε] with τ hτ i q hq v hv
  have h := hτ ((i, ⟨q, hq⟩), v) ⟨mem_univ _, hv⟩
  have hvalue : -(G ((i, ⟨q, hq⟩), v) * Real.log (G ((i, ⟨q, hq⟩), v))) =
      ‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4) := by
    dsimp only [G]
    rw [Real.log_exp]
    ring
  rw [Real.dist_eq, abs_sub_comm, hvalue] at h
  exact h

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
