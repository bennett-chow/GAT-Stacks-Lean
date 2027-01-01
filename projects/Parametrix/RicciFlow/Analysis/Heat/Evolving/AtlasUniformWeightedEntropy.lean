/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalUniformWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.UniformWeightedEntropyTails
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Integration.UniformTruncatedIntegralLimit

/-! # Uniform weighted terminal entropy from one actual finite normal atlas -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry HeatParametrix
open DifferentialGeometry.Geometry.Metric
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {Λ E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- The finite retained core cover yields one local entropy integral error
bound for all terminal pairs in a compact set and all signed weights. -/
theorem atlas_weighted_normalBall_entropy_uniform
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (hKJ₀ : Icc a b ⊆ J₀) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hd : UniformClosedDensityControl g K a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) {A : ℝ} (hA : 0 < A) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      |(∫ y in riemannianClosedBallOf (g q.1) q.2 (A * Real.sqrt τ),
          terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
            terminalDensity K q.2 q.1 τ y * w i q τ y ∂sliceVolume g (q.1 - τ)) -
        (∫ v : E in Metric.closedBall 0 A,
          (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀ i q| < ε := by
  classical
  let D (i : {i // i ∈ d.indices}) :=
    C ∩ (univ ×ˢ ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier))
  have hD (i : {i // i ∈ d.indices}) : IsCompact (D i) := by
    have hcore := (d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target)
    exact hC.inter_right (isClosed_univ.prod hcore.isClosed)
  have hDN (i : {i // i ∈ d.indices}) : D i ⊆ (d.tubes i).base := by
    rintro ⟨T, p⟩ ⟨hCq, _, v, hv, rfl⟩
    have hT := (hCab hCq).1
    exact d.tube_base i T (hKJ ⟨hT.1.le, hT.2⟩) v (d.core_subset i hv)
  have hlim (i : {i // i ∈ d.indices}) := normalBall_weighted_terminal_entropy_uniform
    (d.tubes i) hK hd (hD i) (hDN i) (fun _ h => hCab h.1) hJ₀ hg
    (fun q h => hKJ₀ ⟨(hCab h.1).1.1.le, (hCab h.1).1.2⟩) (hw.mono inter_subset_left) hA
  intro ε hε
  have hall := Filter.eventually_all.mpr (fun i => hlim i ε hε)
  filter_upwards [hall] with τ hτ k q hq
  obtain ⟨i, v, hv, he⟩ := d.cover q.2
  exact hτ i k q ⟨hq, mem_univ _, v, hv, he⟩

/-- Uniform local normal-ball limits and uniform actual entropy tails give
the whole-manifold entropy law, with the varying signed pole weight retained. -/
theorem atlas_weighted_terminal_entropy_uniform
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ₀ : IsOpen J₀) (hg₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (hKJ₀ : Icc a b ⊆ J₀) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hd : UniformClosedDensityControl g K a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      |(∫ y, terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
          terminalDensity K q.2 q.1 τ y * w i q τ y ∂sliceVolume g (q.1 - τ)) -
        (Module.finrank ℝ E : ℝ) / 2 * w₀ i q| < ε := by
  let P := Λ × C
  let μ (τ : ℝ) (p : P) := sliceVolume g (p.2.val.1 - τ)
  let F (τ : ℝ) (p : P) (y : M) := terminalPotential (Module.finrank ℝ E)
    K p.2.val.2 p.2.val.1 τ y * terminalDensity K p.2.val.2 p.2.val.1 τ y *
      w p.1 p.2.val τ y
  let S (A τ : ℝ) (p : P) :=
    riemannianClosedBallOf (g p.2.val.1) p.2.val.2 (A * Real.sqrt τ)
  let c (A : ℝ) := ∫ v : E in Metric.closedBall 0 A,
    (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))
  have hi := hw.eventually_integrable_entropy hC hCab hK
  have hl (A : ℝ) (hA : 0 < A) := atlas_weighted_normalBall_entropy_uniform
    basis g d hJ₀ hg₀ hKJ hKJ₀ hK hd hC hCab hw hA
  have ht := hw.uniform_weighted_entropy_tails hK hg hC hCab
  obtain ⟨B, hB, hb⟩ := hw.limiting_bound (fun q hq => (hCab hq).1.1)
  have hg' : ∀ ε > 0, ∀ᶠ A in atTop, ∀ p : P,
      |c A * w₀ p.1 p.2.val - (Module.finrank ℝ E : ℝ) / 2 * w₀ p.1 p.2.val| < ε := by
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    have hc := RicciFlow.Analysis.Integration.tendsto_normalized_gaussian_entropy_closedBall
      (E := E)
    filter_upwards [(Metric.tendsto_nhds.mp hc) (ε / (B + 1)) (div_pos hε hB1)] with A hA p
    have hA' : |c A - (Module.finrank ℝ E : ℝ) / 2| < ε / (B + 1) := hA
    rw [← sub_mul, abs_mul]
    calc
      _ ≤ |c A - (Module.finrank ℝ E : ℝ) / 2| * (B + 1) :=
        mul_le_mul_of_nonneg_left ((hb p.1 p.2.val p.2.property).trans
          (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
      _ < ε := (lt_div_iff₀ hB1).mp hA'
  have hu := RicciFlow.Analysis.Integration.uniform_integral_limit_of_truncated_limits
    (C := univ) μ F S
    (fun A _ τ p _ => (isClosed_riemannianClosedBallOf _ _ _).measurableSet)
    (hi.mono (fun _ h p _ => h p.1 p.2.val p.2.property))
    (fun A p => c A * w₀ p.1 p.2.val) (fun p => (Module.finrank ℝ E : ℝ) / 2 * w₀ p.1 p.2.val)
    (fun A hA ε hε => (hl A hA ε hε).mono (fun _ h p _ => h p.1 p.2.val p.2.property))
    (fun ε hε => (hg' ε hε).mono (fun _ h p _ => h p)) (by
      intro ε hε
      obtain ⟨A₀, hA₀, ht⟩ := ht ε hε
      exact ⟨A₀, hA₀, fun A hA => (ht A hA).mono (fun _ h p _ => h p.1 p.2.val p.2.property)⟩)
  intro ε hε
  filter_upwards [hu ε hε] with τ hτ i q hq
  exact hτ (i, ⟨q, hq⟩) (mem_univ _)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
