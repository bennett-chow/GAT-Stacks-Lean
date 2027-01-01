/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCanonicity
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernelTime
import RicciFlow.Analysis.Manifold.ChartJetTimeRegularity

/-!
# All finite spatial observation orders for one actual kernel

The original corrected kernel is continuous in the higher finite spatial norm
and genuinely C1 in the lower finite spatial norm throughout its positive-gap
half-open time slab. The initial density value is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- One fixed original classical kernel is continuous in every finite
Cm+2 observation space and C1 in the corresponding Cm space on its positive-gap
time interval. Its original truncation order and values remain fixed. -/
theorem NormalParametrixAtlas.correctedKernel_chart_classical_all_orders
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (y : M) :
    ∃ hK : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x)),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Ioc s z)
        (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) hK) (Ioc s z) ∧
      ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Ioc s z)
        (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x))
        (fun t ht => (hK t ht).of_le (by simp))) (Ioc s z) := by
  let N' := m + Module.finrank ℝ E + 4
  have hN' : ((m + 2 : ℕ) : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    push_cast at hN'
    linarith
  obtain ⟨hK', hc, hd⟩ := d.correctedKernel_chart_classical b q₀ g hJ₀ hJ hg Q hQ hN'
    hKJ hJJ₀ hs hsz y
  have he (t : ℝ) (ht : t ∈ Ioc s z) (x : M) :
      d.correctedKernel b q₀ g Q N a z s (t, y, x) =
      d.correctedKernel b q₀ g Q N' a z s (t, y, x) :=
    d.correctedKernel_eq_of_choices b b q₀ q₀ g hJ₀ hJ hg Q hQ d hN hN₂' hKJ hJJ₀
      hs ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1 y x
  have hK (t : ℝ) (ht : t ∈ Ioc s z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) :=
    (hK' t ht).congr (he t ht)
  have hobs (k : ℕ)
      (h₁ : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x)))
      (h₂ : ∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.correctedKernel b q₀ g Q N' a z s (t, y, x))) :
      finiteChartJetFamily d.cores k (Ioc s z)
          (fun t x => d.correctedKernel b q₀ g Q N a z s (t, y, x)) h₁ =
        finiteChartJetFamily d.cores k (Ioc s z)
          (fun t x => d.correctedKernel b q₀ g Q N' a z s (t, y, x)) h₂ := by
    funext t
    by_cases ht : t ∈ Ioc s z
    · rw [finiteChartJetFamily_eq d.cores k (Ioc s z) _ h₁ ht (h₁ t ht),
        finiteChartJetFamily_eq d.cores k (Ioc s z) _ h₂ ht (h₂ t ht)]
      exact finiteChartJetObservation_congr d.cores k (h₁ t ht) (h₂ t ht) (funext (he t ht))
    · simp only [finiteChartJetFamily, dite_eq_right ht]
  refine ⟨hK, ?_, ?_⟩
  · rw [hobs (m + 2) hK hK']
    exact hc
  · rw [hobs m (fun t ht => (hK t ht).of_le (by simp))
      (fun t ht => (hK' t ht).of_le (by simp))]
    exact hd

end HeatParametrix
