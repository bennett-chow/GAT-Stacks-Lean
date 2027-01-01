/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCausalResidual
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral

/-!
# The actual residual as a causal spacetime kernel

Reordering the genuine differential residual gives the later-endpoint-first
kernel used by the Volterra recurrence. Compact truncation supplies a globally
measurable bounded kernel without changing any values on the selected slab.
The regularity and bound are proved from the original geometric producer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual causal differential residual with later endpoint first. -/
def normalResidualKernel (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (p q : ℝ × M) : ℝ := normalCausalResidual g Q ψ D ρ N (q.1, (p.1, (q.2, p.2)))

omit [I.Boundaryless] [T2Space M] in
/-- The actual kernel vanishes at every nonpositive time gap. -/
theorem normalResidualKernel_causal (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (p q : ℝ × M) (hpq : p.1 ≤ q.1) :
    normalResidualKernel g Q ψ D ρ N p q = 0 := by
  simp only [normalResidualKernel, normalCausalResidual, not_lt.mpr hpq, ite_eq_right_iff]
  exact False.elim

/-- The original actual residual has finite joint regularity in both spacetime endpoints. -/
theorem NormalParametrixAtlas.contMDiffOn_residualKernel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {q N : ℕ}
    (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) q
      (Function.uncurry (normalResidualKernel g Q d.coefficients d.domain d.radius N))
      {w | w.1.1 ∈ J} := by
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) q
      (fun w : (ℝ × M) × (ℝ × M) => (w.2.1, (w.1.1, (w.2.2, w.1.2)))) :=
    contMDiff_snd.fst.prodMk
      (contMDiff_fst.fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_fst.snd))
  exact (d.contMDiffOn_causal_residual b g hJ₀ hJ hg Q hQ hN).comp
    hc.contMDiffOn (fun _ hw => hw)

/-- A measurable-only zero truncation of the actual kernel outside a closed endpoint slab. -/
def normalResidualKernelOnSlab (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (a b : ℝ) (p q : ℝ × M) : ℝ :=
  ((Icc a b ×ˢ univ) ×ˢ (Icc a b ×ˢ univ)).indicator
    (Function.uncurry (normalResidualKernel g Q ψ D ρ N)) (p, q)

omit [I.Boundaryless] [T2Space M] in
/-- The truncation retains every actual kernel value on the selected endpoint slab. -/
theorem normalResidualKernelOnSlab_eq (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) {a b : ℝ}
    (p q : ℝ × M) (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) :
    normalResidualKernelOnSlab g Q ψ D ρ N a b p q = normalResidualKernel g Q ψ D ρ N p q :=
  indicator_of_mem
    (show (p, q) ∈ (Icc a b ×ˢ univ) ×ˢ (Icc a b ×ˢ univ) from
      ⟨⟨hp, mem_univ _⟩, ⟨hq, mem_univ _⟩⟩) _

omit [I.Boundaryless] [T2Space M] in
/-- The measurable truncation retains causal support. -/
theorem normalResidualKernelOnSlab_causal (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a b : ℝ)
    (p q : ℝ × M) (hpq : p.1 ≤ q.1) :
    normalResidualKernelOnSlab g Q ψ D ρ N a b p q = 0 := by
  apply indicator_apply_eq_zero.mpr
  intro _
  exact normalResidualKernel_causal g Q ψ D ρ N p q hpq

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact geometric data produce genuine global measurability and a common
pointwise bound for the zero-truncated actual residual. -/
theorem NormalParametrixAtlas.residualKernelOnSlab_measurable_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    Measurable (Function.uncurry
      (normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : ℝ × M,
      ‖normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z p q‖ ≤ C := by
  classical
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let S : Set (ℝ × M) := Icc a z ×ˢ univ
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  have hc : ContinuousOn (Function.uncurry R) (S ×ˢ S) :=
    (d.contMDiffOn_residualKernel b g hJ₀ hJ hg Q hQ
      (q := 0) (N := N) (by simpa using hN)).continuousOn.mono
      (fun _ hw => hKJ hw.1.1)
  have hS : MeasurableSet (S ×ˢ S) :=
    (measurableSet_Icc.prod MeasurableSet.univ).prod
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hS
  have he : Function.uncurry
      (normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z) =
      (S ×ˢ S).piecewise (Function.uncurry R) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ S ×ˢ S
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact indicator_of_mem hp _
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      exact indicator_of_notMem hp _
  refine ⟨by rw [he]; exact hm, ?_⟩
  have hcompact : IsCompact (S ×ˢ S) :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p q
  by_cases hpq : (p, q) ∈ S ×ˢ S
  · rw [normalResidualKernelOnSlab_eq g Q d.coefficients d.domain d.radius N p q
      hpq.1.1 hpq.2.1]
    exact (hC (p, q) hpq).trans (le_max_left _ _)
  · have hz : normalResidualKernelOnSlab g Q d.coefficients d.domain d.radius N a z p q = 0 :=
      indicator_of_notMem hpq _
    rw [hz, norm_zero]
    exact le_max_right _ _

end HeatParametrix
