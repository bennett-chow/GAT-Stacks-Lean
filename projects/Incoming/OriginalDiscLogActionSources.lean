/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogAction
import OriginalDiscLogGrowthSources

/-! # The exceptional slab predicate from compact tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection

/-- Use the same positive restart, actual moving volume
and logarithm for both parts of the exceptional slab bound. -/
def nativeDiscExceptionalSlabContract : Prop :=
  ∀ {X E ι α : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] [FiniteDimensional ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (r : X → ι → ℝ) (a : ι → ℝ)
    (φ v : ℝ → Ω → ℝ) (l W : Ω → ℝ) (I : Set ℝ) (s t₀ T B : ℝ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) D)
    (d : α → X → ℝ),
    IsSolutionOn S → 0 < t₀ → 0 ≤ T →
    (∀ u ∈ Icc 0 T, s + t₀ + u ∈ D.regular) →
    (∀ x : Ω, ∀ i, r x i ∈ Ioc (0 : ℝ) 1) →
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => r x i)) →
    (∀ i, Continuous (d i)) → (∀ x, ∃ i, 0 < d i x) →
    let b := t₀ + T
    let g := fun t => S.family.metric (s + t)
    let H := h.restrictOpen Ω
    (∀ i, nativeDiscProjectionData (E := E) Ω (fun x => TangentSpace 𝓘(ℝ, E) x)
      r a φ v l W I t₀ b (fun x u => H.inner x u u)
        (fun t x u => (g t).inner x u u) (d i)) →
    let L := fun x : Ω => 1 - Real.log (∏ i, r x i)
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
    letI : MeasurableSpace Ω := borel Ω
    letI : BorelSpace Ω := ⟨rfl⟩
    (∀ j : ℕ, ∀ t ∈ Icc t₀ b,
      (∫ x, normGradSqFun (g t) (fun y => rho ((j : ℝ) + 1 - L y)) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g t)) ≤ B) →
    ∃ F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯, (∀ x, F x = L x) ∧ exceptionalSlabBounds S (s + t₀) T F

/-- Recover the slab bound with the unshifted solution.
The growth and the action use the same shifted clocks. -/
theorem native_disc_exceptional_slab : nativeDiscExceptionalSlabContract := by
  intro X E ι α _ _ _ _ _ _ _ _ _ _ Ω r a φ v l W I s t₀ T B h D S d
    hS ht₀ ht hreg hr ho hs hd hi b g H hdata L hB
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  have hb : 0 ≤ b := add_nonneg ht₀.le ht
  obtain ⟨hL, hl, hk, ⟨C, hc, hg⟩, _⟩ :=
    native_disc_exceptional_growth Ω r a φ v l W I t₀ b h g d ht₀ hb hr ho hs hd hi hdata
  let F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯ := ⟨L, hL⟩
  have hw (u : ℝ) (hu : u ∈ Icc 0 T) : t₀ + u ∈ Icc t₀ b :=
    ⟨le_add_of_nonneg_right hu.1, add_le_add_right hu.2 t₀⟩
  refine ⟨F, fun _ => rfl, hl, hk, ?_, C, hc, ?_⟩
  · refine (native_disc_log_action S (s + t₀) T B F hS ht hreg hk ?_).1
    intro j u hu
    have hbound := hB j _ (hw u hu)
    dsimp only [g] at hbound
    rw [← add_assoc s t₀ u] at hbound
    exact hbound
  intro u hu x
  rw [add_assoc s t₀ u]
  exact hg _ (hw u hu) x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_exceptional_slab))

end DifferentialGeometry.PDE.RicciFlow
end
