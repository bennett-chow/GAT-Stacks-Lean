/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming heat formula.
-/
import SharpRowInputs

/-! # The heat limit for any representative of the proper rows -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V N : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [ConnectedSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, F)

variable [TopologicalSpace N] [SigmaCompactSpace V] {T τ : ℝ}
  {hτ : τ ∈ Ioo 0 T}
  {ρ : ℝ → N → Measure V} {D : N → N → ℝ}

/-- The least upper bound over all proper clocks and all admissible tests
is the uniform heat limit. No value of a row at the terminal time is used. -/
theorem sharp_of_rows {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V}
    {P : V → N} (hr : RowDistance (F := F) hτ g P ρ D)
    (σ : ℝ → N → Measure V) (he : ∀ s ∈ Ioo 0 T, ρ s = σ s) :
    SharpRows (F := F) T g σ D := by
  obtain ⟨_, great, sup, unif, _⟩ := hr
  have eq (s) (hs : s ∈ Ioo 0 T) : sliceGap (F := F) g σ s = sliceGap (F := F) g ρ s := by
    funext y z
    unfold sliceGap
    rw [he s hs]
  have lim : TendstoUniformly (fun s (w : N × N) => sliceGap (F := F) g σ s w.1 w.2)
      (fun w => D w.1 w.2) (𝓝[<] T) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Ioo_mem_nhdsLT (hτ.1.trans hτ.2),
      Metric.tendstoUniformly_iff.mp unif ε hε] with s hs h
    rw [eq s hs]
    exact h
  refine ⟨funext fun y => funext fun z => (lim.tendsto_at (y, z)).limUnder_eq.symm, lim, ?_⟩
  intro y z
  have mem (s) (hs : s ∈ Ioo 0 T) : sliceGap (F := F) g ρ s y z ∈
      incomingValues (F := F) T g σ y z := by
    refine ⟨s, hs, ?_⟩
    rw [← he s hs]
    exact (great s hs y z).1
  have lub : IsLUB (incomingValues (F := F) T g σ y z) (D y z) := by
    constructor
    · rintro a ⟨s, hs, ha⟩
      rw [← he s hs] at ha
      exact ((great s hs y z).2 ha).trans ((sup y z).1 ⟨s, hs, rfl⟩)
    intro a ha
    apply (sup y z).2
    rintro _ ⟨s, hs, rfl⟩
    exact ha (mem s hs)
  exact ⟨lub, (lub.csSup_eq ⟨_, mem τ hτ⟩).symm⟩

/-- All choices allowed by the terminal trace give the identical limit. -/
theorem common_sharp {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V}
    {Y : Type} [TopologicalSpace Y] {p : V → Y} {πC : Y → N}
    (h : CommonHeat (F := F) hτ g p πC ρ D) :
    SharpRows (F := F) T g ρ D ∧
      ∀ σ, TerminalRows (F := F) hτ g (πC ∘ p) σ → SharpRows (F := F) T g σ D :=
  ⟨sharp_of_rows (F := F) h.1 ρ (fun _ _ => rfl),
    fun σ hs => sharp_of_rows (F := F) h.1 σ (h.2.1 σ hs)⟩

end MMPCheck
end
