/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TimeChangedComparison

/-! # Closed-slab comparison for either time orientation -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- Bounded positive-set subsolutions remain nonpositive on the entire closed
slab. Only continuity is required at its two endpoints. -/
theorem bounded_subsolution_nonpos_time_change
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) (hτc : Continuous τ)
    {T K : ℝ} (hT : 0 ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K)
    (hcarrier : MapsTo τ (Icc 0 T) D.carrier)
    (hregular : MapsTo τ (Ioo 0 T) D.regular)
    (hτ : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo 0 T, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo 0 T, ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x →
      deriv (fun s => u s x) t ≤
        laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B) (hinit : ∀ x, u 0 x ≤ 0)
    : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  by_cases hzero : T = 0
  · intro t ht x
    have ht0 : t = 0 := le_antisymm (hzero ▸ ht.2) ht.1
    simpa only [ht0] using hinit x
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  obtain ⟨B, hB⟩ := hbounded
  have hinner : ∀ t ∈ Ioo 0 T, ∀ x, u t x ≤ 0 := by
    intro t ht x
    have hI : Icc 0 t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2.le⟩
    have hJ : Ioc 0 t ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact bounded_subsolution_nonpos_time_change_at_regular_top S hS τ hτc ht.1.le hn hK
      (le_max_right B 0) (fun _ hs => hcarrier (hI hs)) (fun _ hs => hregular (hJ hs))
      (fun s hs => hτ s (hJ hs)) (fun s hs => hspeed s (hJ hs))
      (fun s hs => hcomplete s (hI hs)) (fun s hs => hRic s (hJ hs)) u
      (hu.mono (Set.prod_mono hI Set.Subset.rfl))
      (fun s hs => hut s (hJ hs)) (fun s hs => hus s (hJ hs))
      (fun s hs => hPu s (hJ hs))
      (fun s hs y => (hB s (hI hs) y).trans (le_max_left B 0)) hinit x
  intro t ht x
  have hcont : ContinuousOn (fun s => u s x) (Icc 0 T) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, Set.mem_univ x⟩)
  have hclosure : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hTpos.ne
  have hcont' : ContinuousOn (fun s => u s x) (closure (Ioo 0 T)) := hclosure ▸ hcont
  exact le_on_closure (fun s hs => hinner s hs x) hcont' continuousOn_const (hclosure ▸ ht)

end RicciFlow.Geometry.Flow
