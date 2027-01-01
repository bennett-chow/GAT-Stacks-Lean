/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactRowExtension
import OriginalLateVolumeSources

/-! # Compact commutation on the actual Fisher family -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- Fix the density before the slab and the tests. The same forward heat
used for row coherence supplies every compact trial for this adjoint. -/
def nativeFisherCommutationContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B K₀ d : ℝ) (ρ : ℝ → Sc)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFisherFamily S a T B K₀ d ρ → nativeVarianceGeometry S a T →
    (∀ s ∈ Ioo a T, ∀ c ∈ Ioo s T, nativeForcingHeat S s c T P) →
    ∀ b c : ℝ, a < b → b < c → c < T →
      nativeProperCompactRow S ρ c (c - b) ∧
      ∀ s ∈ Ioo b c, ∀ (f : M →ᵇ ℝ) (h : Sc), HasCompactSupport h → (∀ x, f x = h x) →
        ∃ u : ℝ → Sc, nativeInteriorHeat S s T u ∧ (∀ x, u s x = h x) ∧
          (∀ t ∈ Ioc s c, ∀ x, u t x = P s t f x) ∧ nativeCompactHeatTrial S ρ s c h u

/-- The adjoint on a proper window for the actual smooth density and
the compact trials given by the very same forward scalar heat. -/
theorem native_fisher_commutation {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeFisherCommutationContract S := by
  intro hS a T B K₀ d ρ P hρ hg hP b c hb hbc hc
  have hr := hg.1
  have hci : c ∈ Ioo a T := ⟨hb.trans hbc, hc⟩
  constructor
  · let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let D' : RealTimeInterval :=
      { D with
        regular := Ioo a T
        regular_subset := hr.trans D.regular_subset
        regular_isOpen := isOpen_Ioo
        regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
    let S' := S.timeRestrict D'
    have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
    have hmass := (hρ.2.1 c hci).1
    have hi : Integrable (ρ c) (riemannianVolumeMeasure II M (S.family.metric c)) := by
      by_contra h
      exact zero_ne_one ((integral_undef h).symm.trans hmass)
    apply native_compact_row_extension S D' ρ c (c - b)
    · rw [sub_sub_cancel]
      exact fun _ h => ⟨hb.trans h.1, h.2.trans_lt hc⟩
    refine original_compact_row_commutation S' hS' ρ hρ.1
      (fun t h x => ((hρ.2.1 t h).2 x).1.1) (fun t h x => ((hρ.2.1 t h).2 x).2)
      c (c - b) (sub_pos.mpr hbc) ?_ hi hmass.le
    exact fun r h => ⟨hb.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  intro s hs f h hh he
  have hsa := hb.trans hs.1
  have hst : s ∈ Ioo a T := ⟨hsa, hs.2.trans hc⟩
  obtain ⟨u, hu, hcont, hinit, hmatch, L, hL⟩ :=
    hP s hst c ⟨hs.2, hc⟩ s ⟨le_rfl, hs.2⟩ f h he
  obtain ⟨hlog, hl, _⟩ := hg.2 s c hsa hs.2 hc
  obtain ⟨_, _, _, V, _, _, hV, _⟩ := hlog.2.2
  let K := K₀ / (T - c) ^ d
  have hsl := (hρ.2.2 s c hsa hs.2 hc).1
  have hbnd (t : ℝ) (ht : t ∈ Ioc s c) :
      ∀ x, ρ t x ≤ K ∧ -B ≤ metricScalarAt (S.family.metric t) x := by
    have H := (hsl.2.2.1 (c - t) ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1.le c⟩).2.2
    simpa only [sub_sub_cancel] using H
  have ht (t : ℝ) (h : t ∈ Ioc s c) : t ∈ Ioo a T :=
    ⟨hsa.trans h.1, h.2.trans_lt hc⟩
  refine ⟨u, hu, hinit, hmatch, ?_⟩
  have htrial := native_log_heat_trial S hS ρ s c B (max V 0) (K ^ 2) (max L 0)
    hs.2 (hr hst) hsl.2.1 (le_max_right _ _) (sq_nonneg _) (le_max_right _ _)
    (fun t h => (hρ.2.1 t (ht t h)).1)
    (fun t h x => pow_le_pow_left₀ ((hρ.2.1 t (ht t (Ioo_subset_Ioc_self h))).2 x).1.1.le
      (hbnd t (Ioo_subset_Ioc_self h) x).1 2)
    (fun t h x => (hbnd t h x).2)
    (fun t h => ⟨(hV t (Ioo_subset_Icc_self h)).1,
      (hV t (Ioo_subset_Icc_self h)).2.1.trans (le_max_left _ _)⟩) hl
  have hex (r l : ℝ) (h₁ : s < r) (h₂ : 0 < l) (h₃ : r + l < c) :
      ∃ ψ : Sc, exceptionalSlabBounds S r l ψ := by
    have h' := (hg.2 r (r + l) (hsa.trans h₁) (lt_add_of_pos_right _ h₂)
      (h₃.trans hc)).2.2.1
    rwa [add_sub_cancel_left] at h'
  have hi' : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hsa.le
  exact (htrial hex hlog h u (Ioo s T) hh isOpen_Ioo (hi'.trans hr)
    (fun _ h => ⟨h.1, h.2.trans_lt hc⟩) hcont hu.1 hinit
    (fun t h x => (hL t h x).trans (le_max_left _ _)) hu.2).2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fisher_commutation))

end DifferentialGeometry.PDE.RicciFlow
end
