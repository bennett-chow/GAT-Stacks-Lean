/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Convex
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPuncturedBox
import OriginalDiscCommonIsoSources

/-! # Connectivity of the original resolution isomorphism locus -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- The open on the original manifold is dense. Preconnectedness
of the compact model suffices to pass to this same open. -/
def nativeDiscCrossingConnectedContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    {ι : Type*} [Fintype ι] (r : Y → ι → ℝ) (Ω : TopologicalSpace.Opens Y),
    (∀ y, y ∈ Ω ↔ 0 < ∏ i, r y i) → (∀ i, Continuous fun y => r y i) →
    ∀ n : ℕ, (∀ p, ∃ χ : OpenPartialHomeomorph Y (Model (n + 2)),
      p ∈ χ.source ∧ χ p = 0 ∧ ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
        nativeDiscAxisGerms r p χ I j) →
    Dense (Ω : Set Y) ∧ (PreconnectedSpace Y → PreconnectedSpace Ω)

open private regular_dense_at from OriginalDiscVerticalLeviSources

private lemma glue_complement {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (U : Set Y) (hd : Dense U)
    (hl : ∀ p, ∃ A : Set Y, A ⊆ U ∧ IsPreconnected A ∧ ∀ᶠ y in 𝓝 p, y ∈ U → y ∈ A) :
    IsPreconnected U := by
  intro u v hu hv huv h₁ h₂
  have hcov : (univ : Set Y) ⊆ closure (U ∩ u) ∪ closure (U ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left huv,
      hd.closure_eq]
  obtain ⟨x, _, hxu, hxv⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _ isClosed_closure isClosed_closure hcov
      ⟨h₁.choose, mem_univ _, subset_closure h₁.choose_spec⟩
      ⟨h₂.choose, mem_univ _, subset_closure h₂.choose_spec⟩
  obtain ⟨A, ha, hp, hn⟩ := hl x
  have hh (s : Set Y) (hs : x ∈ closure (U ∩ s)) : (A ∩ s).Nonempty := by
    obtain ⟨y, ⟨hy, hs'⟩, hy'⟩ := ((mem_closure_iff_frequently.mp hs).and_eventually hn).exists
    exact ⟨y, hy' hy, hs'⟩
  obtain ⟨y, hy, hh'⟩ := hp u v hu hv (ha.trans huv) (hh u hxu) (hh v hxv)
  exact ⟨y, ha hy, hh'⟩

/-- Keep the full open defined by the nonzero product. The
inactive factors are positive on a common neighborhood of each center. -/
theorem native_disc_crossing_connected : nativeDiscCrossingConnectedContract := by
  intro E _ _ Y _ _ _ ι _ r Ω ho hr n haxis
  have hd : Dense (Ω : Set Y) := by
    intro p
    obtain ⟨χ, hp, hz, I, j, ha⟩ := haxis p
    exact mem_closure_iff_frequently.mpr (regular_dense_at r Ω ho hr n p χ hp hz I j ha)
  refine ⟨hd, fun _ => isPreconnected_iff_preconnectedSpace.mp ?_⟩
  apply glue_complement _ hd
  intro p
  obtain ⟨χ, hp, hz, I, j, ha⟩ := haxis p
  have h₀ : (0 : Model (n + 2)) ∈ χ.target := hz ▸ χ.map_source hp
  have h₁ : χ.symm 0 = p := by rw [← hz, χ.left_inv hp]
  have hi (i : ι) : ∀ᶠ z in 𝓝 (0 : Model (n + 2)),
      (0 < r (χ.symm z) i ↔ (i ∈ I → coord n (j i) z ≠ 0)) ∧
      (r (χ.symm z) i ≠ 0 → 0 < r (χ.symm z) i) := by
    by_cases h : i ∈ I
    · obtain ⟨u, hu, he⟩ := ha.2 i h
      have hm := he.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hu)
      filter_upwards [he, hm] with z he' hu'
      rw [he'.2]
      by_cases hc : coord n (j i) z = 0
      · simp [hc, h]
      have hpos := mul_pos hu' (pow_pos (norm_pos_iff.mpr hc) 2)
      exact ⟨iff_of_true hpos (fun _ => hc), fun _ => hpos⟩
    have hv : 0 < r (χ.symm 0) i := h₁.symm ▸ ha.1 i h
    have ht := (hr i).continuousAt.comp (χ.continuousAt_symm h₀)
    filter_upwards [ht.eventually (lt_mem_nhds hv)] with z hpos
    exact ⟨iff_of_true hpos (fun hh => (h hh).elim), fun _ => hpos⟩
  have hloc : ∀ᶠ z in 𝓝 (0 : Model (n + 2)),
      z ∈ χ.target ∧ (χ.symm z ∈ Ω ↔ ∀ i ∈ I, coord n (j i) z ≠ 0) := by
    filter_upwards [χ.open_target.mem_nhds h₀, eventually_all.mpr hi] with z hz' he
    refine ⟨hz', ?_⟩
    rw [ho]
    constructor
    · intro h i
      exact (he i).1.mp ((he i).2 fun hzero =>
        h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hzero))
    exact fun h => Finset.prod_pos fun i _ => (he i).1.mpr (h i)
  obtain ⟨A, hA, hsub, hg, hnear⟩ := native_disc_punctured_box n I j _ hloc
  refine ⟨χ.symm '' A, ?_, hA.image _ (χ.continuousOn_symm.mono fun z hz' =>
    (hsub hz').1), ?_⟩
  · rintro _ ⟨z, h, rfl⟩
    exact (hsub h).2.mpr (hg z h)
  have ht : Tendsto χ (𝓝 p) (𝓝 0) := hz ▸ (χ.continuousAt hp).tendsto
  filter_upwards [χ.open_source.mem_nhds hp, ht.eventually hloc, ht.eventually hnear]
    with y hy he hn hΩ
  exact ⟨χ y, hn (he.2.mp (by rwa [χ.left_inv hy])), χ.left_inv hy⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_crossing_connected))

end DifferentialGeometry.PDE.RicciFlow
end
