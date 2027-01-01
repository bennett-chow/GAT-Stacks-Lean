/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingGraph
import OriginalDiscMarkingInverseSources

/-! # Projective columns in the marked graph charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open scoped NNReal

/-- Recover the joint chart contract from affine polynomial images
with the source and target columns among their coordinates. Extra
coordinates may record inverses on principal opens. -/
def nativeDiscIsoMarkingGraphContract : Prop :=
  ∀ {R : Type*} [MetricSpace R] [CompactSpace R]
    {β γ : Type*} [Fintype β] [Fintype γ] (G : R → β → β → ℂ) (F : R → γ → γ → ℂ),
    Continuous G → Function.Injective G → Continuous F →
    (∀ a, ∃ (k : β) (b : γ) (m : ℕ) (i : β → Fin m) (j : γ → Fin m)
        (φ : R → Fin m → ℂ) (O : Set R) (S : Set (MvPolynomial (Fin m) ℂ)),
      O ∈ 𝓝 a ∧ ContinuousAt φ a ∧
      (∀ v ∈ O, φ v (i k) ≠ 0 ∧ nativeDiscProjector (φ v ∘ i) = G v ∧
        F v b b ≠ 0 ∧ nativeDiscProjector (φ v ∘ j) = F v ∧
        ∀ l, φ v (j l) = F v l b / F v b b) ∧
      (∀ z, (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔ z ∈ φ '' O) ∧
      ∃ W ∈ 𝓝 a, ∃ H : ℝ, 0 ≤ H ∧
        ∀ v ∈ W, ∀ w ∈ W, dist v w ≤ H * dist (φ w) (φ v)) →
    ∀ y, nativeMarkedGraphCharts F y

/-- The normalized source prevents a distant lift of a nearby
zero. Freeze the target column and use its local Lipschitz bound. -/
theorem native_disc_iso_marking_graph : nativeDiscIsoMarkingGraphContract := by
  intro R _ _ β γ _ _ G F hG hinj hF h y a ha
  subst y
  obtain ⟨k, b, m, i, j, φ, O, S, hO, hφ, hcol, he, W, hW, H, hH, hw⟩ := h a
  have haO := mem_of_mem_nhds hO
  obtain ⟨hk, _, hb, hrep, hratio⟩ := hcol a haO
  let P := fun z : Fin m → ℂ => nativeDiscProjector (z ∘ i)
  have hP : ContinuousAt P (φ a) := by
    have hπ : ContinuousAt (fun z : Fin m → ℂ => z ∘ i) (φ a) :=
      continuousAt_pi.mpr fun l => (continuous_apply (i l)).continuousAt
    have hc : ContinuousAt nativeDiscProjector ((fun z : Fin m → ℂ => z ∘ i) (φ a)) :=
      (native_disc_projector (φ a ∘ i) k hk).1.continuousAt
    exact hc.comp (f := fun z : Fin m → ℂ => z ∘ i) hπ
  have hmark : (φ a ∘ j) b ≠ 0 := by
    change φ a (j b) ≠ 0
    rw [hratio b, div_self hb]
    exact one_ne_zero
  obtain ⟨_, T, C, hT, _, hL⟩ := native_disc_marking_column (φ a ∘ j) b hmark
  rw [hrep] at hT
  let V := O ∩ W ∩ F ⁻¹' T
  have hV : V ∈ 𝓝 a := inter_mem (inter_mem hO hW)
    (hF.continuousAt.preimage_mem_nhds hT)
  obtain ⟨U, hU, hu, δ, hδ, hr⟩ := native_disc_marking_graph G φ P a O V hG hinj
    hφ hP haO (fun v hv => (hcol v hv).2.1) hV
  refine ⟨m, φ, U, V, S, range j, φ a, δ + ‖φ a‖, C, H, δ, hU, C.coe_nonneg, hH, hδ, ?_, ?_⟩
  · intro v hv hvj
    have heq : φ v ∘ j = φ a ∘ j := funext fun l => hvj _ (mem_range_self l)
    rw [← (hcol v hv.1.1).2.2.2.1, heq, hrep]
  intro v hv
  have hv' := hu hv
  obtain ⟨hd, hlift⟩ := hr v hv
  refine ⟨(norm_le_norm_sub_add (φ v) (φ a)).trans
    (add_le_add (by rwa [← dist_eq_norm]) le_rfl), (he _).mpr ⟨v, hv'.1.1, rfl⟩, ?_,
    fun z hz hzero => hlift z hz ((he z).mp hzero), fun w hw' => hw v hv'.1.2 w hw'.1.2⟩
  rintro _ ⟨l, rfl⟩
  rw [(hcol v hv'.1.1).2.2.2.2 l, hratio l]
  have hC := hL.dist_le_mul (F v) hv'.2 (F a) (mem_of_mem_nhds hT)
  exact (dist_pi_le_iff (mul_nonneg C.coe_nonneg dist_nonneg)).mp hC l

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_graph))

end DifferentialGeometry.PDE.RicciFlow
end
