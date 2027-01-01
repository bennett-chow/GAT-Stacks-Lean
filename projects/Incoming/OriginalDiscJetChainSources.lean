/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetChain
import OriginalDiscMetricSystemSources

/-! # Mixed derivative estimates on the open cylinder -/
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

open FCapacityCanonicalApproximation

universe u v

/-- Every mixed derivative is jointly smooth on the original
open product, with uniform local bounds up to the upper time. -/
def nativeDiscMixedJetsContract : Prop :=
  ∀ {X : Type u} {F : Type (max u v)}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F),
    nativeDiscJetSystem b A f w g s T Ω U →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B) →
    ∀ k q : ℕ,
      let h := fun (t : ℝ) (z : X) => iteratedDeriv q
        (fun r => iteratedFDeriv ℝ k (w r) z) t
      ContDiffOn ℝ ∞ (Function.uncurry h) (Ioo s T ×ˢ Ω) ∧
      ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖h t z‖ ≤ B

open private joined_system from OriginalDiscJetPairSources

section Realization

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {Y Z : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X}
  {g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ} {s T : ℝ} {Ω : Set X}
  {u₀ : ℝ → X → Y}

private def represented (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ) (s T : ℝ) (Ω : Set X) (u₀ : ℝ → X → Y) : Prop :=
  ∃ (F : Type (max u v)) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (A : Fin (Module.finrank ℝ X) → F → X)
    (f : F × (X →L[ℝ] F) → F) (w : ℝ → X → F) (U : Set F) (φ : F → Y),
    nativeDiscJetSystem b A f w g s T Ω U ∧
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖fderiv ℝ (w t) z‖ ≤ B) ∧
    ContDiffOn ℝ ∞ φ U ∧ ∀ t ∈ Ioo s T, ∀ z ∈ Ω, u₀ t z = φ (w t z)

omit [FiniteDimensional ℂ X] in
private theorem rep_map (h : represented b g s T Ω u₀) (L : Y → Z) (hL : ContDiff ℝ ∞ L) :
    represented b g s T Ω (fun t z => L (u₀ t z)) := by
  obtain ⟨F, h₁, h₂, h₃, A, f, w, U, φ, hs, hf, hφ, he⟩ := h
  exact ⟨F, h₁, h₂, h₃, A, f, w, U, L ∘ φ, hs, hf, hL.comp_contDiffOn hφ,
    fun t ht z hz => congrArg L (he t ht z hz)⟩

private theorem rep_derivatives (h : represented b g s T Ω u₀) :
    represented b g s T Ω (fun t => fderiv ℝ (u₀ t)) ∧
    represented b g s T Ω (fun t z => deriv (fun r => u₀ r z) t) := by
  obtain ⟨F, _, _, _, A, f, w, U, φ, hs, hf, hφ, he⟩ := h
  let W := F × (X →L[ℝ] F)
  let V := U ×ˢ (univ : Set (X →L[ℝ] F))
  let J := fun t z => (w t z, fderiv ℝ (w t) z)
  let P := fun i (p : W) => A i p.1
  let B := nativeDiscLiftSource b A f
  obtain ⟨hj, hg⟩ := joined_system b A f w g s T Ω U hs hf
  have hd := native_disc_variable_gradient b P B J g s T Ω V hj hg
  obtain ⟨hj', hg'⟩ := joined_system b P B J g s T Ω V hj hd
  let V' := V ×ˢ (univ : Set (X →L[ℝ] W))
  let J' := fun t z => (J t z, fderiv ℝ (J t) z)
  let P' := fun i (p : W × (X →L[ℝ] W)) => P i p.1
  let B' := nativeDiscLiftSource b P B
  have hd' := native_disc_variable_gradient b P' B' J' g s T Ω V' hj' hg'
  obtain ⟨R, hr, hR⟩ := native_disc_jet_chain b A f w g s T Ω U φ u₀ hs hφ he
  constructor
  · exact ⟨W × (X →L[ℝ] W), inferInstance, inferInstance, inferInstance,
      P', B', J', V', fun p => (R p).1, hj', hd', hr.fst,
      fun t ht z hz => (hR t ht z hz).1.fderiv⟩
  · exact ⟨W × (X →L[ℝ] W), inferInstance, inferInstance, inferInstance,
      P', B', J', V', fun p => (R p).2, hj', hd', hr.snd,
      fun t ht z hz => (hR t ht z hz).2.deriv⟩

omit [FiniteDimensional ℂ X] in
private theorem rep_estimates (h : represented b g s T Ω u₀) :
    ContDiffOn ℝ ∞ (Function.uncurry u₀) (Ioo s T ×ˢ Ω) ∧
    ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ L, ‖u₀ t z‖ ≤ B := by
  obtain ⟨F, _, _, _, A, f, w, U, φ, hs, _, hφ, he⟩ := h
  obtain ⟨_, _, _, _, hw, hp, hc⟩ := hs
  constructor
  · exact (hφ.comp hw (fun p h => (hp _ h.1 _ h.2).1)).congr fun p h => he _ h.1 _ h.2
  intro L hL hl σ hσ
  obtain ⟨K, hk, hu, R, _, hK⟩ := hc L hL hl σ hσ
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hφ.continuousOn.mono hu)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht z hz
  rw [he t ⟨hσ.1.trans_le ht.1, ht.2⟩ z (hl hz)]
  exact (hC _ (hK t ht z hz).1).trans (le_max_left _ _)

private theorem rep_mixed (h : represented b g s T Ω u₀) (k q : ℕ) :
    represented b g s T Ω (fun t z => iteratedDeriv q
      (fun r => iteratedFDeriv ℝ k (u₀ r) z) t) := by
  induction q with
  | zero =>
    simp only [iteratedDeriv_zero]
    induction k with
    | zero =>
      let L := (continuousMultilinearCurryFin0 ℝ X Y).symm
      exact rep_map h L L.contDiff
    | succ k ih =>
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) Y).symm
      exact rep_map (rep_derivatives ih).1 L L.contDiff
  | succ q ih =>
    simp only [iteratedDeriv_succ]
    exact (rep_derivatives ih).2

end Realization

/-- Every successive derivative is a smooth function on one
of the finite enlarged systems. Compact ranges are used only
after fixing the two orders and a time margin. -/
theorem native_disc_mixed_jets : nativeDiscMixedJetsContract := by
  intro X F _ _ _ _ _ _ b A f w g s T Ω U hs hf k q h
  have hw : represented b g s T Ω w :=
    ⟨F, inferInstance, inferInstance, inferInstance, A, f, w, U, id, hs, hf,
      contDiffOn_id, fun _ _ _ _ => rfl⟩
  exact rep_estimates (rep_mixed hw k q)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_mixed_jets))

end DifferentialGeometry.PDE.RicciFlow
end
