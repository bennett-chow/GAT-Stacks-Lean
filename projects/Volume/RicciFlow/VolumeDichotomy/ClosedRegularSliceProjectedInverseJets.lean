/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalInvertibility
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Projecting a glued inverse back into the limiting slice

Only a fixed open tube around the embedded compact set is needed for the
retraction. The precompact coordinate domain and one common row offset are
constructed before taking any derivatives or testing local injectivity.
-/
noncomputable section
open Set Filter Function DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- In limiting slice coordinates the retracted inverse averages converge
smoothly to the identity. Its differential is invertible on the compact set
on one common late tail and it is injective near every one of its points. -/
theorem closedRegularSlice_retracted_inverse_jets_and_local_injectivity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (a : ℕ → E → F) (e : E → F) (q : F → E)
    (conv : MapCInfConvergenceOnCompacts U a e) (sa : ∀ n, ContDiffOn ℝ ∞ (a n) U)
    (se : ContDiffOn ℝ ∞ e U) (sq : ContDiffOn ℝ ∞ q V) (target : MapsTo e U V)
    (fixed : ∀ x ∈ U, q (e x) = x) (K : Set E) (hK : IsCompact K) (inU : K ⊆ U) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∃ o : ℕ,
      (∀ k, MapsTo (a (k+o)) W V) ∧
      MapCInfConvergenceOnCompacts W (fun k => q ∘ a (k+o)) id ∧
      (∀ᶠ n in atTop, IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (q ∘ a n) K) ∧
      ∀ p ∈ K, ∃ S ∈ 𝓝 p, ∀ᶠ n in atTop, InjOn (q ∘ a n) S := by
  let := FiniteDimensional.proper ℝ E
  let := FiniteDimensional.complete ℝ E
  obtain ⟨L, compact, inInterior, subset⟩ := exists_compact_between hK hU inU
  let W := interior L
  have openW : IsOpen W := isOpen_interior
  have inL : W ⊆ L := interior_subset
  have core : W ⊆ U := inL.trans subset
  obtain ⟨o, cap⟩ := eventually_atTop.mp
    (conv.eventually_mapsTo compact subset (se.continuousOn.mono subset) hV
      (target.mono_left subset))
  have tube (k : ℕ) : MapsTo (a (k+o)) W V := (cap (k+o) (Nat.le_add_left o k)).mono_left inL
  have tail : MapCInfConvergenceOnCompacts W (fun k => a (k+o)) e :=
    fun H hH inside n => (conv.comp_subseq (strictMono_id.add_const o)) H hH (inside.trans core) n
  have composed := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional openW hV tail
    (mapCInfConvergence_const (U := V) q) (fun k => (sa (k+o)).mono core) (se.mono core)
    (fun _ => sq) sq (target.mono_left core) tube
  have cid : MapCInfConvergenceOnCompacts W (fun k => q ∘ a (k+o)) id :=
    composed.congr openW (fun _ _ _ => rfl) (fun z hz => (fixed z (core hz)).symm)
  have smooth (k : ℕ) : ContDiffOn ℝ ∞ (q ∘ a (k+o)) W :=
    sq.comp ((sa (k+o)).mono core) (tube k)
  have unshift {P : ℕ → Prop} (hp : ∀ᶠ k in atTop, P (k+o)) : ∀ᶠ k in atTop, P k := by
    rwa [← map_add_atTop_eq_nat o, eventually_map]
  refine ⟨W, openW, inInterior, core, o, tube, cid, ?_, ?_⟩
  · exact unshift (cid.eventually_isLocalDiffeomorphOn
      openW hK inInterior (.of_forall smooth))
  · intro p hp
    obtain ⟨S, hs, inj⟩ := cid.eventually_injOn_nhds openW
      (.of_forall fun k => (smooth k).differentiableOn (by simp)) (inInterior hp)
    exact ⟨S, hs, unshift inj⟩

end RicciFlow.VolumeDichotomy
