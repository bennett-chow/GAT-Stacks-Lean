/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CompactTargetJets
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite observations of actual preferred-chart jets

Actual functions supply continuous derivative fields on compact cores. The
observation target is an existing finite product of continuous-map Banach
spaces. It does not declare arbitrary fields to be compatible jets and does
not require a newly completed global space of finite-smooth functions.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- One compact core in an actual preferred chart, retaining its target law. -/
structure CompactPreferredChartCore (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  /-- The actual preferred-chart center. -/
  center : M
  /-- The compact coordinate core inside that chart target. -/
  carrier : Set E
  isCompact : IsCompact carrier
  subset_target : carrier ⊆ (extChartAt I center).target

instance compactPreferredChartCoreCompactSpace
    (K : CompactPreferredChartCore I M) : CompactSpace K.carrier :=
  isCompact_iff_compactSpace.mp K.isCompact

/-- The finite observation space uses actual multilinear tensors and the usual
supremum norm on continuous functions. Its fields need not be compatible jets. -/
abbrev FiniteChartJetSpace {ι : Type*} (K : ι → CompactPreferredChartCore I M) (m : ℕ) :=
  (i : ι) → (q : Fin (m + 1)) →
    C((K i).carrier, ContinuousMultilinearMap ℝ (fun _ : Fin q.val => E) ℝ)

/-- Restrict actual derivatives of an actual finite-smooth chart representative
only after differentiating on the original open preferred-chart target. -/
def finiteChartJetObservation {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) [IsManifold I m M] (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    FiniteChartJetSpace K m := fun i q =>
  ⟨fun x => iteratedFDeriv ℝ q.val (φ ∘ (extChartAt I (K i).center).symm) x.val, by
    have hf : ContDiffOn ℝ m (φ ∘ (extChartAt I (K i).center).symm)
        (extChartAt I (K i).center).target :=
      (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn
    have hc := ContinuousOn.continuousOn_iteratedFDeriv hf
      (isOpen_extChartAt_target (K i).center)
      (show (q.val : ℕ∞ω) ≤ m by exact_mod_cast (show q.val ≤ m by omega))
    exact (hc.mono (K i).subset_target).domRestrict⟩

omit [I.Boundaryless] in
/-- The observation target is complete by the existing continuous-map and
finite-product instances, independently of any jet compatibility assertion. -/
theorem finiteChartJetSpace_complete {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    CompleteSpace (FiniteChartJetSpace K m) := by infer_instance

/-- Its norm is exactly the uniform bound on all actual chart derivatives
through m; the nonnegative B convention also covers an empty core family. -/
theorem norm_finiteChartJetObservation_le_iff {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) {B : ℝ} (hB : 0 ≤ B) :
    ‖finiteChartJetObservation K m φ hφ‖ ≤ B ↔
      ∀ i, ∀ x ∈ (K i).carrier, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (K i).center).symm) x‖ ≤ B := by
  simp only [pi_norm_le_iff_of_nonneg hB, ContinuousMap.norm_le _ hB]
  constructor
  · intro h i x hx q hq
    exact h i ⟨q, by omega⟩ ⟨x, hx⟩
  · intro h i q x
    exact h i x.val x.property q.val (by omega)

/-- The actual finite observation norm controls every input jet used in the
Gaussian and residual operator interfaces. -/
theorem norm_iteratedFDeriv_le_finiteChartJetObservation {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (i : ι) (x : E) (hx : x ∈ (K i).carrier) (q : ℕ) (hq : q ≤ m) :
    ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (K i).center).symm) x‖ ≤
      ‖finiteChartJetObservation K m φ hφ‖ :=
  (norm_finiteChartJetObservation_le_iff K m φ hφ (norm_nonneg _)).mp le_rfl i x hx q hq

/-- A covering family separates actual functions already at order zero. -/
theorem finiteChartJetObservation_norm_eq_zero_iff {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) [IsManifold I m M] (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ‖finiteChartJetObservation K m φ hφ‖ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    funext y
    obtain ⟨i, x, hx, rfl⟩ := hcover y
    have hh := norm_iteratedFDeriv_le_finiteChartJetObservation K m φ hφ i x hx 0 (by omega)
    rw [h, norm_iteratedFDeriv_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  · intro h
    apply le_antisymm _ (norm_nonneg _)
    apply (norm_finiteChartJetObservation_le_iff K m φ hφ le_rfl).mpr
    intro i x hx q hq
    have hz : φ ∘ (extChartAt I (K i).center).symm = fun _ => (0 : ℝ) := by
      funext z
      simp [h]
    rw [hz]
    simp

end ChartedSpace
