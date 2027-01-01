/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Convex.MatrixRayleigh
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-! # The minimizing sequence for the least horizontal curvature at infinity

The two limits defining the admissible centers are imposed together. Minimizing
over the closed set of matrix limits selects an actual sequence of centers
even if the original sequence does not achieve the global infimum.
-/

noncomputable section
open Set Filter DifferentialGeometry.Analysis.Convex
open scoped Topology
namespace RicciFlow.VolumeDichotomy

variable {X : Type*}

/-- Centers on which the potential escapes and the scalar-to-potential ratio tends to zero. -/
def scalarScaleEnd (f S : X → ℝ) : Filter X :=
  comap f atTop ⊓ comap (fun x => S x / f x) (𝓝 0)

instance (f S : X → ℝ) : IsCountablyGenerated (scalarScaleEnd f S) := by
  unfold scalarScaleEnd
  infer_instance

theorem tendsto_scalarScaleEnd_iff {Y : Type*} {l : Filter Y} {z : Y → X} {f S : X → ℝ} :
    Tendsto z l (scalarScaleEnd f S) ↔
      Tendsto (fun i => f (z i)) l atTop ∧ Tendsto (fun i => S (z i) / f (z i)) l (𝓝 0) := by
  simp only [scalarScaleEnd, tendsto_inf, tendsto_comap_iff, Function.comp_def]

/-- The set of actual matrix limits over all admissible center sequences. -/
def sectionalClusterSet (f S : X → ℝ) (A : X → Matrix (Fin 3) (Fin 3) ℝ) :
    Set (Matrix (Fin 3) (Fin 3) ℝ) := {B | MapClusterPt B (scalarScaleEnd f S) A}

theorem mem_sectionalClusterSet_iff {f S : X → ℝ} {A : X → Matrix (Fin 3) (Fin 3) ℝ} {B} :
    B ∈ sectionalClusterSet f S A ↔
      ∃ z : ℕ → X, Tendsto (fun i => f (z i)) atTop atTop ∧
        Tendsto (fun i => S (z i) / f (z i)) atTop (𝓝 0) ∧
        Tendsto (fun i => A (z i)) atTop (𝓝 B) := by
  let : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  constructor
  · intro h
    obtain ⟨z, hA, hz⟩ := MapClusterPt.exists_seq_tendsto h
    obtain ⟨hf, hs⟩ := tendsto_scalarScaleEnd_iff.mp hz
    exact ⟨z, hf, hs, hA⟩
  · rintro ⟨z, hf, hs, ha⟩
    exact MapClusterPt.of_comp (tendsto_scalarScaleEnd_iff.mpr ⟨hf, hs⟩) ha.mapClusterPt

theorem isCompact_sectionalClusterSet {f S : X → ℝ} {A : X → Matrix (Fin 3) (Fin 3) ℝ}
    {C : ℝ} (hC : ∀ᶠ x in scalarScaleEnd f S, ∀ i j, |A x i j| ≤ C) :
    IsCompact (sectionalClusterSet f S A) := by
  let K : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-C) C).matrix
  have hk : IsCompact K := isCompact_Icc.matrix
  refine hk.of_isClosed_subset isClosed_setOfPred_clusterPt ?_
  intro B hB
  apply hk.isClosed.mem_of_mapClusterPt hB
  filter_upwards [hC] with x hx
  exact fun i j => abs_le.mp (hx i j)

theorem posSemidef_iff_minimumRayleighQuotient3_nonneg
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ minimumRayleighQuotient3 A := by
  rw [minimumRayleighQuotient3_eq_min_eigenvalue hA]
  simpa using posSemidef_shift_iff_min_eigenvalue hA 0

/-- Failure of nonnegativity selects a single admissible sequence attaining the negative
global minimum. The factor two expresses the denominator S/2 after scalar normalization. -/
theorem exists_minimizing_sectional_sequence_of_not_posSemidef
    {f S : X → ℝ} {A : X → Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ}
    (hC : ∀ᶠ x in scalarScaleEnd f S, ∀ i j, |A x i j| ≤ C)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ sectionalClusterSet f S A)
    (hherm : B.IsHermitian) (hneg : ¬B.PosSemidef) :
    ∃ D ∈ sectionalClusterSet f S A, ∃ z : ℕ → X,
      Tendsto (fun i => f (z i)) atTop atTop ∧
      Tendsto (fun i => S (z i) / f (z i)) atTop (𝓝 0) ∧
      Tendsto (fun i => A (z i)) atTop (𝓝 D) ∧ 2 * minimumRayleighQuotient3 D < 0 ∧
      ∀ E ∈ sectionalClusterSet f S A, 2 * minimumRayleighQuotient3 D ≤
        2 * minimumRayleighQuotient3 E := by
  have hc := isCompact_sectionalClusterSet hC
  obtain ⟨D, hD, hm⟩ := hc.exists_isMinOn ⟨B, hB⟩ continuous_minimumRayleighQuotient3.continuousOn
  obtain ⟨z, hf, hq, hz⟩ := mem_sectionalClusterSet_iff.mp hD
  have hbad := lt_of_not_ge (hneg ∘ (posSemidef_iff_minimumRayleighQuotient3_nonneg hherm).2)
  have hle : ∀ E ∈ sectionalClusterSet f S A,
      minimumRayleighQuotient3 D ≤ minimumRayleighQuotient3 E := isMinOn_iff.mp hm
  exact ⟨D, hD, z, hf, hq, hz, by linarith [hle B hB], fun E hE => by linarith [hle E hE]⟩

end RicciFlow.VolumeDichotomy
