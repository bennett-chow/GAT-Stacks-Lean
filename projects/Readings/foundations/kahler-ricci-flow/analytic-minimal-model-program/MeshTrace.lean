/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProfileContraction

/-! # From one fixed input at a time to the whole compact strip

The error at a nearby parameter is controlled by the error at a
chosen parameter and two copies of the initial modulus. Compactness
allows finitely many choices before the outgoing time tends to zero.
-/

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {T X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {p : Filter T} {n : ℕ} {R : ℝ} {ψ : X → ℝ → ℝ} {u : T → ℕ → X → ℝ → ℝ}

/-- An estimate uniform in the mesh index at each fixed parameter
yields one estimate uniform in both the mesh and the parameter. -/
theorem uniform_mesh_trace
    (meshes : ∀ᶠ t in p, ∀ i, IsProfileMesh Y n R ψ (u t i))
    (modulus : ∀ s ∈ Icc (-R) R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in 𝓝[Icc (-R) R] s, ∀ x, |ψ x r - ψ x s| ≤ ε)
    (trace : ∀ s ∈ Icc (-R) R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in p, ∀ i x, |u t i x s - ψ x s| ≤ ε)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in p, ∀ i x, ∀ r ∈ Icc (-R) R, |u t i x r - ψ x r| ≤ ε := by
  let good := fun A : Set ℝ => ∀ᶠ t in p, ∀ i x, ∀ r ∈ A, |u t i x r - ψ x r| ≤ ε
  refine isCompact_Icc.induction_on (p := good) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ _ h => h.elim
  · intro A B sub hb
    filter_upwards [hb] with t ht
    exact fun i x r hr => ht i x r (sub hr)
  · intro A B ha hb
    filter_upwards [ha, hb] with t ta tb
    exact fun i x r hr => hr.elim (ta i x r) (tb i x r)
  intro s hs
  have ep : 0 < ε / 3 := by positivity
  refine ⟨Icc (-R) R ∩ {r | ∀ x, |ψ x r - ψ x s| ≤ ε / 3},
    inter_mem self_mem_nhdsWithin (modulus s hs _ ep), ?_⟩
  filter_upwards [meshes, trace s hs _ ep] with t mesh ht
  rintro i x r ⟨hr, close⟩
  have h₁ := (mesh i).contract hr hs close x
  have h₂ := ht i x
  have h₃ := close x
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- A single function of outgoing time majorizes every mesh error
eventually. Its values away from the limiting filter are immaterial. -/
theorem mesh_error_envelope
    {W : Type*} {f : T → ℕ → W → ℝ → ℝ} {v : W → ℝ → ℝ}
    (uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ i x, ∀ r ∈ Icc (-R) R,
      |f t i x r - v x r| ≤ ε) :
    ∃ e : T → ℝ, Tendsto e p (𝓝 0) ∧ ∀ᶠ t in p, ∀ i x, ∀ r ∈ Icc (-R) R,
      |f t i x r - v x r| ≤ e t := by
  let A := fun t => insert (0 : ℝ) {a | ∃ i x, ∃ r ∈ Icc (-R) R, a = |f t i x r - v x r|}
  have zero (t) : (0 : ℝ) ∈ A t := mem_insert _ _
  have bound (ε : ℝ) (he : 0 < ε) : ∀ᶠ t in p, ε ∈ upperBounds (A t) := by
    filter_upwards [uniform ε he] with t ht
    rintro a (rfl | ⟨i, x, r, hr, rfl⟩)
    · exact he.le
    exact ht i x r hr
  have bd : ∀ᶠ t in p, BddAbove (A t) := (bound 1 one_pos).mono fun _ h => ⟨1, h⟩
  refine ⟨fun t => sSup (A t), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    exact bd.mono fun t ht => ha.trans_le (le_csSup ht (zero t))
  · intro a ha
    filter_upwards [bound _ (half_pos ha)] with t ht
    exact (csSup_le ⟨0, zero t⟩ ht).trans_lt (half_lt_self ha)
  filter_upwards [bd] with t ht
  exact fun i x r hr => le_csSup ht (Or.inr ⟨i, x, r, hr, rfl⟩)

end MeasureTheory
