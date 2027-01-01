/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialUniformInputs

/-! # Uniform bounds for smooth parameter slices -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

section Slices
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem slice_jet {U : Set X} (op : IsOpen U) (t : ℝ)
    (ht : t ∈ Ioo (-1 : ℝ) 2) {C : ℝ} {k : ℕ} {P : ℝ × X → F}
    (h : nativeJetBound (Ioo (-1 : ℝ) 2 ×ˢ U) C k P) :
    nativeJetBound U C k (fun z => P (t,z)) := by
  let A := fun z : X => (t,z)
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have da (z : X) : HasFDerivAt A L z :=
    (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  induction k generalizing P with
  | zero =>
    refine ⟨fun z hz => (h.1 _ ⟨ht, hz⟩).comp z
      (contDiffAt_const.prodMk contDiffAt_id), fun z hz => h.2.1 _ ⟨ht, hz⟩, ?_⟩
    intro z hz y hy
    have bound := h.2.2 (t,z) ⟨ht, hz⟩ (t,y) ⟨ht, hy⟩
    simpa [Prod.norm_def] using bound
  | succ k ih =>
    refine ⟨ih h.1, fun v hv => jet_congr op (ih (h.2 (L v) ?_)) ?_⟩
    · simpa [L, Prod.norm_def] using hv
    intro z hz
    change fderiv ℝ P (A z) (L v) = fderiv ℝ (P ∘ A) z v
    rw [fderiv_comp z (((jet_zero h).1 (A z) ⟨ht, hz⟩).differentiableAt (by simp))
      (da z).differentiableAt, (da z).fderiv]
    rfl

/-- Apply compact estimates on a product containing the closed
parameter interval in its interior. Use the original functions on
the finite exceptional set of indices. -/
theorem spatial_uniform_jets (U : Set X) (P : ℝ × X → F) (f : ℕ → X → F) (k : ℕ) :
    SpatialUniformJets U P f k := by
  intro op comp hs sm tail
  let V := Ioo (-1 : ℝ) 2 ×ˢ U
  have ov : IsOpen V := isOpen_Ioo.prod op
  have kv : IsCompact (closure V) := by
    unfold V
    rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 2)]
    exact isCompact_Icc.prod comp
  have reg (z : ℝ × X) (hz : z ∈ closure V) : ContDiffAt ℝ ∞ P z := by
    unfold V at hz
    rw [closure_prod_eq] at hz
    exact hs z.1 z.2 hz.2
  obtain ⟨N, fromN⟩ := eventually_atTop.1 tail
  have big := native_compact_jets k (fun _ : Fin 1 => V) (fun _ => P) (fun _ => ov)
    (fun _ => kv) (fun _ => reg)
  have small := native_compact_jets k (fun _ : Fin N => U) (fun i => f i.val)
    (fun _ => op) (fun _ => comp) (fun i => sm i.val)
  filter_upwards [big, small] with C hC lo
  intro j
  rcases lt_or_ge j N with hj | hj
  · exact lo ⟨j,hj⟩
  obtain ⟨t, ht, eq⟩ := fromN j hj
  have hi : t ∈ Ioo (-1 : ℝ) 2 := ⟨lt_of_lt_of_le (by norm_num) ht.1,
    lt_of_le_of_lt ht.2 (by norm_num)⟩
  exact jet_congr op (slice_jet op t hi (hC 0)) (fun _ hz => (eq _ hz).symm)

end Slices


end MMPCheck.Projective
end
