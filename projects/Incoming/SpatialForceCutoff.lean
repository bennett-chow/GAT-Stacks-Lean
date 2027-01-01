/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceControl

/-! # Uniform contact data for the corrected force -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open private forcedBounds from SpatialForceControl
open private direction_bound coord_uniform cutoff_uniform from
  RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact

/- The cutoff and basis estimates are the ones from NativeUniformContact.
The fixed trace needs only an upper bound. The three unit directions
cost at most μ each when passing back to the uncorrected force. -/
private theorem cutoff_data (b : Frame) (V : Set E) (ρ : E → ℝ) (μ R C : ℝ)
    (hc : IsCompact V) (hρ : ∀ z ∈ V, ContDiffAt ℝ ∞ ρ z)
    (hμ : 0 ≤ μ) (hr : 1 ≤ R) (hB : ∀ i, ‖b i‖ ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : Set E) (G : E → Bilin) (L : E → ℝ),
      nativePositiveChart U G → V ⊆ U →
      SpatialForceBounds V (fun y a d => G y a d) L μ R C →
      (∀ z ∈ V, ∀ a : E, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) →
      ∀ z ∈ V, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
        forcedBounds b e z G L ρ μ K := by
  let J := Fin (Module.finrank ℝ E)
  let D := C + μ
  obtain ⟨K, hk, hcut, hcoord, hsum, hforce, hdiag, hder⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((cutoff_uniform V ρ R hc hρ).and
      ((coord_uniform b R).and ((eventually_ge_atTop (∑ _i : J, R * R ^ 2)).and
        ((eventually_ge_atTop (∑ _i : J, C)).and
          ((eventually_ge_atTop (D + D + D)).and (eventually_ge_atTop (C + C)))))))).exists
  refine ⟨K, hk, ?_⟩
  intro U G L hu hv hl hg z hz e he
  have hnorm := direction_bound R hr (G z) (hg z hz)
  have hlen (i) : ‖e i‖ ≤ R := by
    apply hnorm
    simpa using congrArg (fun M => M i i) he
  obtain ⟨h₁, h₂, h₃⟩ := hcut z hz e hlen
  let F := nativeKahlerForcing L
  let H := fun (a d y : E) => F a d y + μ * G y a d
  have hf := hl z hz
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    exact (hg z hz (b i)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)
        (zero_le_one.trans hr))
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hforce
    have hp := ((hu.2 z (hv hz)).2 (b i) (b.ne_zero i)).le
    exact (le_add_of_nonneg_right (mul_nonneg hμ hp)).trans
      ((le_abs_self _).trans (hf (b i) (b i) (hB i) (hB i)).2.1)
  have diag (u : E) (hu : G z u u = 1) : |F u u z| ≤ D := by
    have bd : |F u u z + μ * G z u u| ≤ C := (hf u u (hnorm u hu) (hnorm u hu)).2.1
    rw [hu, mul_one, abs_le] at bd
    unfold D
    rw [abs_le]
    constructor <;> linarith
  intro a d v ha hd hw
  have hA := hnorm a ha
  have hD := hnorm d hd
  have hV := hnorm v hw
  refine ⟨hcoord v hV, ?_, ?_⟩
  · refine (abs_add_le _ _).trans (le_trans ?_ hdiag)
    exact add_le_add ((abs_add_le _ _).trans (add_le_add (diag a ha) (diag d hd))) (diag v hw)
  have shift (u w : E) (hu' : ‖u‖ ≤ R) :
      fderiv ℝ (F u d) z w = fderiv ℝ (H u d) z w -
        μ * fderiv ℝ (fun y => G y u d) z w := by
    have diff : DifferentiableAt ℝ (H u d) z := (hf u d hu' hD).1
    have dg := (hu.1.2.1 z (hv hz) u d).differentiableAt (by simp)
    have eq : F u d = fun y => H u d y - μ * G y u d := by
      funext y
      exact (add_sub_cancel_right _ _).symm
    rw [eq, fderiv_fun_sub diff (dg.const_mul μ), fderiv_const_mul dg]
    rfl
  have ih : ‖Complex.I • a‖ ≤ R := by simpa [norm_smul] using hA
  have iv : ‖Complex.I • v‖ ≤ R := by simpa [norm_smul] using hV
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    ((add_le_add ((hf a d hA hD).2.2 v hV)
      ((hf (Complex.I • a) d ih hD).2.2 (Complex.I • v) iv)).trans hder))
  change |fderiv ℝ (F a d) z v + fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v) +
    2 * μ * G z (nativeKahlerGamma G z v d) a| =
      |fderiv ℝ (H a d) z v + fderiv ℝ (H (Complex.I • a) d) z (Complex.I • v)|
  rw [shift a v hA, shift _ _ ih, mul_comm 2 μ, mul_assoc μ 2,
    ← spatial_force_projection U G hu z (hv hz) a d v]
  congr 1
  ring


end MMPCheck.Projective
end
