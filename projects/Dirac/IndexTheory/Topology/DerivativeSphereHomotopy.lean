import DifferentialGeometry.External.CanonicalTopology.Analysis.LocalDerivativeHomotopy
import DifferentialGeometry.Topology.Manifold.SphereDirection

/-! # Smooth sphere homotopy at a nondegenerate zero

The existing punctured-ball derivative homotopy supplies nonvanishing. We
normalize its explicit interpolation and prove smoothness on an open
neighborhood of each closed sphere cylinder. This is the analytic homotopy
needed for the nondegenerate local-residue argument, without an appeal to a
degree–integral comparison.
-/

noncomputable section
open Set Metric Filter Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n m : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = m + 1)]

/-- Near a nondegenerate zero, the normalized field on every sufficiently small
sphere has a smooth homotopy to its normalized derivative. The displayed
formula pins the homotopy, and the open neighborhood includes both time faces.
The same radius also isolates the zero of the original field. -/
theorem exists_smooth_sphere_derivative_homotopy {f : E → F} {s : Set E}
    (A : E ≃L[ℝ] F) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) 0)
    (hs : IsOpen s) (h0 : (0 : E) ∈ s) (hfs : ContDiffOn ℝ ∞ f s) :
    ∃ r > 0, ball (0 : E) r ⊆ s ∧
      (∀ x ∈ ball (0 : E) r \ {0}, f x ≠ 0) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ (h : ℝ × sphere (0 : E) 1 → sphere (0 : F) 1)
        (U : Set (ℝ × sphere (0 : E) 1)),
        IsOpen U ∧ Icc (0 : ℝ) 1 ×ˢ univ ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 m) ∞ h U ∧
        (∀ p ∈ U, (h p : F) =
          ‖A (ρ • (p.2 : E)) + p.1 • (f (ρ • (p.2 : E)) - A (ρ • (p.2 : E)))‖⁻¹ •
            (A (ρ • (p.2 : E)) + p.1 • (f (ρ • (p.2 : E)) - A (ρ • (p.2 : E))))) ∧
        (∀ x, (h (0, x) : F) = ‖A (x : E)‖⁻¹ • A (x : E)) ∧
        (∀ x, (h (1, x) : F) = ‖f (ρ • (x : E))‖⁻¹ • f (ρ • (x : E))) := by
  classical
  obtain ⟨r, hr, hrs, g, k, _, hk, H, hH⟩ :=
    exists_punctured_ball_derivative_homotopy A hzero hf (hs.mem_nhds h0) hfs.continuousOn
  have hn (x : E) (hx : x ∈ ball (0 : E) r \ {0}) : f x ≠ 0 := by
    have h := (k ⟨x, hx⟩).property
    rw [hk ⟨x, hx⟩] at h
    exact h
  refine ⟨r, hr, hrs, hn, ?_⟩
  intro ρ hρ hρr
  let q : ℝ × sphere (0 : E) 1 → E := fun p => ρ • (p.2 : E)
  let B : ℝ × sphere (0 : E) 1 → F := fun p => A (q p) + p.1 • (f (q p) - A (q p))
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E) ∞ q :=
    (show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun _ : ℝ × sphere (0 : E) 1 => ρ) from contMDiff_const).smul
      (contMDiff_coe_sphere.comp contMDiff_snd)
  have hqs (x : sphere (0 : E) 1) : ρ • (x : E) ∈ ball (0 : E) r \ {0} := by
    refine ⟨?_, smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere x)⟩
    simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_eq_of_mem_sphere, mul_one] using hρr
  have hB (p : ℝ × sphere (0 : E) 1) (hp : q p ∈ s) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, F) ∞ B p := by
    have hA := A.toContinuousLinearMap.contMDiff.contMDiffAt.comp p (hq p)
    have hff := (hfs.contDiffAt (hs.mem_nhds hp)).contMDiffAt.comp p (hq p)
    exact hA.add (contMDiffAt_fst.smul (hff.sub hA))
  have hBn (p : ℝ × sphere (0 : E) 1) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ univ) : B p ≠ 0 := by
    let z : ↥(ball (0 : E) r \ {0}) := ⟨q p, hqs p.2⟩
    have hh := (H (⟨p.1, hp.1⟩, z)).property
    rw [hH (⟨p.1, hp.1⟩, z)] at hh
    exact hh
  let U : Set (ℝ × sphere (0 : E) 1) := {p | q p ∈ s ∧ B p ≠ 0}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem ((hs.preimage hq.continuous).mem_nhds hp.1)
      ((hB p hp.1).continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hp.2))
  have hCU : Icc (0 : ℝ) 1 ×ˢ univ ⊆ U := fun p hp =>
    ⟨hrs (hqs p.2).1, hBn p hp⟩
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [show finrank ℝ F = m + 1 from Fact.out]
    omega)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := F)).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  let v₀ : sphere (0 : F) 1 := ⟨v, hv⟩
  let h : ℝ × sphere (0 : E) 1 → sphere (0 : F) 1 := fun p => sphereDirection v₀ (B p)
  have hformula (p : ℝ × sphere (0 : E) 1) (hp : p ∈ U) :
      (h p : F) = ‖B p‖⁻¹ • B p := coe_sphereDirection v₀ hp.2
  refine ⟨h, U, hU, hCU, ?_, hformula, ?_, ?_⟩
  · intro p hp
    exact (((contMDiffOn_sphereDirection (n := m) v₀) (B p) hp.2).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hp.2)).comp p (hB p hp.1) |>.contMDiffWithinAt
  · intro x
    rw [hformula (0, x) (hCU ⟨by simp, mem_univ x⟩)]
    simp only [B, q, zero_smul, add_zero, map_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_inv_rev, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
  · intro x
    rw [hformula (1, x) (hCU ⟨by simp, mem_univ x⟩)]
    simp only [B, q, one_smul, add_sub_cancel]

end DifferentialGeometry.Analysis
