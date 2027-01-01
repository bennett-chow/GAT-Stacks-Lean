/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowValue

/-! # Intrinsic projective weight of a homogeneous family -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Continuity of local evaluations on the given topological
space. The homomorphisms outside the chart are immaterial. -/
def nativeDiscLocalValues {M : Scheme.{u}} {Y : Type*} [TopologicalSpace Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) : Prop :=
  Continuous m ∧ ∀ (U : M.Opens) (y : Y), m y ∈ U →
    ∃ E : Y → Γ(M, U) →+* ℂ, (∀ b, ContinuousAt (fun z => E z b) y) ∧
      ∀ z (hz : m z ∈ U) b, E z b = ε z (M.presheaf.germ U (m z) hz b)

/-- A chart-independent squared norm for an arbitrary
homogeneous family, including at its common zeros. -/
def nativeDiscProjNormContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β L ι : Type*}
    [Fintype β] [Fintype L] [Fintype ι] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {N : ℕ}, 0 < N → ∀ (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N)
      (m : M) (ε : M.presheaf.stalk m →+* ℂ) [IsLocalHom ε],
      ∃ q : ℝ, 0 ≤ q ∧ (0 < q ↔ ∃ r j, i m ∈ Proj.basicOpen 𝒜 (g r j)) ∧
        ∀ (b : β) (h : i m ∈ Proj.basicOpen 𝒜 (v b)),
          let F := fun r j => nativeDiscProjValue 𝒜 i m ε (hv b) h (hg r j)
          let z := fun k => nativeDiscProjValue 𝒜 i m ε (hv b) h (hv k)
          0 < ∑ k, ‖z k‖ ^ 2 ∧ q = (∑ r, ∑ j, ‖F r j‖ ^ 2) / (∑ k, ‖z k‖ ^ 2) ^ N

private lemma disc_weight_change {β L ι : Type*} [Fintype β] [Fintype L] [Fintype ι]
    (F G : L → ι → ℂ) (z w : β → ℂ) (a : ℂ) (N : ℕ)
    (ha : a ≠ 0) (hf : ∀ r j, F r j = a ^ N * G r j) (hz : ∀ k, z k = a * w k) :
    (∑ r, ∑ j, ‖F r j‖ ^ 2) / (∑ k, ‖z k‖ ^ 2) ^ N =
      (∑ r, ∑ j, ‖G r j‖ ^ 2) / (∑ k, ‖w k‖ ^ 2) ^ N := by
  have he : (‖a‖ ^ N) ^ 2 = (‖a‖ ^ 2) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [hf, hz, norm_mul, norm_pow, mul_pow, he, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity : (‖a‖ ^ 2) ^ N ≠ 0)]

/-- A single lift computes the intrinsic weight. Cancel only
the transition coordinate, never the row numerator. -/
theorem native_disc_proj_norm : nativeDiscProjNormContract 𝒜 := by
  intro M i β L ι _ _ _ v hv had N hn g hg m ε _
  obtain ⟨a, ha⟩ := (native_disc_proj_cover 𝒜 v hv had).1 (i m)
  let F := fun r j => nativeDiscProjValue 𝒜 i m ε (hv a) ha (hg r j)
  let z := fun k => nativeDiscProjValue 𝒜 i m ε (hv a) ha (hv k)
  have hF (r j) : F r j ≠ 0 ↔ i m ∈ Proj.basicOpen 𝒜 (g r j) :=
    (native_disc_row_value 𝒜 i m ε (hv a) ha (hg r j) hn).1
  have hz (k) : z k ≠ 0 ↔ i m ∈ Proj.basicOpen 𝒜 (v k) :=
    (native_disc_row_value 𝒜 i m ε (hv a) ha (hv k) Nat.one_pos).1
  have h₀ : 0 < ∑ k, ‖z k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr ((hz a).mpr ha)) 2⟩
  refine ⟨(∑ r, ∑ j, ‖F r j‖ ^ 2) / (∑ k, ‖z k‖ ^ 2) ^ N, by positivity, ?_, ?_⟩
  · constructor
    · intro h
      by_contra! h'
      have he (r j) : F r j = 0 := not_ne_iff.mp (mt (hF r j).mp (h' r j))
      simp [he] at h
    rintro ⟨r, j, hj⟩
    apply div_pos _ (pow_pos h₀ N)
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨r, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr ((hF r j).mpr hj)) 2⟩
  intro b hb G w
  have hw : w b ≠ 0 := (native_disc_row_value 𝒜 i m ε (hv b) hb (hv b) Nat.one_pos).1.mpr hb
  refine ⟨Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨b, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hw) 2⟩, ?_⟩
  apply disc_weight_change F G z w (z b) N ((hz b).mpr hb)
  · exact fun r j => (native_disc_row_value 𝒜 i m ε (hv a) ha (hg r j) hn).2 (hv b) hb
  intro k
  simpa only [pow_one] using
    (native_disc_row_value 𝒜 i m ε (hv a) ha (hv k) Nat.one_pos).2 (hv b) hb

end DifferentialGeometry.PDE.RicciFlow
end
