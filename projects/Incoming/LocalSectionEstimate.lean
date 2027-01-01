/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LocalSectionTest

/-! # A single logarithmic lower bound from local sections

Work on the compact space of all pairs with equal image, including
pairs over the deleted locus. The outgoing section can vanish there.
No global base twist or uniform section degree is needed.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology Manifold ContDiff
namespace MMPCheck

private theorem local_ratio {u v m q c C : ℝ} {k : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
    (hu : c ≤ u) (hv : v ≤ C) (he : u * q ^ k = v * m ^ k) :
    (Real.log c - Real.log C) / k ≤ Real.log (m / q) := by
  have he' : u = v * (m / q) ^ k := by
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_pos hq k).ne']
    exact he
  have bound : c ≤ C * (m / q) ^ k :=
    (hu.trans he'.le).trans (mul_le_mul_of_nonneg_right hv (pow_pos (div_pos hm hq) k).le)
  have h := Real.log_le_log hc bound
  rw [Real.log_mul hC.ne' (pow_pos (div_pos hm hq) k).ne', Real.log_pow] at h
  rw [div_le_iff₀ (show 0 < (k : ℝ) by exact_mod_cast hk), mul_comm]
  linarith

/-- The closed equalizer of the two markings admits a finite subcover
by the local estimates, each with its own exponent. -/
theorem local_section_bound : LocalSectionBound := by
  intro X Z Y N _ _ _ _ _ _ p r a b m q cp cr label hm hq test
  let S : Set (X × Z) := {t | p t.1 = r t.2}
  have compact : IsCompact S :=
    (isClosed_eq (cp.comp continuous_fst) (cr.comp continuous_snd)).isCompact
  let P : Set (X × Z) → Prop := fun W =>
    ∃ K : ℝ, ∀ n, (a n, b n) ∈ W → K ≤ Real.log (m n / q n)
  suffices h : P S by
    obtain ⟨K, hK⟩ := h
    exact ⟨K, fun n => hK n (label n)⟩
  apply compact.induction_on (p := P)
  · exact ⟨0, fun _ h => False.elim h⟩
  · rintro A B h ⟨K, hK⟩
    exact ⟨K, fun n hn => hK n (h hn)⟩
  · rintro A B ⟨K, hK⟩ ⟨L, hL⟩
    exact ⟨min K L, fun n hn => hn.elim
      (fun h => (min_le_left _ _).trans (hK n h))
      (fun h => (min_le_right _ _).trans (hL n h))⟩
  rintro ⟨x, z⟩ hx
  obtain ⟨k, u, v, hk, cu, cv, hp, he⟩ := test x z hx
  let c := u x / 2
  let C := max (v z + 1) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hu : ∀ᶠ t : X × Z in 𝓝 (x, z), c < u t.1 :=
    (cu.tendsto.comp (continuous_fst.tendsto (x, z))).eventually (lt_mem_nhds (half_lt_self hp))
  have hv : ∀ᶠ t : X × Z in 𝓝 (x, z), v t.2 < C :=
    (cv.tendsto.comp (continuous_snd.tendsto (x, z))).eventually
      (gt_mem_nhds ((lt_add_one (v z)).trans_le (le_max_left _ _)))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hu.and (hv.and he)),
    (Real.log c - Real.log C) / k, ?_⟩
  intro n hn
  exact local_ratio hk (hm n) (hq n) (half_pos hp) hC
    hn.1.le hn.2.1.le (hn.2.2 n rfl)

attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Match the exact universal log-ratio input to projective_determinant
for the pulled-back measure of the prescribed restart. -/
theorem local_section_weight {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Z] [T2Space Y]
    (p : X → Y) (r : Z → Y) (a : N → X) (b : N → Z) (cp : Continuous p) (cr : Continuous r)
    (label : ∀ n, p (a n) = r (b n))
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : Measure N)
    (m q : N → ℝ) (hm : ∀ x, 0 < m x) (cq : Continuous q) (hq : ∀ x, 0 < q x)
    (he : μ = adaptedVolume h q) (test : LocalSectionTest p r a b m q) :
    ∀ v : N → ℝ, Continuous v → (∀ x, 0 < v x) → μ = adaptedVolume h v →
      ∃ K : ℝ, ∀ x, K ≤ Real.log (m x / v x) := by
  intro v cv hv hμ
  rw [unique_weight h v q cv cq hv hq (hμ.symm.trans he)]
  exact local_section_bound p r a b m q cp cr label hm hq test

end MMPCheck
end
