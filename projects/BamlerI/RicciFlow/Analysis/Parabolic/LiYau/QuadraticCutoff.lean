/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.FirstContact
import DifferentialGeometry.Analysis.Parabolic.Operator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import RicciFlow.Analysis.Parabolic.LiYau.ContactAlgebra

/-! # Quadratic comparison with compact cutoff supports -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A quadratic subsolution with energy damping is controlled by compact
cutoff maxima. The function and drift may be unbounded on the complete space;
only the cutoff product is maximized on a compact set. -/
theorem quadratic_cutoff_subsolution_le
    [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {T n D δ ε : ℝ} (hn : 0 < n) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (χ u Q : ℝ → M → ℝ)
    (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, χ t x ∈ Icc (0 : ℝ) 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2 * u p.1 p.2)
      (Icc 0 T ×ˢ K))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)))
    (hu_time : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hu_grad : ∀ t ∈ Ioc 0 T, ∀ x,
      MDiffAt (T% fun y => gradientFun (G.metric t) (u t) y) x)
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, D < u t x →
      8 * n * t * parabolicOperatorWithDrift G t X u t x ≤
        8 * n * u t x - (u t x) ^ 2 - 4 * t * u t x * Q t x)
    (hinit : ∀ x, χ 0 x * u 0 x ≤ 0)
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → D < u t x →
      ∃ q : ℝ → M → ℝ,
        q t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (univ : Set M)] (t, x), q p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
        MDiffAt (T% fun y => gradientFun (G.metric t) (q t) y) x ∧
        2 * n * parabolicOperatorWithDrift G t X q t x ≤
          2 * n * δ + q t x * Q t x + 4 * n ^ 2 * ε ∧
        (G.metric t).inner x (gradientFun (G.metric t) (q t) x)
          (gradientFun (G.metric t) (q t) x) ≤ ε * q t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      χ t x * u t x ≤ max D (8 * n * (1 + T * δ + (2 + 2 * n) * T * ε)) := by
  classical
  intro t ht x
  let C := max D (8 * n * (1 + T * δ + (2 + 2 * n) * T * ε))
  have hC : 0 ≤ C := hD.trans (le_max_left _ _)
  let F : ℝ × M → ℝ := fun p => χ p.1 p.2 * u p.1 p.2
  by_contra hnot
  have hbad : C < F (t, x) := lt_of_not_ge hnot
  have hxK : x ∈ K := by
    by_contra hx
    have hz : F (t, x) = 0 := by simp only [F, hsupport t ht x hx, zero_mul]
    exact (not_lt_of_ge hC) (hz ▸ hbad)
  obtain ⟨p, hp, hpmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    (show (Icc 0 T ×ˢ K).Nonempty from ⟨(t, x), ht, hxK⟩) hcont
  have hpbig : C < F p := hbad.trans_le (hpmax ⟨ht, hxK⟩)
  have hppos : 0 < F p := hC.trans_lt hpbig
  have hptime : 0 < p.1 := by
    have hpne : p.1 ≠ 0 := by
      intro heq
      have hi := hinit p.2
      simp only [F, heq] at hppos
      exact not_lt_of_ge hi hppos
    exact lt_of_le_of_ne hp.1.1 (Ne.symm hpne)
  have hpreg : p.1 ∈ Ioc 0 T := ⟨hptime, hp.1.2⟩
  obtain ⟨hχpos, hupos⟩ : 0 < χ p.1 p.2 ∧ 0 < u p.1 p.2 := by
    rcases mul_pos_iff.mp hppos with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge (hχ p.1 hp.1 p.2).1) h.1)
  have huD : D < u p.1 p.2 := by
    have hlow : D < χ p.1 p.2 * u p.1 p.2 := (le_max_left _ _).trans_lt hpbig
    have hh := mul_le_mul_of_nonneg_right (hχ p.1 hp.1 p.2).2 hupos.le
    simpa only [one_mul] using hlow.trans_le hh
  have hmax : IsMaxOn F (Icc 0 p.1 ×ˢ (univ : Set M)) p := by
    intro z hz
    have hzT : z.1 ∈ Icc 0 T := ⟨hz.1.1, hz.1.2.trans hp.1.2⟩
    by_cases hzK : z.2 ∈ K
    · exact hpmax ⟨hzT, hzK⟩
    · have hzF : F z = 0 := by simp only [F, hsupport z.1 hzT z.2 hzK, zero_mul]
      exact hzF.le.trans hppos.le
  obtain ⟨q, hqe, hqχ, hqt, hqs, hqg, hPq, hqgrad⟩ := hcut p.1 hpreg p.2 hχpos huD
  have hucont : ContinuousWithinAt (fun z : ℝ × M => u z.1 z.2)
      (Icc 0 p.1 ×ˢ (univ : Set M)) p := by
    apply (hu_cont p ⟨hp.1, mem_univ _⟩).mono
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans hp.1.2⟩, hz.2⟩
  have hunear : ∀ᶠ z in 𝓝[Icc 0 p.1 ×ˢ (univ : Set M)] p, 0 < u z.1 z.2 :=
    hucont.preimage_mem_nhdsWithin (Ioi_mem_nhds hupos)
  have hqmax : IsLocalMaxOn (fun z : ℝ × M => q z.1 z.2 * u z.1 z.2)
      (Icc 0 p.1 ×ˢ (univ : Set M)) p := by
    filter_upwards [hmax.isLocalMaxOn, hqχ, hunear] with z hz hqz huz
    rw [hqe]
    exact (mul_le_mul_of_nonneg_right hqz huz.le).trans hz
  have hc := cutoff_product_source_nonneg_at_max G X hptime
    BoundarylessManifold.isInteriorPoint q u hqt (hu_time p.1 hpreg p.2)
    hqs (Eventually.of_forall (hu_space p.1 hpreg)) hqg (hu_grad p.1 hpreg p.2)
    (hqe.symm ▸ hχpos.le) hqmax
  have hb := quadratic_cutoff_contact_bound hn hptime.le (hqe.symm ▸ hχpos)
    (hqe.symm ▸ (hχ p.1 hp.1 p.2).2) hupos hc (hPu p.1 hpreg p.2 huD) hPq hqgrad
  rw [hqe] at hb
  have htime : 8 * n * (1 + p.1 * δ + (2 + 2 * n) * p.1 * ε) ≤
      8 * n * (1 + T * δ + (2 + 2 * n) * T * ε) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hp.1.2 hδ
    have h₂ := mul_le_mul_of_nonneg_right hp.1.2
      (show 0 ≤ (2 + 2 * n) * ε by positivity)
    nlinarith only [h₁, h₂]
  exact (not_le_of_gt hpbig) (hb.trans (htime.trans (le_max_right _ _)))

end RicciFlow.Analysis.Parabolic
