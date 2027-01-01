/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.FirstContact
import DifferentialGeometry.Analysis.Parabolic.Operator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Heat comparison with compact distance cutoffs

A compactly supported cutoff turns a bounded-above heat subsolution into a
quantitatively controlled product. Only local lower supports of the cutoff are
needed, allowing applications to distance functions at their cut loci.

The parabolic operator, gradients and local supports use the same evolving metric
and connection family. Time differentiation is from within the interval ending
at the contact time. No derivative at the initial slice is required.
-/

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [VectorBundle ℝ E (TangentSpace I : M → Type _)]

private theorem cutoff_error_at_positive_max
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (q u : ℝ → M → ℝ) {B δ ε c : ℝ}
    (hqt : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hqs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hqg : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (q t) y) x)
    (hug : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hqpos : 0 < q t x) (hupos : 0 < u t x) (huB : u t x ≤ B)
    (herror : 0 ≤ δ + 2 * ε)
    (hPu : parabolicOperatorWithDrift (I := I) G t X u t x ≤ 0)
    (hPq : parabolicOperatorWithDrift (I := I) G t X q t x ≤ δ)
    (hgrad : (G.metric t).inner x (gradientAt (I := I) G t (q t) x)
      (gradientAt (I := I) G t (q t) x) ≤ ε * q t x)
    (hmax : IsLocalMaxOn (fun p : ℝ × M => q p.1 p.2 * u p.1 p.2 - c * p.1)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x)) :
    c ≤ B * (δ + 2 * ε) := by
  let F : ℝ → M → ℝ := fun s y => q s y * u s y
  have hFs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y := by
    filter_upwards [hqs, hus] with y hqy huy
    exact hqy.mul huy
  have hFg := mdifferentiableAt_gradientFun_mul (G.metric t) hqs hus hqg hug
  have hneggrad : MDiffAt (T% fun y =>
      gradientFun (I := I) (G.metric t) (fun z => 0 + c * t - F t z) y) x := by
    refine (mdifferentiableAt_neg_section hFg).congr_of_eventuallyEq ?_
    filter_upwards [hFs] with y hy
    apply congrArg (fun v => (⟨y, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    simp only [gradientFun_sub (G.metric t) mdifferentiableAt_const hy,
      gradientFun_const, zero_sub, Pi.neg_apply]
    rfl
  have hmin : IsLocalMinOn (fun p : ℝ × M => 0 + c * p.1 - F p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x) := by
    filter_upwards [hmax] with p hp
    dsimp only [F]
    linarith only [hp]
  have hψs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z => 0 + c * t - F t z) y := by
    filter_upwards [hFs] with y hy
    exact mdifferentiableAt_const.sub hy
  have hminP := derivWithin_sub_heatOperatorWithDrift_nonpos_at_spacetime_min
    (I := I) G X (psi := fun s y => 0 + c * s - F s y) ht hmin hx
    hψs.self_of_nhds hψs hneggrad
  change parabolicOperatorWithDrift (I := I) G t X
    (fun s y => 0 + c * s - F s y) t x ≤ 0 at hminP
  rw [parabolic_affine_sub_nhds t X F 0 c t x
    ((uniqueDiffOn_Icc ht) t ⟨ht.le, le_rfl⟩) (hqt.mul hut) hFs hFg] at hminP
  have hspace : IsLocalMax (F t) x := by
    have hm := hmax.comp_continuousOn
      (s := Set.univ) (g := fun y : M => (t, y))
      (by intro y hy; exact ⟨⟨ht.le, le_rfl⟩, hy⟩)
      (continuous_const.prodMk continuous_id).continuousOn (Set.mem_univ x)
    rw [isLocalMaxOn_univ_iff] at hm
    filter_upwards [hm] with y hy
    dsimp only [Function.comp_def] at hy
    exact (sub_le_sub_iff_right (c * t)).mp hy
  have hzero := gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (G.metric t) hspace.neg hx hFs.self_of_nhds.neg
  change gradientFun (G.metric t) (-(F t)) x = 0 at hzero
  rw [gradientFun_neg (G.metric t) hFs.self_of_nhds, neg_eq_zero] at hzero
  change gradientFun (G.metric t) (fun y => q t y * u t y) x = 0 at hzero
  rw [gradientFun_mul (G.metric t) hqs.self_of_nhds hus.self_of_nhds] at hzero
  have hcross := congrArg (fun v =>
    (G.metric t).inner x (gradientFun (G.metric t) (q t) x) v) hzero
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hcross
  have hprod := parabolic_mul_nhds (G := G) t X q u t x hqt hut hqs hus hqg hug
  change parabolicOperatorWithDrift (I := I) G t X F t x = _ at hprod
  have hPu' := mul_le_mul_of_nonneg_left hPu (sq_nonneg (q t x))
  have hPq' := mul_le_mul_of_nonneg_left hPq (mul_nonneg hqpos.le hupos.le)
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 2 * u t x by positivity)
  have hbound : parabolicOperatorWithDrift (I := I) G t X F t x ≤
      u t x * (δ + 2 * ε) := by
    apply (mul_le_mul_iff_right₀ hqpos).mp
    dsimp only [gradientAt] at hgrad' hprod
    linear_combination hPu' + hPq' + hgrad' + q t x * hprod - 2 * hcross
  exact (sub_nonpos.mp hminP).trans (hbound.trans
    (mul_le_mul_of_nonneg_right huB herror))


/-- A bounded-above heat subsolution has a quantitative upper bound after multiplication
by a compactly supported cutoff. The cutoff need only admit differentiable lower supports
at positive contacts; its parabolic error is `δ` and its squared-gradient ratio is `ε`.
The initial condition is imposed only on the product `χ * u`. All derivatives and bounds
refer to the same metric and connection family. -/
theorem cutoff_subsolution_le_of_positive
    [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {T B δ ε : ℝ} (hB : 0 ≤ B) (herror : 0 ≤ δ + 2 * ε)
    (χ u : ℝ → M → ℝ)
    (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2 * u p.1 p.2)
      (Icc 0 T ×ˢ K))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hu_time : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hu_grad : ∀ t ∈ Ioc 0 T, ∀ x,
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, 0 < u t x →
      parabolicOperatorWithDrift (I := I) G t X u t x ≤ 0)
    (huB : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B)
    (hinit : ∀ x, χ 0 x * u 0 x ≤ 0)
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → 0 < u t x →
      ∃ q : ℝ → M → ℝ,
        q t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), q p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
        MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (q t) y) x ∧
        parabolicOperatorWithDrift (I := I) G t X q t x ≤ δ ∧
        (G.metric t).inner x (gradientAt (I := I) G t (q t) x)
          (gradientAt (I := I) G t (q t) x) ≤ ε * q t x) :
    ∀ t ∈ Icc 0 T, ∀ x, χ t x * u t x ≤ B * (δ + 2 * ε) * t := by
  classical
  have hstrict : ∀ c : ℝ, B * (δ + 2 * ε) < c →
      ∀ t ∈ Icc 0 T, ∀ x, χ t x * u t x ≤ c * t := by
    intro c hc t ht x
    have hcpos : 0 < c := (mul_nonneg hB herror).trans_lt hc
    let F : ℝ × M → ℝ := fun p => χ p.1 p.2 * u p.1 p.2 - c * p.1
    by_contra hnot
    have hbad : 0 < F (t, x) := sub_pos.mpr (lt_of_not_ge hnot)
    have hxK : x ∈ K := by
      by_contra hx
      have hzero := hsupport t ht x hx
      have hnonpos : F (t, x) ≤ 0 := by
        dsimp only [F]
        rw [hzero, zero_mul, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hcpos.le ht.1)
      exact not_lt_of_ge hnonpos hbad
    have hFc : ContinuousOn F (Icc 0 T ×ˢ K) :=
      hcont.sub (continuous_const.mul continuous_fst).continuousOn
    obtain ⟨p, hp, hpmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
      (show (Icc 0 T ×ˢ K).Nonempty from ⟨(t, x), ht, hxK⟩) hFc
    have hppos : 0 < F p := hbad.trans_le (hpmax ⟨ht, hxK⟩)
    have hptime : 0 < p.1 := by
      have hpne : p.1 ≠ 0 := by
        intro heq
        have hi := hinit p.2
        simp only [F, heq, mul_zero, sub_zero] at hppos
        exact not_lt_of_ge hi hppos
      exact lt_of_le_of_ne hp.1.1 (Ne.symm hpne)
    have hpreg : p.1 ∈ Ioc 0 T := ⟨hptime, hp.1.2⟩
    have hpwu : 0 < χ p.1 p.2 * u p.1 p.2 := by
      exact hppos.trans_le (sub_le_self _ (mul_nonneg hcpos.le hp.1.1))
    obtain ⟨hχpos, hupos⟩ : 0 < χ p.1 p.2 ∧ 0 < u p.1 p.2 := by
      rcases mul_pos_iff.mp hpwu with h | h
      · exact h
      · exact False.elim ((not_lt_of_ge (hχ p.1 hp.1 p.2)) h.1)
    have hmax : IsMaxOn F (Icc 0 p.1 ×ˢ (Set.univ : Set M)) p := by
      intro z hz
      have hzT : z.1 ∈ Icc 0 T := ⟨hz.1.1, hz.1.2.trans hp.1.2⟩
      by_cases hzK : z.2 ∈ K
      · exact hpmax ⟨hzT, hzK⟩
      · have hzF : F z ≤ 0 := by
          dsimp only [F]
          rw [hsupport z.1 hzT z.2 hzK, zero_mul, zero_sub]
          exact neg_nonpos.mpr (mul_nonneg hcpos.le hzT.1)
        exact hzF.trans hppos.le
    obtain ⟨q, hqe, hqχ, hqt, hqs, hqg, hPq, hqgrad⟩ := hcut p.1 hpreg p.2 hχpos hupos
    have hucont : ContinuousWithinAt (fun z : ℝ × M => u z.1 z.2)
        (Icc 0 p.1 ×ˢ (Set.univ : Set M)) p := by
      apply (hu_cont p ⟨hp.1, mem_univ _⟩).mono
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hp.1.2⟩, hz.2⟩
    have hunear : ∀ᶠ z in 𝓝[Icc 0 p.1 ×ˢ (Set.univ : Set M)] p, 0 < u z.1 z.2 :=
      hucont.preimage_mem_nhdsWithin (Ioi_mem_nhds hupos)
    have hqmax : IsLocalMaxOn (fun z : ℝ × M => q z.1 z.2 * u z.1 z.2 - c * z.1)
        (Icc 0 p.1 ×ˢ (Set.univ : Set M)) p := by
      filter_upwards [hmax.isLocalMaxOn, hqχ, hunear] with z hz hqz huz
      rw [hqe]
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hqz huz.le) _).trans hz
    have hbound := cutoff_error_at_positive_max G X hptime
      BoundarylessManifold.isInteriorPoint q u hqt (hu_time p.1 hpreg p.2)
      hqs (Eventually.of_forall (hu_space p.1 hpreg)) hqg (hu_grad p.1 hpreg p.2)
      (hqe.symm ▸ hχpos) hupos (huB p.1 hp.1 p.2) herror
      (hPu p.1 hpreg p.2 hupos) hPq hqgrad hqmax
    exact (not_le_of_gt hc) hbound
  intro t ht x
  apply le_of_forall_pos_le_add
  intro ρ hρ
  have ht1 : 0 < t + 1 := by linarith only [ht.1]
  have hη : 0 < ρ / (t + 1) := div_pos hρ ht1
  have h := hstrict (B * (δ + 2 * ε) + ρ / (t + 1)) (by linarith only [hη]) t ht x
  have hηt : ρ / (t + 1) * t ≤ ρ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ht1).2
    nlinarith only [hρ]
  nlinarith only [h, hηt]

/-- The global-subsolution specialization of positive-set cutoff comparison. -/
theorem cutoff_subsolution_le
    [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {T B δ ε : ℝ} (hB : 0 ≤ B) (herror : 0 ≤ δ + 2 * ε)
    (χ u : ℝ → M → ℝ)
    (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2 * u p.1 p.2)
      (Icc 0 T ×ˢ K))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hu_time : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hu_grad : ∀ t ∈ Ioc 0 T, ∀ x,
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x,
      parabolicOperatorWithDrift (I := I) G t X u t x ≤ 0)
    (huB : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B)
    (hinit : ∀ x, χ 0 x * u 0 x ≤ 0)
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → 0 < u t x →
      ∃ q : ℝ → M → ℝ,
        q t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), q p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
        MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (q t) y) x ∧
        parabolicOperatorWithDrift (I := I) G t X q t x ≤ δ ∧
        (G.metric t).inner x (gradientAt (I := I) G t (q t) x)
          (gradientAt (I := I) G t (q t) x) ≤ ε * q t x) :
    ∀ t ∈ Icc 0 T, ∀ x, χ t x * u t x ≤ B * (δ + 2 * ε) * t := by
  exact cutoff_subsolution_le_of_positive G X hB herror χ u K hK hχ hsupport hcont
    hu_cont hu_time hu_space hu_grad (fun t ht x _ => hPu t ht x) huB hinit hcut

end RicciFlow.Analysis.Parabolic
