/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TwoPointComparison
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Topology.Order.Compact

/-! # Two-point compact comparison from genuine lower contact tests, with continuous endpoints. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

omit [CompactSpace M] in
theorem twoPointHeatOperator_sub_time_affine
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → M → ℝ}
    {t a ε C : ℝ} {x y : M}
    (hut : DifferentiableAt ℝ (fun r => u r x y) t)
    (hux : MDifferentiable I 𝓘(ℝ) (fun z => u t z y))
    (huy : MDifferentiable I 𝓘(ℝ) (fun z => u t x z)) :
    twoPointHeatOperator g (fun r z w => u r z w - ε * (r - a) - C) t x y =
      twoPointHeatOperator g u t x y - ε := by
  have hd : HasDerivAt (fun r => u r x y - ε * (r - a) - C)
      (deriv (fun r => u r x y) t - ε) t := by
    simpa only [mul_one] using!
      (hut.hasDerivAt.sub (((hasDerivAt_id t).sub_const a).const_mul ε)).sub_const C
  unfold twoPointHeatOperator
  rw [hd.deriv]
  have hx : MDifferentiable I 𝓘(ℝ) (fun z => u t z y - ε * (t-a)) :=
    hux.sub mdifferentiable_const
  have hy : MDifferentiable I 𝓘(ℝ) (fun z => u t x z - ε * (t-a)) :=
    huy.sub mdifferentiable_const
  rw [laplacian_sub_const _ _ C hx, laplacian_sub_const _ _ (ε * (t-a)) hux,
    laplacian_sub_const _ _ C hy, laplacian_sub_const _ _ (ε * (t-a)) huy]
  ring

/-- Compact comparison with a continuous two-point supersolution specified by
its genuine lower contact tests from past times. Both endpoints are continuous. -/
theorem compact_twoPoint_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {u v : ℝ → M → M → ℝ} {a b c : ℝ}
    (hu : ContinuousOn (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M × M => v p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hreg : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
      (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ))
    (hsub : ∀ r ∈ Ioo a b, ∀ x y, twoPointHeatOperator g u r x y ≤ c)
    (hsuper : ∀ r ∈ Ioo a b, ∀ x y ψ,
      ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
        (fun p : ℝ × M × M => ψ p.1 p.2.1 p.2.2) (r,x,y) →
      ψ r x y = v r x y →
      (∀ᶠ p : ℝ × M × M in 𝓝[{p | p.1 ≤ r}] (r,x,y),
        ψ p.1 p.2.1 p.2.2 ≤ v p.1 p.2.1 p.2.2) →
      c ≤ twoPointHeatOperator g ψ r x y)
    (hinit : ∀ x y, u a x y ≤ v a x y) :
    ∀ r ∈ Icc a b, ∀ x y, u r x y ≤ v r x y := by
  have hstrict (T : ℝ) (hT : T ∈ Ioo a b) (x₀ y₀ : M) (ε : ℝ) (hε : 0 < ε) :
      u T x₀ y₀ - v T x₀ y₀ ≤ ε * (T-a) := by
    by_contra hn
    have hpos : 0 < u T x₀ y₀ - v T x₀ y₀ - ε * (T-a) := by linarith
    let w : ℝ × M × M → ℝ := fun p => u p.1 p.2.1 p.2.2 -
      v p.1 p.2.1 p.2.2 - ε * (p.1-a)
    have hmono : Icc a T ×ˢ (univ : Set (M × M)) ⊆ Icc a b ×ˢ univ :=
      fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hT.2.le⟩,hp.2⟩
    have hw : ContinuousOn w (Icc a T ×ˢ univ) :=
      ((hu.mono hmono).sub (hv.mono hmono)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
    obtain ⟨p,hp,hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (show (Icc a T ×ˢ (univ : Set (M × M))).Nonempty from
        ⟨(T,x₀,y₀),⟨⟨hT.1.le,le_rfl⟩,mem_univ _⟩⟩) hw
    have hmax₀ : w (T,x₀,y₀) ≤ w p := hmax ⟨⟨hT.1.le,le_rfl⟩,mem_univ _⟩
    have hpPos : 0 < w p := hpos.trans_le hmax₀
    have hpa : a < p.1 := by
      by_contra hn
      have he : p.1 = a := le_antisymm (le_of_not_gt hn) hp.1.1
      have hi := hinit p.2.1 p.2.2
      dsimp only [w] at hpPos
      rw [he] at hpPos
      linarith
    have hpt : p.1 ∈ Ioo a b := ⟨hpa,hp.1.2.trans_lt hT.2⟩
    let ψ : ℝ → M → M → ℝ := fun r x y => u r x y - ε * (r - a) - w p
    have huAt := hreg.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show p ∈ Ioo a b ×ˢ univ from ⟨hpt,mem_univ _⟩))
    have hψ : ContMDiffAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
        (fun q : ℝ × M × M => ψ q.1 q.2.1 q.2.2) p :=
      (huAt.sub (contMDiffAt_const.mul (contMDiffAt_fst.sub contMDiffAt_const))).sub
        contMDiffAt_const
    have hcontact : ψ p.1 p.2.1 p.2.2 = v p.1 p.2.1 p.2.2 := by dsimp [ψ,w]; ring
    have hlower : ∀ᶠ q : ℝ × M × M in 𝓝[{q | q.1 ≤ p.1}] p,
        ψ q.1 q.2.1 q.2.2 ≤ v q.1 q.2.1 q.2.2 := by
      have hn : {q : ℝ × M × M | a < q.1} ∈ 𝓝 p :=
        continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpa)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q hq hqa
      have hh := hmax (show q ∈ Icc a T ×ˢ univ from
        ⟨⟨hqa.le,hq.trans hp.1.2⟩,mem_univ _⟩)
      change w q ≤ w p at hh
      dsimp only [w] at hh
      dsimp only [ψ,w]
      linarith
    have hbound := hsuper p.1 hpt p.2.1 p.2.2 ψ hψ hcontact hlower
    have hut : DifferentiableAt ℝ (fun r => u r p.2.1 p.2.2) p.1 :=
      (huAt.comp p.1 (contMDiffAt_id.prodMk
        (contMDiffAt_const.prodMk contMDiffAt_const))).contDiffAt.differentiableAt (by decide)
    have hus : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun q : M × M => u p.1 q.1 q.2) :=
      contMDiffOn_univ.mp (hreg.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun q _ => ⟨hpt,mem_univ q⟩))
    have hux : MDifferentiable I 𝓘(ℝ) (fun z => u p.1 z p.2.2) :=
      (hus.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by decide)
    have huy : MDifferentiable I 𝓘(ℝ) (fun z => u p.1 p.2.1 z) :=
      (hus.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by decide)
    rw [show ψ = (fun r x y => u r x y - ε * (r - a) - w p) from rfl,
      twoPointHeatOperator_sub_time_affine g hut hux huy] at hbound
    linarith [hsub p.1 hpt p.2.1 p.2.2]
  have hinterior (r : ℝ) (hr : r ∈ Ico a b) (x y : M) : u r x y ≤ v r x y := by
    rcases hr.1.eq_or_lt with he|he
    · simpa only [← he] using hinit x y
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have h := hstrict r ⟨he,hr.2⟩ x y (δ/(r - a)) (div_pos hδ (sub_pos.mpr he))
      rw [div_mul_cancel₀ δ (sub_ne_zero.mpr he.ne')] at h
      linarith
  intro r hr x y
  by_cases hab : a < b
  · have hu' : ContinuousOn (fun s => u s x y) (Icc a b) :=
      hu.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun s hs => ⟨hs,mem_univ _⟩)
    have hv' : ContinuousOn (fun s => v s x y) (Icc a b) :=
      hv.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun s hs => ⟨hs,mem_univ _⟩)
    apply le_on_closure (fun s hs => hinterior s hs x y)
      (by simpa only [closure_Ico hab.ne] using hu')
      (by simpa only [closure_Ico hab.ne] using hv')
    simpa only [closure_Ico hab.ne] using hr
  · have he : r = a := by linarith [hr.1,hr.2]
    simpa only [he] using hinit x y
end DifferentialGeometry.Analysis.Parabolic
