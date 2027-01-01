/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.OnePointComparison
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Compact viscosity comparison with continuous endpoints
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem heatOperator_add_time_affine
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    {t a ε C : ℝ} {x : M}
    (hut : DifferentiableAt ℝ (fun r => u r x) t)
    (hus : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x) :
    heatOperator g (fun r y => u r y + ε * (r - a) + C) t x =
      heatOperator g u t x + ε := by
  have hd : HasDerivAt (fun r => u r x + ε * (r - a) + C)
      (deriv (fun r => u r x) t + ε) t := by
    simpa only [mul_one] using!
      (hut.hasDerivAt.add (((hasDerivAt_id t).sub_const a).const_mul ε)).add_const C
  have hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hus).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hgrad := (gradientFun_contMDiffAt_one (g t) hus).mdifferentiableAt (by norm_num)
  have hlap := laplacian_add_const (LeviCivita (g t)) (g t) (ε * (t - a) + C) hspace hgrad
  have he : (fun y => u t y + ε * (t - a) + C) =
      (fun y => (ε * (t - a) + C) + u t y) := by funext y; ring
  unfold heatOperator
  dsimp only
  rw [hd.deriv,he,hlap]
  ring

/-- A continuous viscosity subsolution lies below a classical supersolution.
Only interior derivatives of the supersolution are needed; both endpoints follow by continuity. -/
theorem compact_viscosity_heat_comparison [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {u v : ℝ → M → ℝ} {a b : ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hvisc : IsViscosityHeatSubsolutionOn g u a b)
    (hvt : ∀ r ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun q => v q x) r)
    (hvs : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (v r))
    (hsuper : ∀ r ∈ Ioo a b, ∀ x, 0 ≤ heatOperator g v r x)
    (hinit : ∀ x, u a x ≤ v a x) :
    ∀ r ∈ Icc a b, ∀ x, u r x ≤ v r x := by
  have hstrict (T : ℝ) (hT : T ∈ Ioo a b) (x₀ : M) (ε : ℝ) (hε : 0 < ε) :
      u T x₀ - v T x₀ ≤ ε * (T - a) := by
    by_contra hn
    have hpos : 0 < u T x₀ - v T x₀ - ε * (T - a) := by linarith
    let w : ℝ × M → ℝ := fun p => u p.1 p.2 - v p.1 p.2 - ε * (p.1-a)
    have hmono : Icc a T ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
      fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hT.2.le⟩,hp.2⟩
    have hw : ContinuousOn w (Icc a T ×ˢ univ) :=
      ((hu.mono hmono).sub (hv.mono hmono)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
    obtain ⟨p,hp,hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (show (Icc a T ×ˢ (univ : Set M)).Nonempty from
        ⟨(T, x₀),⟨⟨hT.1.le,le_rfl⟩,mem_univ _⟩⟩) hw
    have hmax₀ : w (T, x₀) ≤ w p := hmax ⟨⟨hT.1.le,le_rfl⟩,mem_univ _⟩
    have hpPos : 0 < w p := hpos.trans_le hmax₀
    have hpa : a < p.1 := by
      by_contra hn
      have he : p.1 = a := le_antisymm (le_of_not_gt hn) hp.1.1
      have hi := hinit p.2
      dsimp only [w] at hpPos
      rw [he] at hpPos
      linarith
    have hpt : p.1 ∈ Ioo a b := ⟨hpa,hp.1.2.trans_lt hT.2⟩
    let ψ : ℝ → M → ℝ := fun r x => v r x + ε * (r - a) + w p
    have hψt : DifferentiableAt ℝ (fun r => ψ r p.2) p.1 :=
      ((hvt p.1 hpt p.2).add
        (((differentiableAt_id).sub_const a).const_mul ε)).add_const (w p)
    have hψs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ψ p.1) p.2 :=
      ((hvs p.1 hpt).contMDiffAt.add contMDiffAt_const).add contMDiffAt_const
    have hcontact : ψ p.1 p.2 = u p.1 p.2 := by dsimp [ψ,w]; ring
    have hupper : ∀ᶠ q : ℝ × M in 𝓝[{q | q.1 ∈ Icc a p.1}] p,
        u q.1 q.2 ≤ ψ q.1 q.2 := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hh := hmax (show q ∈ Icc a T ×ˢ univ from
        ⟨⟨hq.1,hq.2.trans hp.1.2⟩,mem_univ _⟩)
      change w q ≤ w p at hh
      dsimp only [w] at hh
      dsimp only [ψ,w]
      linarith
    have hbound := hvisc p.1 ⟨hpt.1,hpt.2.le⟩ p.2 ψ hψt hψs hcontact hupper
    rw [show ψ = (fun r x => v r x + ε * (r - a) + w p) from rfl,
      heatOperator_add_time_affine g (hvt p.1 hpt p.2) (hvs p.1 hpt).contMDiffAt] at hbound
    linarith [hsuper p.1 hpt p.2]
  have hinterior (r : ℝ) (hr : r ∈ Ico a b) (x : M) : u r x ≤ v r x := by
    rcases hr.1.eq_or_lt with he|he
    · simpa only [← he] using hinit x
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have h := hstrict r ⟨he,hr.2⟩ x (δ/(r - a)) (div_pos hδ (sub_pos.mpr he))
      rw [div_mul_cancel₀ δ (sub_ne_zero.mpr he.ne')] at h
      linarith
  intro r hr x
  by_cases hab : a < b
  · have hu' : ContinuousOn (fun s => u s x) (Icc a b) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,mem_univ _⟩)
    have hv' : ContinuousOn (fun s => v s x) (Icc a b) :=
      hv.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,mem_univ _⟩)
    apply le_on_closure (fun s hs => hinterior s hs x)
      (by simpa only [closure_Ico hab.ne] using hu')
      (by simpa only [closure_Ico hab.ne] using hv')
    simpa only [closure_Ico hab.ne] using hr
  · have he : r = a := by linarith [hr.1,hr.2]
    simpa only [he] using hinit x
end DifferentialGeometry.Analysis.Parabolic
