/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Framed
import DifferentialGeometry.Bundle.PartialMfderiv.Composition

/-! # The fixed-base logarithm in a retained normal chart

The chart may have smaller radius than the raw branch. The same logarithm
agrees on the entire target; its fixed-fiber derivative follows.
Source: Chow--Jiang--Naber, Chapter4, fixed_log_chart_derivative, V185.
-/
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On the entire supplied normal-chart target, the same raw logarithm is the
normal frame applied to that chart's actual inverse. -/
theorem log_eqOn_normalFrame_symm_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) (q : M) {U : Set M} {R r : ℝ}
    (ΦD : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hDsource : ΦD.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hDforward : ∀ v ∈ ΦD.source,
      ΦD v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ ΦD.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = ΦD.symm b)
    (hq : q ∈ U)
    (Φq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φq.source = Metric.ball (0 : E) r) (hrR : r ≤ R)
    (hΦq : EqOn Φq (framedExpMap g q) Φq.source) :
    EqOn (L q) (fun y => normalFrame g q (Φq.symm y)) Φq.target := by
  intro y hy
  have hz : Φq.symm y ∈ Φq.source := Φq.map_target hy
  have hn : ‖Φq.symm y‖ < r := by
    have hb : Φq.symm y ∈ Metric.ball (0 : E) r := hsrc ▸ hz
    simpa only [Metric.mem_ball, dist_zero_right] using hb
  have hv : (⟨q, normalFrame g q (Φq.symm y)⟩ : TangentBundle I M) ∈
      ΦD.source := by
    rw [hDsource]
    refine ⟨hq, ?_⟩
    rw [normalFrame_sqrt]
    exact hn.trans_le hrR
  have hend : expMap g q (normalFrame g q (Φq.symm y)) = y :=
    (hΦq hz).symm.trans (Φq.right_inv hy)
  have hf : ΦD (⟨q, normalFrame g q (Φq.symm y)⟩ : TangentBundle I M) =
      (q, y) := (hDforward _ hv).trans (congrArg (fun z => (q, z)) hend)
  have ht : (q, y) ∈ ΦD.target := hf ▸ ΦD.map_source hv
  apply TotalSpace.mk_injective (F := E) q
  calc
    (⟨q, L q y⟩ : TangentBundle I M) = ΦD.symm (q, y) := htotal _ ht
    _ = ΦD.symm (ΦD (⟨q, normalFrame g q (Φq.symm y)⟩ : TangentBundle I M)) :=
      congrArg ΦD.symm hf.symm
    _ = (⟨q, normalFrame g q (Φq.symm y)⟩ : TangentBundle I M) := ΦD.left_inv hv

/-- The comparison is a neighborhood identity at every point of the target,
so it can be used for local differentiation without any global equality. -/
theorem log_eventuallyEq_normalFrame_symm_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) (q : M) {U : Set M} {R r : ℝ}
    (ΦD : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hDsource : ΦD.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hDforward : ∀ v ∈ ΦD.source,
      ΦD v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ ΦD.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = ΦD.symm b)
    (hq : q ∈ U)
    (Φq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φq.source = Metric.ball (0 : E) r) (hrR : r ≤ R)
    (hΦq : EqOn Φq (framedExpMap g q) Φq.source)
    {y : M} (hy : y ∈ Φq.target) :
    (L q) =ᶠ[𝓝 y] (fun z => normalFrame g q (Φq.symm z)) := by
  filter_upwards [Φq.open_target.mem_nhds hy] with z hz
  exact log_eqOn_normalFrame_symm_of_raw_normal_window
    g q ΦD hDsource hDforward L htotal hq Φq hsrc hrR hΦq hz

/-- The fixed-base derivative of the actual logarithm is the derivative of
the retained chart inverse followed by the same frozen normal frame. -/
theorem mvfderiv_log_eq_normalFrame_comp_symm_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) (q : M) {U : Set M} {R r : ℝ}
    (ΦD : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hDsource : ΦD.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hDforward : ∀ v ∈ ΦD.source,
      ΦD v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ ΦD.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = ΦD.symm b)
    (hq : q ∈ U)
    (Φq : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φq.source = Metric.ball (0 : E) r) (hrR : r ≤ R)
    (hΦq : EqOn Φq (framedExpMap g q) Φq.source)
    {y : M} (hy : y ∈ Φq.target) :
    mvfderiv I (L q) y =
      (normalFrame g q).toContinuousLinearMap.comp (mvfderiv I Φq.symm y) := by
  have he := log_eventuallyEq_normalFrame_symm_of_raw_normal_window
    g q ΦD hDsource hDforward L htotal hq Φq hsrc hrR hΦq hy
  have hderiv : mvfderiv I (L q) y =
      mvfderiv I (fun z => normalFrame g q (Φq.symm z)) y := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
    rfl
  have hinv : MDifferentiableAt I 𝓘(ℝ, E) Φq.symm y :=
    ((Φq.symm.contMDiffOn y hy).contMDiffAt
      (Φq.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := (mdifferentiableAt_const
    (c := (normalFrame g q).toContinuousLinearMap)).mvfderiv_clm_apply hinv
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at hc
  exact hderiv.trans hc

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
