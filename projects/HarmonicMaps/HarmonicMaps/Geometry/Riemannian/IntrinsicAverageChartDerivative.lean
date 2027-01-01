/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageDerivative
import HarmonicMaps.Geometry.Riemannian.LogarithmChartDerivative
import DifferentialGeometry.Geometry.Exponential.Smoothness.Framed
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
import DifferentialGeometry.Bundle.FiberBundleHausdorff


/-! # The actual intrinsic average in one retained normal chart

The same supplied chart retains both endpoint and output target memberships.
The literal weighted coordinate comparator and its subpartition derivative
are derived; the original-metric Hessian error gives the centerwise norm bound.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_chart_derivative, V187.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem retained_framed_chart_zero_derivative
    (g : SmoothRiemannianMetric I M) (q : M) {r : ℝ} (hr : 0 < r)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) r)
    (hΨ : EqOn Ψ (framedExpMap g q) Ψ.source) :
    Ψ 0 = q ∧ mfderiv 𝓘(ℝ, E) I Ψ 0 =
      (normalFrame g q).toContinuousLinearMap := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hzero : (0 : E) ∈ Ψ.source := by rw [hsrc]; simpa using hr
  have he : Ψ =ᶠ[𝓝 (0 : E)] framedExpMap g q := by
    filter_upwards [Ψ.open_source.mem_nhds hzero] with z hz
    exact hΨ hz
  refine ⟨(hΨ hzero).trans ?_, ?_⟩
  · simp only [framedExpMap_apply, map_zero, expMap_zero]
  · rw [he.mfderiv_eq, mfderiv_framedExpMap g q
      (by simpa only [map_zero] using zero_mem_expDomain g q)]
    ext w
    change (mfderiv 𝓘(ℝ, E) I
      (fun u : E => expMap g q (show TangentSpace I q from u))
      (show E from normalFrame g q (0 : E)))
        (show E from normalFrame g q w) = normalFrame g q w
    rw [show (show E from normalFrame g q (0 : E)) = 0 from map_zero _,
      mfderiv_expMap_at_zero]
    rfl

private theorem retained_chart_frozen_derivative_transport
    (g : SmoothRiemannianMetric I M) {U : Set M} {R r : ℝ}
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    {ι : Type*} (s : Finset ι) (φ : ι → M → ℝ) (P : ι → M → M)
    {q : M} (hq : q ∈ U) (hr : 0 < r) (hrR : r ≤ R)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) r)
    (hΨ : EqOn Ψ (framedExpMap g q) Ψ.source)
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q)
    (hP : ∀ i ∈ s, MDifferentiableAt I I (P i) q)
    (hPtgt : ∀ i ∈ s, P i q ∈ Ψ.target)
    (Q : M → M) (hQ : MDifferentiableAt I I Q q) (hQtgt : Q q ∈ Ψ.target)
    (hF : MDifferentiableAt I 𝓘(ℝ, TangentSpace I q)
      (fun x => ∑ i ∈ s, φ i x • L q (P i x)) q) :
    let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
    let θ : ℝ := ∑ i ∈ s, φ i q
    let σ : E → E := fun z => z + ∑ i ∈ s,
      φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
    DifferentiableAt ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 ∧
      DifferentiableAt ℝ σ 0 ∧
      ∀ w : E,
        normalFrame g q (fderiv ℝ σ 0 w) =
          mvfderiv I F q (normalFrame g q w) + (1 - θ) • normalFrame g q w ∧
        normalFrame g q (fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w) =
          mvfderiv I (L q) (Q q) (mfderiv I I Q q (normalFrame g q w)) := by
  classical
  let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
  let σ : E → E := fun z => z + ∑ i ∈ s,
    φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
  let ψ : E → ℝ := fun z => ∑ i ∈ s, φ i (Ψ z)
  let B : E → E := fun z => (normalFrame g q).symm (F (Ψ z))
  let σ' : E → E := fun z => (1 - ψ z) • z + B z
  dsimp only
  obtain ⟨hΨ0, hDΨ⟩ := retained_framed_chart_zero_derivative g q hr Ψ hsrc hΨ
  have hzero : (0 : E) ∈ Ψ.source := by rw [hsrc]; simpa using hr
  have hΨdiff : MDifferentiableAt 𝓘(ℝ, E) I Ψ 0 :=
    Ψ.mdifferentiableAt (by simp) hzero
  have hFΨ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I q)
      (fun z => F (Ψ z)) 0 := by
    exact MDifferentiableAt.comp_of_eq (x := (0 : E))
      (f := fun z => Ψ z) (g := F) hF hΨdiff hΨ0
  have hFΨd : DifferentiableAt ℝ (fun z => F (Ψ z)) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp hFΨ
  have hBd : DifferentiableAt ℝ B 0 :=
    (normalFrame g q).symm.toContinuousLinearMap.differentiableAt.comp 0 hFΨd
  have hψd : DifferentiableAt ℝ ψ 0 := by
    apply DifferentiableAt.fun_sum
    intro i hi
    exact mdifferentiableAt_iff_differentiableAt.mp
      (MDifferentiableAt.comp_of_eq (x := (0 : E)) (hφ i hi) hΨdiff hΨ0)
  have hrem : DifferentiableAt ℝ (fun z => 1 - ψ z) (0 : E) :=
    (differentiableAt_const (1 : ℝ)).sub hψd
  have hσ'd : DifferentiableAt ℝ σ' 0 :=
    (hrem.smul differentiableAt_id).add hBd
  have hnear : ∀ᶠ z in 𝓝 (0 : E), ∀ i ∈ s, P i (Ψ z) ∈ Ψ.target := by
    apply (eventually_all_finset s).mpr
    intro i hi
    have hc : ContinuousAt (fun z => P i (Ψ z)) 0 :=
      (MDifferentiableAt.comp_of_eq (x := (0 : E)) (hP i hi) hΨdiff hΨ0).continuousAt
    apply hc.preimage_mem_nhds
    simpa only [hΨ0] using Ψ.open_target.mem_nhds (hPtgt i hi)
  have heq : σ =ᶠ[𝓝 (0 : E)] σ' := by
    filter_upwards [hnear] with z hz
    have hFcoord : F (Ψ z) =
        normalFrame g q (∑ i ∈ s, φ i (Ψ z) • Ψ.symm (P i (Ψ z))) := by
      simp only [F, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun v : TangentSpace I q => φ i (Ψ z) • v)
        (log_eqOn_normalFrame_symm_of_raw_normal_window
          g q Φ hsource hforward L htotal hq Ψ hsrc hrR hΨ (hz i hi))
    change z + ∑ i ∈ s, φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z) =
      (1 - ∑ i ∈ s, φ i (Ψ z)) • z + (normalFrame g q).symm (F (Ψ z))
    rw [hFcoord, ContinuousLinearEquiv.symm_apply_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sub_smul, one_smul]
    abel
  have hσd : DifferentiableAt ℝ σ 0 := hσ'd.congr_of_eventuallyEq heq
  have hinv : MDifferentiableAt I 𝓘(ℝ, E) Ψ.symm (Q q) :=
    Ψ.symm.mdifferentiableAt (by simp) hQtgt
  have hIQ : MDifferentiableAt I 𝓘(ℝ, E) (fun x => Ψ.symm (Q x)) q :=
    hinv.comp q hQ
  have hcoord : DifferentiableAt ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp
      (MDifferentiableAt.comp_of_eq (x := (0 : E))
        (f := fun z => Ψ z) (g := fun x => Ψ.symm (Q x)) hIQ hΨdiff hΨ0)
  refine ⟨hcoord, hσd, ?_⟩
  intro w
  have hDF : fderiv ℝ (fun z => F (Ψ z)) 0 w =
      mvfderiv I F q (normalFrame g q w) := by
    have hc := mvfderiv_comp_apply_of_eq (x := (0 : E)) hF hΨdiff hΨ0 w
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (fun z => F (Ψ z)) 0 w =
      mvfderiv I F q (mfderiv 𝓘(ℝ, E) I Ψ 0 w) at hc
    rw [hDΨ] at hc
    change fderiv ℝ (fun z => F (Ψ z)) 0 w =
      mvfderiv I F q (normalFrame g q w) at hc
    exact hc
  have hDB : fderiv ℝ B 0 w =
      (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) := by
    have hc := (normalFrame g q).symm.toContinuousLinearMap.hasFDerivAt.comp 0
      hFΨd.hasFDerivAt
    have hh := congrArg (fun D : E →L[ℝ] E => D w) hc.fderiv
    change fderiv ℝ B 0 w = (normalFrame g q).symm
      (fderiv ℝ (fun z => F (Ψ z)) 0 w) at hh
    exact hh.trans (congrArg (normalFrame g q).symm hDF)
  have hDσ : fderiv ℝ σ 0 w =
      (1 - ∑ i ∈ s, φ i q) • w +
        (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) := by
    rw [heq.fderiv_eq]
    change fderiv ℝ (fun z => (1 - ψ z) • z + B z) 0 w = _
    have hd : HasFDerivAt (fun z : E => (1 - ψ z) • z + B z)
        (((1 - ψ 0) • ContinuousLinearMap.id ℝ E +
          (fderiv ℝ (fun z => 1 - ψ z) 0).smulRight (0 : E)) + fderiv ℝ B 0) 0 :=
      (hrem.hasFDerivAt.smul (hasFDerivAt_id (0 : E))).add hBd.hasFDerivAt
    have he := congrArg (fun D : E →L[ℝ] E => D w) hd.fderiv
    simpa only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,
      smul_zero, add_zero, hDB, ψ, hΨ0] using he
  have hDQ : fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w =
      mvfderiv I Ψ.symm (Q q) (mfderiv I I Q q (normalFrame g q w)) := by
    have hc := mvfderiv_comp_apply_of_eq (x := (0 : E)) hIQ hΨdiff hΨ0 w
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w =
      mvfderiv I (fun x => Ψ.symm (Q x)) q
        (mfderiv 𝓘(ℝ, E) I Ψ 0 w) at hc
    rw [hDΨ] at hc
    exact hc.trans (mvfderiv_comp_apply q hinv hQ (normalFrame g q w))
  refine ⟨?_, ?_⟩
  · rw [hDσ, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    exact add_comm _ _
  · rw [hDQ, mvfderiv_log_eq_normalFrame_comp_symm_of_raw_normal_window
      g q Φ hsource hforward L htotal hq Ψ hsrc hrR hΨ hQtgt]
    rfl

/-- In one actual retained framed chart, the derivative of the literal
exponential average differs from the literal Euclidean weighted update by
at most twice the common quadratic Hessian error. The comparator derivative
and both differentiability statements are derived, not supplied. -/
theorem norm_fderiv_finite_exp_average_chart_sub_weighted_update_le
    (g : SmoothRiemannianMetric I M) {U : Set M} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (htarget : Φ.target =
      {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    {ι : Type*} (s : Finset ι) (φ : ι → M → ℝ) (P : ι → M → M)
    {q : M} (hq : q ∈ U)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) r)
    (hΨ : EqOn Ψ (framedExpMap g q) Ψ.source)
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q)
    (hP : ∀ i ∈ s, MDifferentiableAt I I (P i) q)
    (hPtgt : ∀ i ∈ s, P i q ∈ Ψ.target)
    (hinjP : ∀ i ∈ s,
      InjOn (framedExpMap g (P i q)) (Metric.ball (0 : E) R))
    (hlocP : ∀ i ∈ s, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (P i q)) (Metric.ball (0 : E) R))
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∈ s, 0 ≤ φ i q) (hsum : ∑ i ∈ s, φ i q ≤ 1)
    (U0 : Set M) (Ui : ι → Set M) (hU0 : IsOpen U0)
    (hUi : ∀ i ∈ s, IsOpen (Ui i)) (hq0 : q ∈ U0) (hqi : ∀ i ∈ s, q ∈ Ui i) :
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
    let θ : ℝ := ∑ i ∈ s, φ i q
    let σ : E → E := fun z => z + ∑ i ∈ s,
      φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
    let f0 : M → ℝ := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g (Q q) x).toReal ^ 2
    let f : ι → M → ℝ := fun i x =>
      (1 / 2 : ℝ) * (riemannianEDistOf g (P i q) x).toReal ^ 2
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source →
    Q q ∈ Ψ.target →
    InjOn (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    ContMDiffOn I 𝓘(ℝ) ∞ f0 U0 →
    (∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (Ui i)) →
    (∀ X : TangentSpace I q,
      |hessFun g f0 q X X - g.inner q X X| ≤ C * g.inner q X X) →
    (∀ i ∈ s, ∀ X : TangentSpace I q,
      |hessFun g (f i) q X X - g.inner q X X| ≤ C * g.inner q X X) →
    DifferentiableAt ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 ∧
      DifferentiableAt ℝ σ 0 ∧
      (∀ w : E, fderiv ℝ σ 0 w =
        (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) + (1 - θ) • w) ∧
      ∀ w : E,
        ‖fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w‖ ≤
          (2 * C) * ‖w‖ := by
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
  let σ : E → E := fun z => z + ∑ i ∈ s,
    φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
  dsimp only
  intro hVsource hQtgt hinjQ hlocQ hf0 hf hbound0 hbound
  have hpoint (i : ι) (hi : i ∈ s) : (q, P i q) ∈ Φ.target := by
    have hz : Ψ.symm (P i q) ∈ Ψ.source := Ψ.map_target (hPtgt i hi)
    have hn : ‖Ψ.symm (P i q)‖ < r := by
      have hb : Ψ.symm (P i q) ∈ Metric.ball (0 : E) r := hsrc ▸ hz
      simpa only [Metric.mem_ball, dist_zero_right] using hb
    have hv : (⟨q, normalFrame g q (Ψ.symm (P i q))⟩ : TangentBundle I M) ∈
        Φ.source := by
      rw [hsource]
      exact ⟨hq, (normalFrame_sqrt g q _).trans_lt (hn.trans_le hrR)⟩
    have hend : expMap g q (normalFrame g q (Ψ.symm (P i q))) = P i q :=
      (hΨ hz).symm.trans (Ψ.right_inv (hPtgt i hi))
    have he : Φ (⟨q, normalFrame g q (Ψ.symm (P i q))⟩ : TangentBundle I M) =
        (q, P i q) := (hforward _ hv).trans (congrArg (fun y => (q, y)) hend)
    exact he ▸ Φ.map_source hv
  obtain ⟨hQ, hF, herror⟩ := norm_finite_log_average_frozen_error_le_of_hessian_bound
    g hR Φ hsource htarget hforward L htotal s φ P hφ hP hpoint hinjP hlocP
    hC ha hsum U0 Ui hU0 hUi hq0 hqi hVsource hinjQ hlocQ hf0 hf hbound0 hbound
  obtain ⟨hcoord, hσ, htransport⟩ := retained_chart_frozen_derivative_transport
    g Φ hsource hforward L htotal s φ P hq hr hrR Ψ hsrc hΨ
    hφ hP hPtgt Q hQ hQtgt hF
  refine ⟨hcoord, hσ, ?_, ?_⟩
  · intro w
    have he := congrArg (normalFrame g q).symm (htransport w).1
    simpa only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply] using he
  · intro w
    let D := fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w
    have he : normalFrame g q D =
        mvfderiv I (L q) (Q q) (mfderiv I I Q q (normalFrame g q w)) -
          mvfderiv I F q (normalFrame g q w) -
            (1 - ∑ i ∈ s, φ i q) • normalFrame g q w := by
      change normalFrame g q
        (fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w) = _
      rw [map_sub, (htransport w).2, (htransport w).1]
      abel
    have hb := herror (normalFrame g q w)
    dsimp only at hb
    rw [← he, normalFrame_sqrt, normalFrame_sqrt] at hb
    exact hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
