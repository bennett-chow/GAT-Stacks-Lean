/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.LogarithmDerivative
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Abel
import HarmonicMaps.Geometry.Riemannian.HessianOperatorBounds
import HarmonicMaps.Geometry.VectorBundle.FixedFiber
import HarmonicMaps.Analysis.Calculus.ManifoldFiniteSum
import HarmonicMaps.Geometry.Connection.FiniteWeighted
import HarmonicMaps.Geometry.Riemannian.ExponentialSection
import HarmonicMaps.Geometry.Riemannian.WeightedHessianBounds

/-! # Derivative cancellation for the actual finite logarithm average

The literal exponential update and frozen-base sum are differentiated using
the same branch. Hessian errors give the original-metric bound; curvature
windows and recursive mass estimates are separate geometric applications.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_hessian_cancellation, V185.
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

/-- The actual finite logarithm average has the exact moving-endpoint
derivative balance. All differentiability and the inverse germ are derived;
the section and its exponential are the literal finite sum and exponential
in the statement, not independently supplied maps. -/
theorem finite_log_average_derivative_balance_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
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
    {q : M}
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q)
    (hP : ∀ i ∈ s, MDifferentiableAt I I (P i) q)
    (hpoint : ∀ i ∈ s, (q, P i q) ∈ Φ.target)
    (hinjP : ∀ i ∈ s,
      InjOn (framedExpMap g (P i q)) (Metric.ball (0 : E) R))
    (hlocP : ∀ i ∈ s, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (P i q)) (Metric.ball (0 : E) R)) :
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    let Hess : M → TangentSpace I q →L[ℝ] TangentSpace I q := fun p =>
      (LeviCivita (I := I) g) (fun x => gradFun g
        (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x) q
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source →
    InjOn (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    MDifferentiableAt I I.tangent (fun x => (⟨x, V x⟩ : TangentBundle I M)) q ∧
      MDifferentiableAt I I Q q ∧
      (∀ᶠ x in 𝓝 q,
        (⟨x, V x⟩ : TangentBundle I M) ∈ Φ.source ∧
        (x, Q x) ∈ Φ.target ∧ L x (Q x) = V x) ∧
      ∀ X : TangentSpace I q,
        mvfderiv I (L q) (Q q) (mfderiv I I Q q X) = Hess (Q q) X +
          ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
            φ i q • (-Hess (P i q) X +
              mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X))) := by
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Hess : M → TangentSpace I q →L[ℝ] TangentSpace I q := fun p =>
    (LeviCivita (I := I) g) (fun x => gradFun g
      (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x) q
  dsimp only
  intro hVsource hinjQ hlocQ
  have hsmooth : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hsections (i : ι) (hi : i ∈ s) : MDifferentiableAt I I.tangent
      (fun x => (⟨x, L x (P i x)⟩ : TangentBundle I M)) q := by
    have hpairdiff : MDifferentiableAt (I.prod I) I.tangent
        (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) (q, P i q) :=
      ((hsmooth (q, P i q) (hpoint i hi)).contMDiffAt
        (Φ.open_target.mem_nhds (hpoint i hi))).mdifferentiableAt (by simp)
    exact hpairdiff.comp q (mdifferentiableAt_id.prodMk (hP i hi))
  have hV : MDifferentiableAt I I.tangent
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) q :=
    MDifferentiableAt.sum_section fun i hi => (hφ i hi).smul_section (hsections i hi)
  obtain ⟨hQ, hnear⟩ := mdifferentiableAt_exp_section_and_log_eventuallyEq
    g (by simp) Φ hforward L htotal V hV hVsource
  have hQtgt : (q, Q q) ∈ Φ.target := (hnear.self_of_nhds).2.1
  refine ⟨hV, hQ, hnear, ?_⟩
  intro X
  have hcov : (LeviCivita (I := I) g) (fun x => L x (Q x)) q X =
      (LeviCivita (I := I) g) V q X :=
    congrArg (fun A : TangentSpace I q →L[ℝ] TangentSpace I q => A X)
      (covariantDerivative_log_exp_section g (by simp) Φ hforward L htotal
        V hV hVsource (LeviCivita (I := I) g))
  have hweighted := (LeviCivita (I := I) g).apply_finset_sum_smul
    s φ (fun i x => L x (P i x)) X hφ hsections
  have hsum : (LeviCivita (I := I) g) V q X =
      ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
        φ i q • (-Hess (P i q) X +
          mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X))) := by
    refine hweighted.trans ?_
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg
      (fun W : TangentSpace I q =>
        mvfderiv I (φ i) q X • L q (P i q) + φ i q • W)
      (covDeriv_log_comp_of_raw_normal_window
        g hR Φ hsource htarget hforward L htotal (P i)
        (hP i hi) (hinjP i hi) (hlocP i hi) (hpoint i hi) X)
  have hchainQ := covDeriv_log_comp_of_raw_normal_window
    g hR Φ hsource htarget hforward L htotal Q hQ hinjQ hlocQ hQtgt X
  have hbalance : -Hess (Q q) X +
      mvfderiv I (L q) (Q q) (mfderiv I I Q q X) =
      ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
        φ i q • (-Hess (P i q) X +
          mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X))) :=
    hchainQ.symm.trans (hcov.trans hsum)
  calc
    mvfderiv I (L q) (Q q) (mfderiv I I Q q X) =
        Hess (Q q) X + (-Hess (Q q) X +
          mvfderiv I (L q) (Q q) (mfderiv I I Q q X)) := by abel
    _ = Hess (Q q) X +
        ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
          φ i q • (-Hess (P i q) X +
            mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X))) :=
      congrArg (fun W : TangentSpace I q => Hess (Q q) X + W) hbalance

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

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

/-- Subtracting the derivative of the literal frozen-base logarithm sum from
the actual exponential-average balance leaves only the frozen-target Hessian
errors. Neither the frozen derivative nor this cancellation is a premise. -/
theorem finite_log_average_frozen_derivative_cancellation_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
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
    {q : M}
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q)
    (hP : ∀ i ∈ s, MDifferentiableAt I I (P i) q)
    (hpoint : ∀ i ∈ s, (q, P i q) ∈ Φ.target)
    (hinjP : ∀ i ∈ s,
      InjOn (framedExpMap g (P i q)) (Metric.ball (0 : E) R))
    (hlocP : ∀ i ∈ s, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (P i q)) (Metric.ball (0 : E) R)) :
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
    let θ : ℝ := ∑ i ∈ s, φ i q
    let Hess : M → TangentSpace I q →L[ℝ] TangentSpace I q := fun p =>
      (LeviCivita (I := I) g) (fun x => gradFun g
        (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x) q
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source →
    InjOn (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    MDifferentiableAt I I Q q ∧
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) F q ∧
      ∀ X : TangentSpace I q,
        mvfderiv I F q X =
          ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
            φ i q • mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X)) ∧
        mvfderiv I (L q) (Q q) (mfderiv I I Q q X) - mvfderiv I F q X -
            (1 - θ) • X =
          (Hess (Q q) X - X) - ∑ i ∈ s, φ i q • (Hess (P i q) X - X) := by
  let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
  dsimp only
  intro hVsource hinjQ hlocQ
  obtain ⟨_, hQ, _, hbalance⟩ :=
    finite_log_average_derivative_balance_of_raw_normal_window
      g hR Φ hsource htarget hforward L htotal s φ P hφ hP hpoint hinjP hlocP
      hVsource hinjQ hlocQ
  have hsmooth : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hfixed (i : ι) (hi : i ∈ s) :
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) (L q) (P i q) := by
    have hpair : MDifferentiableAt (I.prod I) I.tangent
        (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) (q, P i q) :=
      ((hsmooth (q, P i q) (hpoint i hi)).contMDiffAt
        (Φ.open_target.mem_nhds (hpoint i hi))).mdifferentiableAt (by simp)
    have hsliced : MDifferentiableAt I I.tangent
        (fun y => (⟨q, L q y⟩ : TangentBundle I M)) (P i q) :=
      hpair.comp (P i q) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    exact (Bundle.mdifferentiableAt_totalSpace_mk_iff
      (I := I) (J := I) (F := E) (V := TangentSpace I)).mp hsliced
  have hcomp (i : ι) (hi : i ∈ s) :
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) (fun x => L q (P i x)) q :=
    (hfixed i hi).comp q (hP i hi)
  have hterm (i : ι) (hi : i ∈ s) : MDifferentiableAt I 𝓘(ℝ, TangentSpace I q)
      (fun x => φ i x • L q (P i x)) q := (hφ i hi).smul (hcomp i hi)
  have hF : MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) F q := by
    have hfun : F = ∑ i ∈ s, (fun x => φ i x • L q (P i x)) := by
      funext x
      exact (Finset.sum_apply x s (fun i x => φ i x • L q (P i x))).symm
    rw [hfun]
    exact MDifferentiableAt.sum hterm
  have hDF (X : TangentSpace I q) :
      mvfderiv I F q X =
        ∑ i ∈ s, (mvfderiv I (φ i) q X • L q (P i q) +
          φ i q • mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X)) := by
    change mvfderiv I (fun x => ∑ i ∈ s, φ i x • L q (P i x)) q X = _
    rw [mvfderiv_fun_sum s (fun i x => φ i x • L q (P i x)) hterm, sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hsmul := congrArg (fun D : TangentSpace I q →L[ℝ] TangentSpace I q => D X)
      (mvfderiv_fun_smul (hφ i hi) (hcomp i hi))
    have hchain : mvfderiv I (fun x => L q (P i x)) q X =
        mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X) :=
      mvfderiv_comp_apply q (hfixed i hi) (hP i hi) X
    calc
      mvfderiv I (fun x => φ i x • L q (P i x)) q X =
          φ i q • mvfderiv I (fun x => L q (P i x)) q X +
            mvfderiv I (φ i) q X • L q (P i q) := by
        simpa only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply] using hsmul
      _ = mvfderiv I (φ i) q X • L q (P i q) +
          φ i q • mvfderiv I (L q) (P i q) (mfderiv I I (P i) q X) := by
        rw [hchain]
        exact add_comm _ _
  refine ⟨hQ, hF, ?_⟩
  intro X
  refine ⟨hDF X, ?_⟩
  rw [hbalance X, hDF X]
  simp only [smul_add, smul_neg, smul_sub, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sub_smul, one_smul]
  abel

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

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

/-- Bound the actual frozen-base derivative error using the original metric
and local quadratic Hessian bounds for the actual squared distances. -/
theorem norm_finite_log_average_frozen_error_le_of_hessian_bound
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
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
    {q : M}
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q)
    (hP : ∀ i ∈ s, MDifferentiableAt I I (P i) q)
    (hpoint : ∀ i ∈ s, (q, P i q) ∈ Φ.target)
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
    let f0 : M → ℝ := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g (Q q) x).toReal ^ 2
    let f : ι → M → ℝ := fun i x =>
      (1 / 2 : ℝ) * (riemannianEDistOf g (P i q) x).toReal ^ 2
    (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source →
    InjOn (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (Q q)) (Metric.ball (0 : E) R) →
    ContMDiffOn I 𝓘(ℝ) ∞ f0 U0 →
    (∀ i ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (Ui i)) →
    (∀ X : TangentSpace I q,
      |hessFun g f0 q X X - g.inner q X X| ≤ C * g.inner q X X) →
    (∀ i ∈ s, ∀ X : TangentSpace I q,
      |hessFun g (f i) q X X - g.inner q X X| ≤ C * g.inner q X X) →
    MDifferentiableAt I I Q q ∧
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) F q ∧
      ∀ X : TangentSpace I q,
        let Z := mvfderiv I (L q) (Q q) (mfderiv I I Q q X) -
          mvfderiv I F q X - (1 - ∑ i ∈ s, φ i q) • X
        Real.sqrt (g.inner q Z Z) ≤ (2 * C) * Real.sqrt (g.inner q X X) := by
  dsimp only
  intro hVsource hinjQ hlocQ hf0 hf hbound0 hbound
  obtain ⟨hQ, hF, hcancel⟩ :=
    finite_log_average_frozen_derivative_cancellation_of_raw_normal_window
      g hR Φ hsource htarget hforward L htotal s φ P hφ hP hpoint hinjP hlocP
      hVsource hinjQ hlocQ
  refine ⟨hQ, hF, ?_⟩
  intro X
  rw [(hcancel X).2]
  exact norm_covDeriv_grad_error_sub_sum_le_of_hessian_bound_sum_le_one
    g hU0 hf0 hq0 hC hbound0 s (fun i => φ i q)
    (fun i x => (1 / 2 : ℝ) * (riemannianEDistOf g (P i q) x).toReal ^ 2)
    Ui ha hsum hUi hf hqi hbound X

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
