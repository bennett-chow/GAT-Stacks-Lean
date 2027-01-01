/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ExponentialAverage
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageDerivative
import HarmonicMaps.Geometry.Riemannian.UniformLogarithm
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

import HarmonicMaps.Geometry.Riemannian.ShortEndpointHessian

/-! # The physical-scale error of the same intrinsic logarithm average

Original curvature and injectivity bounds imply all geometric premises of
the actual average derivative estimate, with error 2 K squared ell squared.
The common branch is chosen before maps and weights. Original-metric
displacement and genuine exponential-domain membership are retained.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_physical_error, V186.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The original geometric hypotheses bound the frozen derivative error of
the SAME actual logarithm average by the physical endpoint scale. Every
domain, smooth-potential and Hessian premise of the analytic estimate is
derived. The raw branch is supplied before all maps and weights. -/
theorem norm_finite_log_average_frozen_error_le_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {b | b.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g b.1 b.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source,
        Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ b ∈ Φ.target,
        (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) →
      ∀ {α : Type*} (s : Finset α) (φ : α → M → ℝ) (P : α → M → M)
        (q : M), q ∈ riemannianBallOf g p 1 →
        ∀ ell : ℝ, 0 ≤ ell → ell ≤ ρ →
        (∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q) →
        (∀ i ∈ s, MDifferentiableAt I I (P i) q) →
        (∀ i ∈ s, 0 ≤ φ i q) → (∑ i ∈ s, φ i q ≤ 1) →
        (∀ i ∈ s, riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) →
        let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
        let Q : M → M := fun x => expMap (I := I) g x (V x)
        let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
        (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source ∧ V q ∈ expDomain g q ∧
          (q, Q q) ∈ Φ.target ∧ L q (Q q) = V q ∧
          riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
          MDifferentiableAt I I Q q ∧
          MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) F q ∧
          ∀ X : TangentSpace I q,
            let Z := mvfderiv I (L q) (Q q) (mfderiv I I Q q X) -
              mvfderiv I F q X - (1 - ∑ i ∈ s, φ i q) • X
            Real.sqrt (g.inner q Z Z) ≤
              (2 * K ^ 2 * ell ^ 2) * Real.sqrt (g.inner q X X) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal α s φ P q hq ell hell hellρ
    hφ hP ha hsum hdist
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  obtain ⟨hρ, _, hgeometry⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_uniform_ball g p hK hι hinj hsec
  have h4ρ : 0 < 4 * ρ := by positivity
  have hell4ρ : ell < 4 * ρ := by linarith
  obtain ⟨hqU, _, _, _, _, _, _, hinjq, hlocq, _⟩ :=
    hgeometry q hq q 0 le_rfl hρ.le (by simp only [riemannianEDistOf_self,
      ENNReal.ofReal_zero, le_refl])
  obtain ⟨Φq, hqsource, hqtarget, hqforward, _⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g q h4ρ hinjq hlocq
  have hqeq : EqOn Φq (framedExpMap g q) Φq.source :=
    fun z _ => congrFun hqforward z
  have hPball (i : α) (hi : i ∈ s) :
      P i q ∈ riemannianBallOf g q (4 * ρ) :=
    (hdist i hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff h4ρ).mpr hell4ρ)
  have hPtarget (i : α) (hi : i ∈ s) : P i q ∈ Φq.target := by
    rw [hqtarget]
    exact hPball i hi
  have hpoint (i : α) (hi : i ∈ s) : (q, P i q) ∈ Φ.target := by
    rw [htarget]
    exact ⟨hqU, hPball i hi⟩
  obtain ⟨_, hbar, _, hVframe, hVdom, _, _, _, hDQtgt, hLQ, hdQ, _⟩ :=
    finite_weighted_log_average_in_framed_chart
      g q Φ hsource hforward L htotal hqU Φq hqsource hqeq
      hell hell4ρ s (fun i => φ i q) (fun i => P i q) ha hsum hPtarget hdist
  have hVsource : (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source := by
    rw [hsource]
    refine ⟨hqU, ?_⟩
    change Real.sqrt
      (g.inner q (∑ i ∈ s, φ i q • L q (P i q))
        (∑ i ∈ s, φ i q • L q (P i q))) < 4 * ρ
    rw [hVframe, normalFrame_sqrt]
    exact hbar.trans_lt hell4ρ
  have hPi (i : α) (hi : i ∈ s) := hgeometry q hq (P i q) ell hell hellρ (hdist i hi)
  obtain ⟨_, _, _, hqQ, hUQ, _, _, hinjQ, hlocQ, hfQ, hbQ⟩ :=
    hgeometry q hq (Q q) ell hell hellρ hdQ
  have hinjP (i : α) (hi : i ∈ s) :
      InjOn (framedExpMap g (P i q)) (Metric.ball (0 : E) (4 * ρ)) := by
    obtain ⟨_, _, _, _, _, _, _, h, _, _⟩ := hPi i hi
    exact h
  have hlocP (i : α) (hi : i ∈ s) : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (P i q)) (Metric.ball (0 : E) (4 * ρ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hPi i hi
    exact h
  have hUi (i : α) (hi : i ∈ s) :
      IsOpen (riemannianBallOf g (P i q) (2 * ρ)) := by
    obtain ⟨_, _, _, _, h, _⟩ := hPi i hi
    exact h
  have hqi (i : α) (hi : i ∈ s) :
      q ∈ riemannianBallOf g (P i q) (2 * ρ) := by
    obtain ⟨_, _, _, h, _⟩ := hPi i hi
    exact h
  have hfi (i : α) (hi : i ∈ s) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => (1 / 2 : ℝ) * (riemannianEDistOf g (P i q) x).toReal ^ 2)
      (riemannianBallOf g (P i q) (2 * ρ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hPi i hi
    exact h
  have hbi (i : α) (hi : i ∈ s) (X : TangentSpace I q) :
      |hessFun g (fun x => (1 / 2 : ℝ) * (riemannianEDistOf g (P i q) x).toReal ^ 2)
        q X X - g.inner q X X| ≤ K ^ 2 * ell ^ 2 * g.inner q X X := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hPi i hi
    exact h X
  have herror := norm_finite_log_average_frozen_error_le_of_hessian_bound
    g h4ρ Φ hsource htarget hforward L htotal s φ P hφ hP hpoint hinjP hlocP
    (C := K ^ 2 * ell ^ 2) (by positivity) ha hsum
    (riemannianBallOf g (Q q) (2 * ρ)) (fun i => riemannianBallOf g (P i q) (2 * ρ))
    hUQ hUi hqQ hqi hVsource hinjQ hlocQ hfQ hfi hbQ hbi
  refine ⟨hVsource, hVdom, hDQtgt, hLQ, hdQ, herror.1, herror.2.1, ?_⟩
  intro X
  simpa only [mul_assoc] using herror.2.2 X

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
