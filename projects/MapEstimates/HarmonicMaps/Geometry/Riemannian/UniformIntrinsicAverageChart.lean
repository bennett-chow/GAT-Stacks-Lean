/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformIntrinsicAverage
import HarmonicMaps.Geometry.Riemannian.ShortEndpointHessian

import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageChartDerivative

/-! # The physical-scale chart derivative of the actual intrinsic average

Original curvature and injectivity bounds imply all source, target and
Hessian premises for the SAME actual update and supplied normal chart.
The error is 2 K squared ell squared at the chart center. The comparison
is component local; fixed-patch and mass work is separate.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_chart_error, V187.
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

/-- The original uniform geometric bounds yield the physical-scale
coordinate derivative error in the same supplied normal chart. All average
domain and chart-target conditions and all analytic Hessian premises are
derived from the endpoint distances and the nonnegative subpartition. -/
theorem norm_fderiv_finite_exp_average_chart_sub_weighted_update_le_on_uniform_ball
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
      ∀ (q : M), q ∈ riemannianBallOf g p 1 → ∀ (r : ℝ), r ≤ 4 * ρ →
        ∀ (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞),
          Ψ.source = Metric.ball (0 : E) r →
          Ψ.target = riemannianBallOf g q r →
          EqOn Ψ (framedExpMap g q) Ψ.source →
          ∀ {α : Type*} (s : Finset α) (φ : α → M → ℝ) (P : α → M → M)
            (ell : ℝ), 0 ≤ ell → ell ≤ ρ → ell < r →
            (∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q) →
            (∀ i ∈ s, MDifferentiableAt I I (P i) q) →
            (∀ i ∈ s, 0 ≤ φ i q) → (∑ i ∈ s, φ i q ≤ 1) →
            (∀ i ∈ s, riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) →
            let V : (x : M) → TangentSpace I x :=
              fun x => ∑ i ∈ s, φ i x • L x (P i x)
            let Q : M → M := fun x => expMap (I := I) g x (V x)
            let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
            let θ : ℝ := ∑ i ∈ s, φ i q
            let σ : E → E := fun z => z + ∑ i ∈ s,
              φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
            (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source ∧ V q ∈ expDomain g q ∧
              (q, Q q) ∈ Φ.target ∧ L q (Q q) = V q ∧
              riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
              (∀ i ∈ s, P i q ∈ Ψ.target) ∧ Q q ∈ Ψ.target ∧
              DifferentiableAt ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 ∧
              DifferentiableAt ℝ σ 0 ∧
              (∀ w : E, fderiv ℝ σ 0 w =
                (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) +
                  (1 - θ) • w) ∧
              ∀ w : E,
                ‖fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w‖ ≤
                  (2 * K ^ 2 * ell ^ 2) * ‖w‖ := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal q hq r hr4 Ψ hsrc htgt hΨ
    α s φ P ell hell hellρ hellr hφ hP ha hsum hdist
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  obtain ⟨hVsource, hVdom, hDQtgt, hLQ, hdQ, _⟩ :=
    norm_finite_log_average_frozen_error_le_on_uniform_ball
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      s φ P q hq ell hell hellρ hφ hP ha hsum hdist
  obtain ⟨hρ, _, hgeometry⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_uniform_ball g p hK hι hinj hsec
  have h4ρ : 0 < 4 * ρ := by positivity
  have hr : 0 < r := hell.trans_lt hellr
  have hqU : q ∈ riemannianBallOf g p (3 / 2) :=
    hq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 3 / 2))
  have hPtgt (i : α) (hi : i ∈ s) : P i q ∈ Ψ.target := by
    rw [htgt]
    exact (hdist i hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hellr)
  have hQtgt : Q q ∈ Ψ.target := by
    rw [htgt]
    exact hdQ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hellr)
  have hPi (i : α) (hi : i ∈ s) :=
    hgeometry q hq (P i q) ell hell hellρ (hdist i hi)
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
  have hchart := norm_fderiv_finite_exp_average_chart_sub_weighted_update_le
    g h4ρ hr hr4 Φ hsource htarget hforward L htotal s φ P hqU Ψ hsrc hΨ
    hφ hP hPtgt hinjP hlocP (C := K ^ 2 * ell ^ 2) (by positivity) ha hsum
    (riemannianBallOf g (Q q) (2 * ρ)) (fun i => riemannianBallOf g (P i q) (2 * ρ))
    hUQ hUi hqQ hqi hVsource hQtgt hinjQ hlocQ hfQ hfi hbQ hbi
  refine ⟨hVsource, hVdom, hDQtgt, hLQ, hdQ, hPtgt, hQtgt,
    hchart.1, hchart.2.1, hchart.2.2.1, ?_⟩
  intro w
  simpa only [mul_assoc] using hchart.2.2.2 w

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
