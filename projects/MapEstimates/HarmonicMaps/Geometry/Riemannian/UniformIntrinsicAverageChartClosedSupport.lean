/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformIntrinsicAverageChart
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageClosedSupport


/-! # The same retained-chart average on closed active supports

The original full intrinsic map and literal coordinate comparator retain
 their germs. Endpoint hypotheses are needed only on closed active supports.
 Source: Chow--Jiang--Naber, Chapter6, V188.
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

open Classical in
/-- The physical-scale error in the same supplied normal chart holds for the
original full finite average under endpoint hypotheses only on closed active
supports. The comparator, frozen derivative and total weight retain the full
original family. No chart-target assertion is made for inactive endpoints. -/
theorem norm_fderiv_finite_exp_average_chart_sub_weighted_update_le_on_uniform_ball_of_tsupport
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
            (∀ i ∈ s, q ∈ tsupport (φ i) → MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q) →
            (∀ i ∈ s, q ∈ tsupport (φ i) → MDifferentiableAt I I (P i) q) →
            (∀ i ∈ s, q ∈ tsupport (φ i) → 0 ≤ φ i q) →
            (∑ i ∈ s, φ i q ≤ 1) →
            (∀ i ∈ s, q ∈ tsupport (φ i) →
              riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) →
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
              (∀ i ∈ s, q ∈ tsupport (φ i) → P i q ∈ Ψ.target) ∧ Q q ∈ Ψ.target ∧
              DifferentiableAt ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 ∧
              DifferentiableAt ℝ σ 0 ∧
              (∀ w : E, fderiv ℝ σ 0 w =
                (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) +
                  (1 - θ) • w) ∧
              ∀ w : E,
                ‖fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w‖ ≤
                  (2 * K ^ 2 * ell ^ 2) * ‖w‖ := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  dsimp only
  intro Φ L hsource htarget hforward htotal q hq r hr4 Ψ hsrc htgt hΨ
    α s φ P ell hell hellρ hellr hφ hP ha hsum hdist
  let J := s.filter (fun i => q ∈ tsupport (φ i))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let VJ : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let QJ : M → M := fun x => expMap (I := I) g x (VJ x)
  let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
  let FJ : M → TangentSpace I q := fun x => ∑ i ∈ J, φ i x • L q (P i x)
  let σ : E → E := fun z => z + ∑ i ∈ s,
    φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
  let σJ : E → E := fun z => z + ∑ i ∈ J,
    φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
  obtain ⟨hV, hQ, hF, hθ⟩ := finite_log_average_germs_filter_tsupport g L s φ P q
  change (∀ᶠ x in 𝓝 q, V x = VJ x) at hV
  change Q =ᶠ[𝓝 q] QJ at hQ
  change F =ᶠ[𝓝 q] FJ at hF
  have hVq : V q = VJ q := hV.self_of_nhds
  have hQq : Q q = QJ q := hQ.eq_of_nhds
  have hθq : (∑ i ∈ s, φ i q) = ∑ i ∈ J, φ i q := hθ.eq_of_nhds
  have hJsum : ∑ i ∈ J, φ i q ≤ 1 := by
    rw [← hθq]
    exact hsum
  obtain ⟨hVsrc, hVdom, hQraw, hLQ, hdQ, hPtgt, hQtgt, hQdiff, hσdiff,
      hformula, herror⟩ :=
    norm_fderiv_finite_exp_average_chart_sub_weighted_update_le_on_uniform_ball
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal q hq r hr4 Ψ hsrc htgt hΨ
      J φ P ell hell hellρ hellr
      (fun i hi => hφ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (fun i hi => hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (fun i hi => ha i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      hJsum (fun i hi =>
        hdist i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  change (⟨q, VJ q⟩ : TangentBundle I M) ∈ Φ.source at hVsrc
  change VJ q ∈ expDomain g q at hVdom
  change (q, QJ q) ∈ Φ.target at hQraw
  change L q (QJ q) = VJ q at hLQ
  change riemannianEDistOf g q (QJ q) ≤ ENNReal.ofReal ell at hdQ
  change QJ q ∈ Ψ.target at hQtgt
  change DifferentiableAt ℝ (fun z => Ψ.symm (QJ (Ψ z))) 0 at hQdiff
  change DifferentiableAt ℝ σJ 0 at hσdiff
  have hr : 0 < r := hell.trans_lt hellr
  have hzero : (0 : E) ∈ Ψ.source := by rw [hsrc]; simpa using hr
  have hΨ0 : Ψ (0 : E) = q := by
    rw [hΨ hzero]
    simp only [framedExpMap_apply, map_zero, expMap_zero]
  have hΨt : Tendsto (fun z : E => Ψ z) (𝓝 (0 : E)) (𝓝 q) := by
    have ht := (Ψ.mdifferentiableAt (by simp) hzero).continuousAt.tendsto
    simpa only [hΨ0] using ht
  have hQchart : (fun z : E => Ψ.symm (Q (Ψ z))) =ᶠ[𝓝 (0 : E)]
      (fun z => Ψ.symm (QJ (Ψ z))) := by
    filter_upwards [hΨt.eventually hQ] with z hz
    exact congrArg Ψ.symm hz
  have hzeroM : ∀ᶠ x in 𝓝 q, ∀ i ∈ s, q ∉ tsupport (φ i) → φ i x = 0 := by
    apply (Filter.eventually_all_finset s).mpr
    intro i _hi
    by_cases hqi : q ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hqi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqi] with x hx
      exact fun _ => hx
  have hσ : σ =ᶠ[𝓝 (0 : E)] σJ := by
    filter_upwards [hΨt.eventually hzeroM] with z hz
    change z + ∑ i ∈ s, φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z) =
      z + ∑ i ∈ J, φ i (Ψ z) • (Ψ.symm (P i (Ψ z)) - z)
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro i hi hnot
    have hqi : q ∉ tsupport (φ i) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [hz i hi hqi, zero_smul]
  have hDF : mvfderiv I F q = mvfderiv I FJ q := by
    simp only [mvfderiv, hF.mfderiv_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hQdiff.congr_of_eventuallyEq hQchart,
    hσdiff.congr_of_eventuallyEq hσ, ?_, ?_⟩
  · change (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source
    rw [hVq]
    exact hVsrc
  · change V q ∈ expDomain g q
    rw [hVq]
    exact hVdom
  · change (q, Q q) ∈ Φ.target
    rw [hQq]
    exact hQraw
  · change L q (Q q) = V q
    rw [hQq, hVq]
    exact hLQ
  · change riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell
    rw [hQq]
    exact hdQ
  · intro i hi hqi
    exact hPtgt i (Finset.mem_filter.mpr ⟨hi, hqi⟩)
  · change Q q ∈ Ψ.target
    rw [hQq]
    exact hQtgt
  · intro w
    change fderiv ℝ σ 0 w =
      (normalFrame g q).symm (mvfderiv I F q (normalFrame g q w)) +
        (1 - ∑ i ∈ s, φ i q) • w
    rw [hσ.fderiv_eq, hDF, hθq]
    exact hformula w
  · intro w
    change ‖fderiv ℝ (fun z => Ψ.symm (Q (Ψ z))) 0 w - fderiv ℝ σ 0 w‖ ≤
      (2 * K ^ 2 * ell ^ 2) * ‖w‖
    rw [hQchart.fderiv_eq, hσ.fderiv_eq]
    exact herror w

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
