/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse

import HarmonicMaps.Geometry.Riemannian.LogarithmChartDerivative

/-! # Exact values of the actual finite logarithm average

One retained chart and the same actual logarithm identify the exponential
average with its coordinate value, including the empty family. No derivative,
graph recursion or integrated mass conclusion is asserted here.
Source: Chow--Jiang--Naber, Chapter6, intrinsic_average_value/exact, V184.
-/
noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- In one supplied normal chart, the exponential of the actual finite tangent
average is exactly the chart image of the coordinate average. The conclusion
retains each physical endpoint and the original metric displacement bound. -/
theorem finite_weighted_exp_average_in_framed_chart
    (g : SmoothRiemannianMetric I M) (q : M) {R r : ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (hΦ : EqOn Φ (framedExpMap g q) Φ.source)
    (hr : 0 ≤ r) (hrR : r < R)
    {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (P : ι → M)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) (hsum : ∑ i ∈ s, φ i ≤ 1)
    (hP : ∀ i ∈ s, P i ∈ Φ.target)
    (hbound : ∀ i ∈ s, ‖Φ.symm (P i)‖ ≤ r) :
    let y : ι → E := fun i => Φ.symm (P i)
    let ybar : E := ∑ i ∈ s, φ i • y i
    let V : TangentSpace I q := ∑ i ∈ s, φ i • normalFrame g q (y i)
    let Q := expMap g q V
    (∀ i ∈ s, normalFrame g q (y i) ∈ expDomain g q ∧
      expMap g q (normalFrame g q (y i)) = P i) ∧
      ‖ybar‖ ≤ r ∧ ybar ∈ Φ.source ∧
      V = normalFrame g q ybar ∧ V ∈ expDomain g q ∧
      Q = Φ ybar ∧ Q ∈ Φ.target ∧ Φ.symm Q = ybar ∧
      riemannianEDistOf g q Q ≤ ENNReal.ofReal r ∧
      (riemannianEDistOf g q Q).toReal ≤ r := by
  let y : ι → E := fun i => Φ.symm (P i)
  let ybar : E := ∑ i ∈ s, φ i • y i
  let V : TangentSpace I q := ∑ i ∈ s, φ i • normalFrame g q (y i)
  let Q := expMap g q V
  have hinj : InjOn (framedExpMap g q) (Metric.ball (0 : E) R) := by
    intro z hz w hw hzw
    have hzΦ : z ∈ Φ.source := hsrc.symm ▸ hz
    have hwΦ : w ∈ Φ.source := hsrc.symm ▸ hw
    exact Φ.injOn hzΦ hwΦ ((hΦ hzΦ).trans (hzw.trans (hΦ hwΦ).symm))
  have hlog (i : ι) (hi : i ∈ s) :
      normalFrame g q (y i) ∈ expDomain g q ∧
        expMap g q (normalFrame g q (y i)) = P i := by
    have hy : y i ∈ Φ.source := Φ.map_target (hP i hi)
    refine ⟨exp_dom_of_inj g q hinj (hsrc ▸ hy), ?_⟩
    change framedExpMap g q (y i) = P i
    exact (hΦ hy).symm.trans (Φ.right_inv (hP i hi))
  have hbar : ‖ybar‖ ≤ r := by
    calc
      ‖ybar‖ ≤ ∑ i ∈ s, ‖φ i • y i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, φ i * ‖y i‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ i hi)]
      _ ≤ ∑ i ∈ s, φ i * r :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_left (hbound i hi) (hφ i hi))
      _ = (∑ i ∈ s, φ i) * r := (Finset.sum_mul s φ r).symm
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hsum hr
      _ = r := one_mul r
  have hybar : ybar ∈ Φ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hbar.trans_lt hrR
  have hV : V = normalFrame g q ybar := by
    simp only [V, ybar, map_sum, map_smul]
  have hdom : V ∈ expDomain g q := by
    rw [hV]
    exact exp_dom_of_inj g q hinj (hsrc ▸ hybar)
  have hQ : Q = Φ ybar := by
    change expMap g q V = Φ ybar
    rw [hV]
    exact (hΦ hybar).symm
  have hQtgt : Q ∈ Φ.target := hQ.symm ▸ Φ.map_source hybar
  have hinverse : Φ.symm Q = ybar := by
    rw [hQ]
    exact Φ.left_inv hybar
  have hdist : riemannianEDistOf g q Q ≤ ENNReal.ofReal r := by
    have hd := riemannianEDistOf_expMap_le g q hdom
    have hspeed : Real.sqrt (g.inner q V V) = ‖ybar‖ := by
      rw [hV, normalFrame_sqrt]
    rw [hspeed] at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal hbar)
  have hdistReal : (riemannianEDistOf g q Q).toReal ≤ r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
    simpa only [ENNReal.toReal_ofReal hr] using h
  exact ⟨hlog, hbar, hybar, hV, hdom, hQ, hQtgt, hinverse, hdist, hdistReal⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The exponential average of the SAME actual logarithm family has exactly
the coordinate average in the supplied normal chart. All input endpoints,
the genuine exponential domains and the original metric displacement survive. -/
theorem finite_weighted_log_average_in_framed_chart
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
    (hsrc : Φq.source = Metric.ball (0 : E) R)
    (hΦq : EqOn Φq (framedExpMap g q) Φq.source)
    (hr : 0 ≤ r) (hrR : r < R)
    {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (P : ι → M)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) (hsum : ∑ i ∈ s, φ i ≤ 1)
    (hP : ∀ i ∈ s, P i ∈ Φq.target)
    (hdist : ∀ i ∈ s, riemannianEDistOf g q (P i) ≤ ENNReal.ofReal r) :
    let y : ι → E := fun i => Φq.symm (P i)
    let ybar : E := ∑ i ∈ s, φ i • y i
    let V : TangentSpace I q := ∑ i ∈ s, φ i • L q (P i)
    let Q := expMap g q V
    (∀ i ∈ s, L q (P i) = normalFrame g q (y i) ∧
      L q (P i) ∈ expDomain g q ∧ expMap g q (L q (P i)) = P i ∧
      Real.sqrt (g.inner q (L q (P i)) (L q (P i))) ≤ r) ∧
      ‖ybar‖ ≤ r ∧ ybar ∈ Φq.source ∧
      V = normalFrame g q ybar ∧ V ∈ expDomain g q ∧
      Q = Φq ybar ∧ Q ∈ Φq.target ∧ Φq.symm Q = ybar ∧
      (q, Q) ∈ ΦD.target ∧ L q Q = V ∧
      riemannianEDistOf g q Q ≤ ENNReal.ofReal r ∧
      (riemannianEDistOf g q Q).toReal ≤ r := by
  let y : ι → E := fun i => Φq.symm (P i)
  let ybar : E := ∑ i ∈ s, φ i • y i
  let V : TangentSpace I q := ∑ i ∈ s, φ i • L q (P i)
  let Q := expMap g q V
  have hinj : InjOn (framedExpMap g q) (Metric.ball (0 : E) R) := by
    intro z hz w hw hzw
    have hzΦ : z ∈ Φq.source := hsrc.symm ▸ hz
    have hwΦ : w ∈ Φq.source := hsrc.symm ▸ hw
    exact Φq.injOn hzΦ hwΦ ((hΦq hzΦ).trans (hzw.trans (hΦq hwΦ).symm))
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g q) (Metric.ball (0 : E) R) := by
    intro z
    have hz : z.val ∈ Φq.source := hsrc.symm ▸ z.2
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_
      (Φq.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hz)
    filter_upwards [Φq.open_source.mem_nhds hz] with w hw
    exact (hΦq hw).symm
  have hy (i : ι) (hi : i ∈ s) : y i ∈ Φq.source := Φq.map_target (hP i hi)
  have hend (i : ι) (hi : i ∈ s) :
      expMap g q (normalFrame g q (y i)) = P i :=
    (hΦq (hy i hi)).symm.trans (Φq.right_inv (hP i hi))
  have hbound (i : ι) (hi : i ∈ s) : ‖y i‖ ≤ r := by
    have hn := norm_eq_riemannianEDist_framedExpMap g q hinj hloc (hsrc ▸ hy i hi)
    change ‖y i‖ =
      (riemannianEDistOf g q (expMap g q (normalFrame g q (y i)))).toReal at hn
    rw [hend i hi] at hn
    rw [hn]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist i hi)
    simpa only [ENNReal.toReal_ofReal hr] using h
  have hleft (v : TangentSpace I q)
      (hv : (⟨q, v⟩ : TangentBundle I M) ∈ ΦD.source) :
      L q (expMap g q v) = v := by
    have hf : ΦD (⟨q, v⟩ : TangentBundle I M) = (q, expMap g q v) :=
      hDforward _ hv
    have ht : (q, expMap g q v) ∈ ΦD.target := hf ▸ ΦD.map_source hv
    apply TotalSpace.mk_injective (F := E) q
    calc
      (⟨q, L q (expMap g q v)⟩ : TangentBundle I M) =
          ΦD.symm (q, expMap g q v) := htotal _ ht
      _ = ΦD.symm (ΦD (⟨q, v⟩ : TangentBundle I M)) := congrArg ΦD.symm hf.symm
      _ = (⟨q, v⟩ : TangentBundle I M) := ΦD.left_inv hv
  have hidentify (i : ι) (hi : i ∈ s) : L q (P i) = normalFrame g q (y i) :=
    log_eqOn_normalFrame_symm_of_raw_normal_window
      g q ΦD hDsource hDforward L htotal hq Φq hsrc le_rfl hΦq (hP i hi)
  obtain ⟨hpoint, hbar, hybar, hVframe0, hdom0, hQ0, hQtgt0, hinverse0, hd0, hdreal0⟩ :=
    finite_weighted_exp_average_in_framed_chart
      g q Φq hsrc hΦq hr hrR s φ P hφ hsum hP hbound
  have hVeq : V = ∑ i ∈ s, φ i • normalFrame g q (y i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hidentify i hi]
  have hVframe : V = normalFrame g q ybar := hVeq.trans hVframe0
  have hdom : V ∈ expDomain g q := hVeq.symm ▸ hdom0
  have hQeq : Q = expMap g q (∑ i ∈ s, φ i • normalFrame g q (y i)) :=
    congrArg (expMap g q) hVeq
  have hVsource : (⟨q, V⟩ : TangentBundle I M) ∈ ΦD.source := by
    rw [hDsource]
    refine ⟨hq, ?_⟩
    rw [hVframe, normalFrame_sqrt]
    exact hbar.trans_lt hrR
  have hDforwardV : ΦD (⟨q, V⟩ : TangentBundle I M) = (q, Q) :=
    hDforward _ hVsource
  have hDQtgt : (q, Q) ∈ ΦD.target := hDforwardV ▸ ΦD.map_source hVsource
  have hQtgt : Q ∈ Φq.target := by rw [hQeq]; exact hQtgt0
  have hd : riemannianEDistOf g q Q ≤ ENNReal.ofReal r := by
    rw [hQeq]
    exact hd0
  have hdreal : (riemannianEDistOf g q Q).toReal ≤ r := by
    rw [hQeq]
    exact hdreal0
  refine ⟨?_, hbar, hybar, hVframe, hdom, hQeq.trans hQ0,
    hQtgt, (congrArg Φq.symm hQeq).trans hinverse0,
    hDQtgt, hleft V hVsource, hd, hdreal⟩
  intro i hi
  refine ⟨hidentify i hi, ?_, ?_, ?_⟩
  · rw [hidentify i hi]
    exact (hpoint i hi).1
  · rw [hidentify i hi]
    exact (hpoint i hi).2
  · rw [hidentify i hi, normalFrame_sqrt]
    exact hbound i hi

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
