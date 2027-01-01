/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.MetricLocalityLocal

/-!
# Continuity of a truncated distance on a protected domain

Bamler I's `MetricFamilyLocallySmoothOn.continuousOn_distance` uses one exponential distance
comparison on all of a compact connected manifold. Here the manifold is arbitrary: the metric
family solves the Ricci flow equation on a closed slab with a quadratic Ricci bound on a set
`Ω`, and all balls of radius `R₀` around the centre stay in `Ω` during the slab. Then the
distance from the centre, truncated at any `R ≤ R₀`, is jointly continuous on the slab. The
truncation also removes infinite distances, so no connectedness is needed
(Bamler, *Compactness theory of super Ricci flows*, Lemma 9.19, gap G1).
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff ENNReal

namespace RicciFlow.Geometry.LocalBarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Two-time comparison of the truncated distance on a protected domain. -/
theorem min_riemannianEDistOf_le_exp_mul_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ R s s' : ℝ} (hK : 0 ≤ K) (O : M) {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hball : ∀ r ∈ Icc a b, {y | riemannianEDistOf (g r) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hR : R ≤ R₀) (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (y : M) :
    min (riemannianEDistOf (g s') O y) (ENNReal.ofReal R) ≤
      ENNReal.ofReal (Real.exp (K * |s - s'|)) *
        min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R) := by
  have hc : 1 ≤ ENNReal.ofReal (Real.exp (K * |s - s'|)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  by_cases hy : riemannianEDistOf (g s) O y < ENNReal.ofReal R₀
  · have hQ : 1 ≤ Real.exp (2 * K * |s' - s|) := Real.one_le_exp (by positivity)
    have hd := riemannianEDistOf_le_sqrt_mul_of_local_quad (g s) (g s') O hQ
      (fun q hq v => metric_inner_le_exp_of_local_ricci g hpde hRic hs' hs (hball s hs hq) v) hy
    have hsq : Real.sqrt (Real.exp (2 * K * |s' - s|)) = Real.exp (K * |s - s'|) := by
      rw [← Real.exp_half, abs_sub_comm]
      congr 1
      ring
    rw [hsq] at hd
    calc min (riemannianEDistOf (g s') O y) (ENNReal.ofReal R)
        ≤ min (ENNReal.ofReal (Real.exp (K * |s - s'|)) * riemannianEDistOf (g s) O y)
            (ENNReal.ofReal (Real.exp (K * |s - s'|)) * ENNReal.ofReal R) :=
          min_le_min hd (le_mul_of_one_le_left bot_le hc)
      _ = ENNReal.ofReal (Real.exp (K * |s - s'|)) *
            min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R) := by
          rw [mul_min]
  · have hmin : min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R) = ENNReal.ofReal R :=
      min_eq_right ((ENNReal.ofReal_le_ofReal hR).trans (le_of_not_gt hy))
    rw [hmin]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left bot_le hc)

/-- **Joint continuity of the truncated distance on a protected domain.** -/
theorem continuousOn_min_riemannianEDistOf_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ R : ℝ} (hK : 0 ≤ K) (O : M) {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hball : ∀ r ∈ Icc a b, {y | riemannianEDistOf (g r) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hR : R ≤ R₀) :
    ContinuousOn (fun p : ℝ × M =>
      (min (riemannianEDistOf (g p.1) O p.2) (ENNReal.ofReal R)).toReal) (Icc a b ×ˢ univ) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let m : ℝ → M → ℝ := fun s y => (min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R)).toReal
  have hfin (s : ℝ) (y : M) :
      min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hr (s : ℝ) (hs : s ∈ Icc a b) (s' : ℝ) (hs' : s' ∈ Icc a b) (y : M) :
      m s' y ≤ Real.exp (K * |s - s'|) * m s y := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin s y))
      (min_riemannianEDistOf_le_exp_mul_of_local_ricci g hK O hpde hRic hball hR hs hs' y)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  intro p hp
  have hfix : Continuous (fun q : ℝ × M => m p.1 q.2) :=
    (ENNReal.continuousOn_toReal.comp_continuous
      (((continuous_riemannianEDistOf (g p.1) O).min continuous_const).comp continuous_snd)
      (fun q => hfin p.1 q.2))
  have hexp : Continuous (fun q : ℝ × M => Real.exp (K * |q.1 - p.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const).abs)
  have hlow : Continuous (fun q : ℝ × M => m p.1 q.2 / Real.exp (K * |q.1 - p.1|)) :=
    hfix.div hexp (fun _ => (Real.exp_pos _).ne')
  have hup : Continuous (fun q : ℝ × M => Real.exp (K * |q.1 - p.1|) * m p.1 q.2) :=
    hexp.mul hfix
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun q : ℝ × M => m p.1 q.2 / Real.exp (K * |q.1 - p.1|))
    (h := fun q : ℝ × M => Real.exp (K * |q.1 - p.1|) * m p.1 q.2)
  · simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero, div_one] using
      (hlow.continuousAt (x := p)).tendsto.mono_left
        (show 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  · simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul] using
      (hup.continuousAt (x := p)).tendsto.mono_left
        (show 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact hr q.1 hq.1 p.1 hp.1 q.2
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have h := hr p.1 hp.1 q.1 hq.1 q.2
    rwa [abs_sub_comm] at h

end RicciFlow.Geometry.LocalBarrier
