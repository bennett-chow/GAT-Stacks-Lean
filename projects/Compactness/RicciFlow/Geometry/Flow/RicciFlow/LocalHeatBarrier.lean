/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.QuarticCutoffLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.DistanceContinuityLocal
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffConstants
import DifferentialGeometry.Geometry.Comparison.Toponogov.RiemannianDistance
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint
import DifferentialGeometry.Topology.LipschitzSwap
import DifferentialGeometry.Topology.MetricSpace.Lipschitz

/-!
# The explicit local heat barrier and its chart-Lipschitz bounds

The localized form of Bamler I (arXiv:2008.07093v3) Lemma 9.13 is proved, on a relatively compact
ball of a noncompact manifold, by the barrier
`u_s(y) = e^{-C(s-a)/r²} φ((min(d_s(O,y), 4Ar) - Ar)/(Ar))`, `φ = Real.quarticCutoff`, built
inside the proof of `exists_local_heat_cutoff_with_barrier_of_isCompact`
(`LocalHeatCutoffLocal`). Here it is a definition, `localHeatBarrier g O a r A C`, with exactly
that formula, and it is locally Lipschitz in every chart on the closed slab
(`locallyLipschitzOn_chart_localHeatBarrier`; the form `Ioo a b ×ˢ interior target` used by the
Lipschitz pairing theorem is `locallyLipschitzOn_chart_localHeatBarrier_Ioo`).

The hypotheses are those of `continuousOn_min_riemannianEDistOf_of_local_ricci`: the Ricci flow
equation on the closed slab, `|Ric| ≤ K g` on a set `Ω`, and moving balls `B_{g_s}(O, R₀) ⊆ Ω`
with `4Ar < R₀`. No compactness, connectedness or completeness is used, nor any curvature bound
outside `Ω`. The proof:
* in time, `min(d_{s'}, R) ≤ e^{K|s-s'|} min(d_s, R)`
  (`min_riemannianEDistOf_le_exp_mul_of_local_ricci`) gives a Lipschitz bound uniform in space
  (`abs_toReal_min_riemannianEDistOf_sub_le_of_local_ricci`);
* in space, near a time `s₀`, points with `d_s(O,y) < R` are well inside the protected ball for
  `g_{s₀}`, where `g_s ≤ e^{2K|s-s₀|} g_{s₀}`, so `d_s(y,z) ≤ e^{K|s-s₀|} d_{s₀}(y,z)` for nearby
  `z` (`riemannianEDistOf_le_exp_mul_of_local_ricci_of_lt`); the truncated distance is
  `1`-Lipschitz, and DifferentialGeometry's `locallyLipschitzOn_chart_prod_of_edist_bound`
  turns the two bounds into the chart statement
  (`locallyLipschitzOn_chart_min_riemannianEDistOf_of_local_ricci`);
* the barrier composes this with the `2`-Lipschitz `quarticCutoff`, an affine map, the smooth
  exponential factor and the multiplication.

`locallyLipschitzOn_chart_localHeatBarrier_of_ball` states the consumer form under the
hypotheses of `exists_local_heat_cutoff_with_barrier_of_isCompact` (a subset of them), with its
constant `A = localHeatCutoffScale α K`. This module does not import `LocalHeatCutoffLocal`, so
that file can use `localHeatBarrier` for its `let u`.
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff ENNReal NNReal

namespace RicciFlow.Geometry.LocalBarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **The explicit local heat barrier** of Bamler I Lemma 9.13 (localized):
`u_s(y) = e^{-C(s-a)/r²} φ((min(d_{g_s}(O, y), 4Ar) - Ar)/(Ar))`, `φ = Real.quarticCutoff`.
The formula is exactly the `let u` (with its `let d` inlined) of the proof of
`exists_local_heat_cutoff_with_barrier_of_isCompact`, where `A = localHeatCutoffScale α K` and
`C = localHeatCutoffDecay n α K`; here `A` and `C` are arbitrary reals. -/
def localHeatBarrier (g : ℝ → SmoothRiemannianMetric I M) (O : M) (a r A C : ℝ) (s : ℝ)
    (y : M) : ℝ :=
  Real.exp (-(C / r ^ 2) * (s - a)) *
    Real.quarticCutoff
      (((min (riemannianEDistOf (g s) O y) (ENNReal.ofReal (4 * A * r))).toReal - A * r) /
        (A * r))

/-- The barrier equals `1` at the initial time at its centre (so it is not the zero function). -/
theorem localHeatBarrier_initial_centre (g : ℝ → SmoothRiemannianMetric I M) (O : M)
    {a r A : ℝ} (C : ℝ) (hAr : 0 < A * r) : localHeatBarrier g O a r A C a O = 1 := by
  have hq : ((min (riemannianEDistOf (g a) O O) (ENNReal.ofReal (4 * A * r))).toReal - A * r) /
      (A * r) = -1 := by
    rw [riemannianEDistOf_self, min_eq_left zero_le, ENNReal.toReal_zero, zero_sub,
      neg_div, div_self hAr.ne']
  rw [localHeatBarrier, hq, Real.quarticCutoff_eq_one (x := -1) (by norm_num), sub_self, mul_zero,
    Real.exp_zero, one_mul]

/-- Truncation at a level is `1`-Lipschitz for extended distances: if `x ≤ y + c`, `y ≤ x + c`
and `c < ⊤`, the truncations of `x` and `y` at `R` differ by at most `c`. -/
theorem abs_toReal_min_ofReal_sub_le {x y c : ℝ≥0∞} (R : ℝ) (hxy : x ≤ y + c)
    (hyx : y ≤ x + c) (hc : c ≠ ⊤) :
    |(min x (ENNReal.ofReal R)).toReal - (min y (ENNReal.ofReal R)).toReal| ≤ c.toReal := by
  have key : ∀ {x y : ℝ≥0∞}, x ≤ y + c →
      (min x (ENNReal.ofReal R)).toReal ≤ (min y (ENNReal.ofReal R)).toReal + c.toReal := by
    intro x y h
    have hfin : min y (ENNReal.ofReal R) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have h1 : min x (ENNReal.ofReal R) ≤ min y (ENNReal.ofReal R) + c :=
      calc min x (ENNReal.ofReal R) ≤ min (y + c) (ENNReal.ofReal R + c) :=
            min_le_min h le_self_add
        _ = min y (ENNReal.ofReal R) + c := min_add_add_right _ _ _
    calc (min x (ENNReal.ofReal R)).toReal ≤ (min y (ENNReal.ofReal R) + c).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hc⟩) h1
      _ = (min y (ENNReal.ofReal R)).toReal + c.toReal := ENNReal.toReal_add hfin hc
  rw [abs_sub_le_iff]
  constructor
  · linarith [key hxy]
  · linarith [key hyx]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Time-Lipschitz bound of the truncated distance, uniform in space.** On a protected domain,
`|min(d_s(O,y), R) - min(d_{s'}(O,y), R)| ≤ K R e^{K(b-a)} |s - s'|` for `s, s' ∈ [a, b]`. -/
theorem abs_toReal_min_riemannianEDistOf_sub_le_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ R s s' : ℝ} (hK : 0 ≤ K) (O : M)
    {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hball : ∀ r ∈ Icc a b, {y | riemannianEDistOf (g r) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (y : M) :
    |(min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R)).toReal -
        (min (riemannianEDistOf (g s') O y) (ENNReal.ofReal R)).toReal| ≤
      K * R * Real.exp (K * (b - a)) * |s - s'| := by
  let m : ℝ → ℝ := fun t => (min (riemannianEDistOf (g t) O y) (ENNReal.ofReal R)).toReal
  have hfin (t : ℝ) : min (riemannianEDistOf (g t) O y) (ENNReal.ofReal R) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hcmp (t t' : ℝ) (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
      m t' ≤ Real.exp (K * |t - t'|) * m t := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin t))
      (min_riemannianEDistOf_le_exp_mul_of_local_ricci g hK O hpde hRic hball hRR₀ ht ht' y)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hle (t : ℝ) : m t ≤ R := ENNReal.toReal_le_of_le_ofReal hR (min_le_right _ _)
  have hss : |s - s'| ≤ b - a := abs_sub_le_iff.mpr
    ⟨by linarith [hs.2, hs'.1], by linarith [hs.1, hs'.2]⟩
  have hX0 : 0 ≤ K * |s - s'| := mul_nonneg hK (abs_nonneg _)
  have hXb : K * |s - s'| ≤ K * (b - a) := mul_le_mul_of_nonneg_left hss hK
  have hexp : Real.exp (K * |s - s'|) - 1 ≤ K * |s - s'| * Real.exp (K * (b - a)) := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * |s - s'|)))
      (Real.exp_pos (K * |s - s'|)).le
    have h2 : Real.exp (-(K * |s - s'|)) * Real.exp (K * |s - s'|) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXb) hX0
    nlinarith
  have hexp1 : 0 ≤ Real.exp (K * |s - s'|) - 1 := sub_nonneg.mpr (Real.one_le_exp hX0)
  have hup (t t' : ℝ) (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (htt : |t - t'| = |s - s'|) :
      m t' - m t ≤ K * R * Real.exp (K * (b - a)) * |s - s'| := by
    have h := hcmp t t' ht ht'
    rw [htt] at h
    have h4 := mul_le_mul_of_nonneg_left (hle t) hexp1
    have h5 := mul_le_mul_of_nonneg_right hexp hR
    nlinarith
  rw [abs_sub_le_iff]
  exact ⟨hup s' s hs' hs (abs_sub_comm _ _), hup s s' hs hs' rfl⟩

/-- **Space comparison near the centre.** On a protected domain, for `s, t ∈ [a, b]`, a point
`y` with `d_t(O, y) < R₁` and `z` with `d_t(y, z) < R₀ - R₁` satisfy
`d_s(y, z) ≤ e^{K|s-t|} d_t(y, z)`. -/
theorem riemannianEDistOf_le_exp_mul_of_local_ricci_of_lt
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ R₁ s t : ℝ} (hK : 0 ≤ K) (O : M)
    {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hball : ∀ r ∈ Icc a b, {y | riemannianEDistOf (g r) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {y z : M}
    (hy : riemannianEDistOf (g t) O y < ENNReal.ofReal R₁)
    (hz : riemannianEDistOf (g t) y z < ENNReal.ofReal (R₀ - R₁)) :
    riemannianEDistOf (g s) y z ≤
      ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) y z := by
  have hR₁ : 0 < R₁ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hy)
  have hR₀₁ : 0 < R₀ - R₁ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hz)
  have hQ : 1 ≤ Real.exp (2 * K * |s - t|) := Real.one_le_exp (by positivity)
  have hd := riemannianEDistOf_le_sqrt_mul_of_local_quad (g t) (g s) y hQ (R := R₀ - R₁)
    (fun q hq v => by
      have hqΩ : q ∈ Ω := by
        apply hball t ht
        change riemannianEDistOf (g t) O q < ENNReal.ofReal R₀
        calc riemannianEDistOf (g t) O q
            ≤ riemannianEDistOf (g t) O y + riemannianEDistOf (g t) y q :=
              DifferentialGeometry.Toponogov.riemannianEDistOf_triangle (g t) O y q
          _ < ENNReal.ofReal R₁ + ENNReal.ofReal (R₀ - R₁) := ENNReal.add_lt_add hy hq
          _ = ENNReal.ofReal R₀ := by
              rw [← ENNReal.ofReal_add hR₁.le hR₀₁.le]
              congr 1
              ring
      exact metric_inner_le_exp_of_local_ricci g hpde hRic hs ht hqΩ v) hz
  have hsq : Real.sqrt (Real.exp (2 * K * |s - t|)) = Real.exp (K * |s - t|) := by
    rw [← Real.exp_half]
    congr 1
    ring
  rwa [hsq] at hd

/-- **Chart-Lipschitz bound of the truncated distance.** On a protected domain, for `0 < R < R₀`,
`(s, v) ↦ min(d_s(O, (extChartAt I x).symm v), R)` is locally Lipschitz on the closed slab times
the chart target, for every chart centre `x`. -/
theorem locallyLipschitzOn_chart_min_riemannianEDistOf_of_local_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ R : ℝ} (hK : 0 ≤ K) (O : M) {Ω : Set M}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (hRic : ∀ r ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hball : ∀ r ∈ Icc a b, {y | riemannianEDistOf (g r) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hR : 0 < R) (hRR₀ : R < R₀) (x : M) :
    LocallyLipschitzOn (Icc a b ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E =>
        (min (riemannianEDistOf (g z.1) O ((extChartAt I x).symm z.2))
          (ENNReal.ofReal R)).toReal) := by
  rintro ⟨s₀, v₀⟩ ⟨hs₀, hv₀⟩
  obtain ⟨δ, hδR, hδ0⟩ : ∃ δ : ℝ, Real.exp (K * δ) * R < R₀ ∧ 0 < δ := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), Real.exp (K * δ) * R < R₀ := by
      have hc : Continuous fun δ : ℝ => Real.exp (K * δ) * R := by fun_prop
      have h0 : Real.exp (K * 0) * R < R₀ := by
        simpa only [mul_zero, Real.exp_zero, one_mul] using hRR₀
      exact hc.continuousAt.eventually_lt continuousAt_const h0
    exact ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set R₁ := Real.exp (K * δ) * R with hR₁
  have hρ : 0 < R₀ - R₁ := sub_pos.mpr hδR
  set J : Set ℝ := Icc a b ∩ Icc (s₀ - δ) (s₀ + δ) with hJ
  let m : ℝ → M → ℝ := fun s y =>
    (min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R)).toReal
  have hexpJ (s : ℝ) (hs : s ∈ J) : Real.exp (K * |s - s₀|) ≤ Real.exp (K * δ) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK)
    exact abs_sub_le_iff.mpr ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩
  have hone (s : ℝ) (hs : s ∈ J) (y z : M)
      (hy : riemannianEDistOf (g s) O y < ENNReal.ofReal R)
      (hyz : riemannianEDistOf (g s₀) y z < ENNReal.ofReal (R₀ - R₁)) :
      |m s y - m s z| ≤ Real.exp (K * δ) * (riemannianEDistOf (g s₀) y z).toReal := by
    have h1 := min_riemannianEDistOf_le_exp_mul_of_local_ricci g hK O hpde hRic hball le_rfl
      hs.1 hs₀ y
    have hexp0 : ENNReal.ofReal (Real.exp (K * δ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have h2 : min (riemannianEDistOf (g s₀) O y) (ENNReal.ofReal R₀) < ENNReal.ofReal R₁ :=
      calc min (riemannianEDistOf (g s₀) O y) (ENNReal.ofReal R₀)
          ≤ ENNReal.ofReal (Real.exp (K * |s - s₀|)) *
              min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R₀) := h1
        _ ≤ riemannianEDistOf (g s) O y * ENNReal.ofReal (Real.exp (K * δ)) := by
            rw [mul_comm]
            exact mul_le_mul' (min_le_left _ _) (ENNReal.ofReal_le_ofReal (hexpJ s hs))
        _ < ENNReal.ofReal R * ENNReal.ofReal (Real.exp (K * δ)) :=
            ENNReal.mul_lt_mul_left hexp0 ENNReal.ofReal_ne_top hy
        _ = ENNReal.ofReal R₁ := by
            rw [← ENNReal.ofReal_mul hR.le, mul_comm]
    have h3 : riemannianEDistOf (g s₀) O y < ENNReal.ofReal R₁ := by
      rcases min_lt_iff.mp h2 with h | h
      · exact h
      · exact absurd h (not_lt.mpr (ENNReal.ofReal_le_ofReal hδR.le))
    have h4 := riemannianEDistOf_le_exp_mul_of_local_ricci_of_lt g hK O hpde hRic hball hs.1 hs₀
      h3 hyz
    have hfin0 : riemannianEDistOf (g s₀) y z ≠ ⊤ := ne_top_of_lt hyz
    have hfinm : ENNReal.ofReal (Real.exp (K * |s - s₀|)) * riemannianEDistOf (g s₀) y z ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin0
    have hfin : riemannianEDistOf (g s) y z ≠ ⊤ := ne_top_of_le_ne_top hfinm h4
    have hyx : riemannianEDistOf (g s) O y ≤
        riemannianEDistOf (g s) O z + riemannianEDistOf (g s) y z := by
      rw [DifferentialGeometry.Toponogov.riemannianEDistOf_comm (g s) y z]
      exact DifferentialGeometry.Toponogov.riemannianEDistOf_triangle (g s) O z y
    have htri := abs_toReal_min_ofReal_sub_le R
      (DifferentialGeometry.Toponogov.riemannianEDistOf_triangle (g s) O y z) hyx hfin
    calc |m s y - m s z| ≤ (riemannianEDistOf (g s) y z).toReal := by
          rw [abs_sub_comm]
          exact htri
      _ ≤ (ENNReal.ofReal (Real.exp (K * |s - s₀|)) * riemannianEDistOf (g s₀) y z).toReal :=
          ENNReal.toReal_mono hfinm h4
      _ = Real.exp (K * |s - s₀|) * (riemannianEDistOf (g s₀) y z).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      _ ≤ Real.exp (K * δ) * (riemannianEDistOf (g s₀) y z).toReal :=
          mul_le_mul_of_nonneg_right (hexpJ s hs) ENNReal.toReal_nonneg
  have hspace (s : ℝ) (hs : s ∈ J) (y z : M)
      (hyz : riemannianEDistOf (g s₀) y z < ENNReal.ofReal (R₀ - R₁)) :
      |m s y - m s z| ≤ Real.exp (K * δ) * (riemannianEDistOf (g s₀) y z).toReal := by
    by_cases hy : riemannianEDistOf (g s) O y < ENNReal.ofReal R
    · exact hone s hs y z hy hyz
    by_cases hz : riemannianEDistOf (g s) O z < ENNReal.ofReal R
    · rw [abs_sub_comm, DifferentialGeometry.Toponogov.riemannianEDistOf_comm (g s₀) y z]
      refine hone s hs z y hz ?_
      rwa [DifferentialGeometry.Toponogov.riemannianEDistOf_comm]
    · have hmy : m s y = R := by
        change (min (riemannianEDistOf (g s) O y) (ENNReal.ofReal R)).toReal = R
        rw [min_eq_right (not_lt.mp hy), ENNReal.toReal_ofReal hR.le]
      have hmz : m s z = R := by
        change (min (riemannianEDistOf (g s) O z) (ENNReal.ofReal R)).toReal = R
        rw [min_eq_right (not_lt.mp hz), ENNReal.toReal_ofReal hR.le]
      rw [hmy, hmz, sub_self, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hL := locallyLipschitzOn_chart_prod_of_edist_bound (g s₀) x
    (W := (extChartAt I x).target) subset_rfl (K := univ) (J := J) (mapsTo_univ _ _)
    (f := fun p : M × ℝ => m p.2 p.1) (C := Real.exp (K * δ))
    (D := K * R * Real.exp (K * (b - a))) (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hK hR.le) (Real.exp_pos _).le) hρ
    (fun y _ z _ s hs s' hs' hyz => by
      change dist (m s y) (m s' z) ≤ _
      calc dist (m s y) (m s' z) = |m s y - m s' z| := Real.dist_eq _ _
        _ ≤ |m s y - m s' y| + |m s' y - m s' z| := abs_sub_le _ _ _
        _ ≤ K * R * Real.exp (K * (b - a)) * |s - s'| +
              Real.exp (K * δ) * (riemannianEDistOf (g s₀) y z).toReal :=
            add_le_add (abs_toReal_min_riemannianEDistOf_sub_le_of_local_ricci g hK O hpde hRic
              hball hR.le hRR₀.le hs.1 hs'.1 y) (hspace s' hs' y z hyz)
        _ = Real.exp (K * δ) * (riemannianEDistOf (g s₀) y z).toReal +
              K * R * Real.exp (K * (b - a)) * dist s s' := by
            rw [Real.dist_eq]
            ring)
  obtain ⟨L, t, ht, hLt⟩ := hL.comp_swap
    (show (s₀, v₀) ∈ J ×ˢ (extChartAt I x).target from
      ⟨⟨hs₀, by linarith, by linarith⟩, hv₀⟩)
  refine ⟨L, t, ?_, hLt⟩
  have hJn : J ×ˢ (extChartAt I x).target ∈
      𝓝[Icc a b ×ˢ (extChartAt I x).target] (s₀, v₀) := by
    have hbox : Icc (s₀ - δ) (s₀ + δ) ×ˢ (univ : Set E) ∈ 𝓝 (s₀, v₀) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
    refine mem_of_superset (inter_mem_nhdsWithin _ hbox) ?_
    rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hp', -⟩
    exact ⟨⟨hp, hp'⟩, hq⟩
  exact nhdsWithin_le_of_mem hJn ht

/-- **The barrier is locally Lipschitz in every chart on the closed slab.** On a protected
domain (`|Ric| ≤ K g` on `Ω`, `B_{g_s}(O, R₀) ⊆ Ω` for `s ∈ [a, b]`) with `0 < A r` and
`4Ar < R₀`, for every `C` and every chart centre `x`. -/
theorem locallyLipschitzOn_chart_localHeatBarrier
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ r A C : ℝ} (hK : 0 ≤ K) (O : M)
    {Ω : Set M}
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (hRic : ∀ s ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g s) x v v| ≤ K * (g s).inner x v v)
    (hball : ∀ s ∈ Icc a b, {y | riemannianEDistOf (g s) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hAr : 0 < A * r) (hR₀ : 4 * A * r < R₀) (x : M) :
    LocallyLipschitzOn (Icc a b ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => localHeatBarrier g O a r A C z.1 ((extChartAt I x).symm z.2)) := by
  have hm := locallyLipschitzOn_chart_min_riemannianEDistOf_of_local_ricci g hK O hpde hRic
    hball (R := 4 * A * r) (by linarith) hR₀ x
  have hlin : ContDiff ℝ 1 (fun t : ℝ => (t - A * r) / (A * r)) := by fun_prop
  have haff : LocallyLipschitz (fun t : ℝ => Real.quarticCutoff ((t - A * r) / (A * r))) :=
    Real.lipschitzWith_quarticCutoff.locallyLipschitz.comp hlin.locallyLipschitz
  have hq := haff.locallyLipschitzOn.comp hm (mapsTo_univ _ _)
  have he : LocallyLipschitzOn (Icc a b ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => Real.exp (-(C / r ^ 2) * (z.1 - a))) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))
      ).locallyLipschitz.locallyLipschitzOn
  exact (contDiff_mul (𝕜 := ℝ) (n := 1) (𝔸 := ℝ)).locallyLipschitz.locallyLipschitzOn.comp
    (he.prodMk hq) (mapsTo_univ _ _)

/-- **Consumer form.** The barrier is locally Lipschitz on `Ioo a b ×ˢ interior target` in every
chart, the form of the Lipschitz hypothesis of the Lipschitz pairing theorem. -/
theorem locallyLipschitzOn_chart_localHeatBarrier_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ r A C : ℝ} (hK : 0 ≤ K) (O : M)
    {Ω : Set M}
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (hRic : ∀ s ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g s) x v v| ≤ K * (g s).inner x v v)
    (hball : ∀ s ∈ Icc a b, {y | riemannianEDistOf (g s) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hAr : 0 < A * r) (hR₀ : 4 * A * r < R₀) (x : M) :
    LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I x).target)
      (fun z : ℝ × E => localHeatBarrier g O a r A C z.1 ((extChartAt I x).symm z.2)) :=
  (locallyLipschitzOn_chart_localHeatBarrier g (C := C) hK O hpde hRic hball hAr hR₀ x).mono
    (prod_mono Ioo_subset_Icc_self interior_subset)

/-- **Continuity on the closed slab.** On a protected domain with `4Ar ≤ R₀`, the barrier is
jointly continuous on `[a, b] × M`. -/
theorem continuousOn_localHeatBarrier
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R₀ r A C : ℝ} (hK : 0 ≤ K) (O : M)
    {Ω : Set M}
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (hRic : ∀ s ∈ Icc a b, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
      |ricciTensor (g s) x v v| ≤ K * (g s).inner x v v)
    (hball : ∀ s ∈ Icc a b, {y | riemannianEDistOf (g s) O y < ENNReal.ofReal R₀} ⊆ Ω)
    (hR₀ : 4 * A * r ≤ R₀) :
    ContinuousOn (fun p : ℝ × M => localHeatBarrier g O a r A C p.1 p.2) (Icc a b ×ˢ univ) := by
  have hd := continuousOn_min_riemannianEDistOf_of_local_ricci g hK O hpde hRic hball hR₀
  have he : Continuous (fun p : ℝ × M => Real.exp (-(C / r ^ 2) * (p.1 - a))) := by fun_prop
  exact he.continuousOn.mul (Real.continuous_quarticCutoff.comp_continuousOn
    ((hd.sub continuousOn_const).div_const (A * r)))

/-- **Consumer form under the hypotheses of `exists_local_heat_cutoff_with_barrier_of_isCompact`.**
For a metric family solving the Ricci flow equation on `[a, b]`, `b - a ≤ r²`, with
`|Ric| ≤ K r⁻²` on the terminal ball `B_{g_b}(O, α r)`, the barrier with
`A = localHeatCutoffScale α K` (and any `C`) is locally Lipschitz on
`Ioo a b ×ˢ interior target` in every chart. Neither the local smooth extendibility of the
family nor the compactness of the closed terminal ball is needed. The protected domain is the
terminal ball, which contains every moving ball `B_{g_s}(O, 8Ar)`. -/
theorem locallyLipschitzOn_chart_localHeatBarrier_of_ball
    (g : ℝ → SmoothRiemannianMetric I M) {a b r α K : ℝ} (C : ℝ) (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) (hab : a ≤ b) (hdur : b - a ≤ r ^ 2)
    (hpde : ∀ s ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g s) x v w)
        (Icc a b) s)
    (O : M)
    (hRic : ∀ s ∈ Icc a b, ∀ y : M, riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r) →
      ∀ v : TangentSpace I y, |ricciTensor (g s) y v v| ≤ K / r ^ 2 * (g s).inner y v v) :
    ∀ x : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt I x).target)
      (fun z : ℝ × E => localHeatBarrier g O a r (localHeatCutoffScale α K) C z.1
        ((extChartAt I x).symm z.2)) := by
  intro x
  set A := localHeatCutoffScale α K
  have hA : 0 < A := localHeatCutoffScale_pos hα
  have hAr : 0 < A * r := mul_pos hA hr
  have hrsq : 0 < r ^ 2 := pow_pos hr 2
  have hKr : 0 ≤ K / r ^ 2 := div_nonneg hK hrsq.le
  have hball (s : ℝ) (hs : s ∈ Icc a b) :
      {y | riemannianEDistOf (g s) O y < ENNReal.ofReal (8 * A * r)} ⊆
        {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)} := by
    have hb := ball_subset_of_local_ricci g (K := K / r ^ 2) (t := s) (t₀ := b) (R := α * r)
      O hpde hRic hs ⟨hab, le_rfl⟩
    have habs : |s - b| ≤ r ^ 2 := by
      rw [abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1]
    have hKs : K / r ^ 2 * |s - b| ≤ K :=
      calc K / r ^ 2 * |s - b| ≤ K / r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left habs hKr
        _ = K := div_mul_cancel₀ K hrsq.ne'
    have hexp : Real.exp (-K) ≤ Real.exp (-(K / r ^ 2 * |s - b|)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h8 : 8 * A * r = Real.exp (-K) * (α * r) := by
      change 8 * (α * Real.exp (-K) / 8) * r = Real.exp (-K) * (α * r)
      ring
    intro y hy
    apply hb
    change riemannianEDistOf (g s) O y < _
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by
      rw [h8]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)))
  exact locallyLipschitzOn_chart_localHeatBarrier_Ioo g (C := C) hKr O hpde
    (Ω := {y | riemannianEDistOf (g b) O y < ENNReal.ofReal (α * r)})
    (fun s hs y hy v => hRic s hs y hy v) hball hAr (by linarith) x

end RicciFlow.Geometry.LocalBarrier
