/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWidePotentialProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideRadiusProof
import RicciFlow.Bamler.Transport.IntervalKernelLocation
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds

/-! # (PW-W) of `Cl_x_pp_no_expansion` over the slab curvature bound (PW-S)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7270–7294; Bamler I, arXiv:2008.07093v3, `Prop_Var_location_Ric_bound` and the monotonicity of
`d_{W₁}` under the conjugate heat flow.

The target is `WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement` (PW-W,
`WeakBckwdsDevNoExpansionCurvPastWidePotentialProof.lean`). It is reduced to

* **(PW-S)** `WeakBckwdsDevNoExpansionCurvPastWideSlabStatement` (J43/J57): `|Rm| ≤ K` on
  `B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]` eventually (a binder; never `CurvBall`);
* **(LR-W)** `LimitRowKernelW1OfCurvBoundStatement`: a generic limit-row estimate, the `W₁`
  distance of a point `z` to the pole kernel at `T - a`, `a ∈ (0, 100]`, is at most
  `d_T(z, p) + C(n, ϱ, K)` when `|Rm| ≤ K` on `B_T(z, ϱ) × [T - a, T]`.

`weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slab` proves (PW-W) over the two with
`D₁ = ϱ + max R 0 + C`: for `d_T(x', z) < ϱ`, the ball `B_T(z, ϱ)` lies in `B_T(x', 2ϱ)`, and
`d_T(z, p) ≤ d_T(z, x') + d_T(x', p) < ϱ + R`.

(LR-W) is proved here (`limitRowKernelW1OfCurvBound`), so
`weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slabOnly` gives (PW-W) over (PW-S) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (LR-W): the `W₁` distance of a point to the pole kernel under a local curvature
bound** (Bamler I `Prop_Var_location_Ric_bound` / Bamler II Lemma 9.19(a), and the monotonicity
of `d_{W₁}` under the conjugate heat flow). For `ϱ > 0` and `K` there is `C ≥ 0` such that on
every limit row `Z` (pole `(p, T)`), at every age `a ∈ (0, 100]` with `T - a, T` in the carrier,
and for every `z` with `|Rm| ≤ K` on `B_T(z, ϱ) × [T - a, T]`:
`∫ d_{T-a}(z, ·) dν_{p,T; T-a} ≤ d_T(z, p) + C`.

*Why true (route).* The integral is `d_{W₁}^{g_{T-a}}(δ_z, ν_{p,T; T-a})`
(`ProbabilityMeasure.wassersteinOne_dirac`), and by the triangle inequality it is at most
`d_{W₁}(δ_z, ν_{z,T; T-a}) + d_{W₁}(ν_{z,T; T-a}, ν_{p,T; T-a})`. The second term is
`≤ d_{W₁}^{g_T}(δ_z, δ_p) = d_T(z, p)` (`IsEvolvingHeatKernel.wassersteinOne_two_poles_mono`,
`riemannianWassersteinOne_dirac_dirac`; the Ricci flow equation gives its `hSR`). For the first,
`kernel_worldline_wasserstein_le_on` (`IntervalKernelLocation.lean`) with `t₀ = T`, `r = √a ≤ 10`,
`α = ϱ / 10` (so `α r ≤ ϱ`) and the Ricci cap `|Ric| ≤ n² |Rm| ≤ n² max K 0 ≤ K'/a` with
`K' = 100 n² max K 0` (`sqrt_normSq0S_ricCovTower_le_curvDerivNorm`,
`curvDerivNorm_zero_eq_sqrt_normSq`) gives `≤ localKernelLocationConstant n α K' · √a`, so
`C = 10 · max (localKernelLocationConstant n (ϱ/10) K') 0`.

*Refute note.* Static flat `ℝⁿ`: `∫ |z - w| dν ≤ |z - p| + √(2na)`, and `√(2n · 100)` is a
constant. `C` depends on `n`, `ϱ`, `K` only; `a ≤ 100` is what keeps `r = √a` bounded. -/
def LimitRowKernelW1OfCurvBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (ϱ K : ℝ), 0 < ϱ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (a : ℝ), a ∈ Ioc (0 : ℝ) 100 →
    Z.T - a ∈ Z.D.carrier → Z.T ∈ Z.D.carrier → ∀ z : Z.M,
    (∀ s ∈ Icc (Z.T - a) Z.T, ∀ w : Z.M,
      riemannianEDistOf (Z.S.base.metric Z.T) z w < ENNReal.ofReal ϱ →
      Real.sqrt (normSq0S (Z.S.base.metric s) w 4 (Z.S.base.rm04 s w)) ≤ K) →
    ∫⁻ w, riemannianEDistOf (Z.S.base.metric (Z.T - a)) z w
        ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T - a) ≤
      riemannianEDistOf (Z.S.base.metric Z.T) z Z.p + ENNReal.ofReal C

/-! ## The closure -/

/-- **(PW-W) over (PW-S) and (LR-W).** For `ϱ`, take `A₀` of (PW-S) at `ϱ`. Given far points,
(PW-S) bounds `|Rm| ≤ K` on `B_T(x', 2ϱ) × [T - 101, T]` eventually; for `d_T(x', z) < ϱ` this
contains `B_T(z, ϱ) × [T - a, T]` (`a ≤ 100`), and (LR-W) gives
`∫ ≤ d_T(z, p) + C < ϱ + R + C`. -/
theorem weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slab
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E)
    (hloc : LimitRowKernelW1OfCurvBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, hA₀⟩ := hslab n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨A₀, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨K, hK⟩ := hA₀ A hA R x' hx'
  rcases le_or_gt ϱ 0 with hϱ | hϱ
  · refine ⟨0, Eventually.of_forall fun j a _ z hz => ?_⟩
    exact absurd hz (not_lt.2 (hϱ.trans ENNReal.toReal_nonneg))
  obtain ⟨C, hC0, hC⟩ := hloc ϱ K hϱ
  refine ⟨ϱ + max R 0 + C, ?_⟩
  have hσ' : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hξ.tendsto_atTop.eventually hK,
    hσ'.eventually (hrows.window_tendsto.eventually_ge_atTop 102), hσ'.eventually hx']
    with j hKj hDj hxj
  set i := L.subsequence (ξ j) with hi
  set Zr := weakBckwdsDevSlabRows hrows L hξ hD j with hZr
  intro a ha z hz
  have hZT : Zr.T = (X i).time := rfl
  have hks := hrows.kernel_start i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T - a ∈ Zr.D.carrier :=
    show (X i).time - a ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith [ha.2], by linarith [ha.1, hσ.1]⟩
  -- the finite distances `d_T(x', z) < ϱ` and `d_T(p, x') ≤ R`
  have hxz : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z <
      ENNReal.ofReal ϱ := by
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z =
        ENNReal.ofReal (weakBckwdsDevDist (X i) (X i).time (x' i) z) :=
      (ENNReal.ofReal_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)).symm
    rw [h1]
    exact (ENNReal.ofReal_lt_ofReal_iff hϱ).2 hz
  have hpx : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (X i).data.basepoint
      (x' i) ≤ ENNReal.ofReal (max R 0) := by
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (X i).data.basepoint
        (x' i) = ENNReal.ofReal
          (weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i)) :=
      (ENNReal.ofReal_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)).symm
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hxj.1.trans (le_max_left _ _))
  -- the curvature bound on `B_T(z, ϱ) × [T - a, T]`
  have hcurv : ∀ s ∈ Icc (Zr.T - a) Zr.T, ∀ w : Zr.M,
      riemannianEDistOf (Zr.S.base.metric Zr.T) z w < ENNReal.ofReal ϱ →
      Real.sqrt (normSq0S (Zr.S.base.metric s) w 4 (Zr.S.base.rm04 s w)) ≤ K := by
    intro s hsI w hw
    have hw' : riemannianEDistOf ((X i).data.S.base.metric (X i).time) z w <
        ENNReal.ofReal ϱ := hw
    have h2 := (riemannianEDistOf_triangle ((X i).data.S.base.metric (X i).time) (x' i) z
      w).trans_lt (ENNReal.add_lt_add hxz hw')
    rw [← ENNReal.ofReal_add hϱ.le hϱ.le] at h2
    have h3 : weakBckwdsDevDist (X i) (X i).time (x' i) w < 2 * ϱ := by
      have h4 := (ENNReal.toReal_lt_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)
        ENNReal.ofReal_ne_top).2 h2
      rw [ENNReal.toReal_ofReal (by linarith)] at h4
      change (riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) w).toReal < _
      linarith
    exact hKj s ⟨by linarith [hsI.1, ha.2, hZT], hsI.2⟩ w h3
  have hmain := hC Y Zr a ⟨by linarith [ha.1, hσ.1], ha.2⟩ hs hT z hcurv
  refine hmain.trans ?_
  -- `d_T(z, p) ≤ d_T(z, x') + d_T(x', p) ≤ ϱ + max R 0`
  have hzp : riemannianEDistOf (Zr.S.base.metric Zr.T) z Zr.p ≤
      ENNReal.ofReal ϱ + ENNReal.ofReal (max R 0) := by
    change riemannianEDistOf ((X i).data.S.base.metric (X i).time) z (X i).data.basepoint ≤ _
    refine (riemannianEDistOf_triangle _ z (x' i) _).trans (add_le_add ?_ ?_)
    · rw [riemannianEDistOf_comm]
      exact hxz.le
    · rw [riemannianEDistOf_comm]
      exact hpx
  rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_add hϱ.le (le_max_right _ _)]
  exact add_le_add hzp le_rfl

/-! ## The child, proved -/

/-- **(LR-W) holds.** -/
theorem limitRowKernelW1OfCurvBound : LimitRowKernelW1OfCurvBoundStatement.{u} E := by
  intro _ ϱ K hϱ
  set nR : ℝ := (Module.finrank ℝ E : ℝ) with hnR
  set K' : ℝ := 100 * (Real.sqrt (nR ^ 4) * max K 0) with hK'
  set α : ℝ := ϱ / 10 with hα
  set C₀ : ℝ := max (RicciFlow.Bamler.Transport.localKernelLocationConstant
    (Module.finrank ℝ E) α K') 0 with hC₀
  refine ⟨10 * C₀, by positivity, ?_⟩
  intro Y Z a ha hs hT z hcurv
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  set r : ℝ := Real.sqrt a with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ha0
  have hr2 : r ^ 2 = a := Real.sq_sqrt ha0.le
  have hr10 : r ≤ 10 := by
    have h := Real.sqrt_le_sqrt ha.2
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hα0 : 0 < α := by positivity
  have hαr : α * r ≤ ϱ := by
    rw [hα]
    have : ϱ / 10 * r ≤ ϱ / 10 * 10 := mul_le_mul_of_nonneg_left hr10 (by positivity)
    linarith
  have hs' : Z.T - r ^ 2 ∈ Z.D.carrier := by rwa [hr2]
  have hRic : ∀ s ∈ Icc (Z.T - r ^ 2) Z.T, ∀ y : Z.M,
      riemannianEDistOf (Z.S.base.metric Z.T) z y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (Z.S.base.metric s) y 2 (metricRicciAt (Z.S.base.metric s) y)) ≤
          K' / r ^ 2 := by
    intro s hsI y hy
    rw [hr2] at hsI
    have hb := hcurv s hsI y (hy.trans_le (ENNReal.ofReal_le_ofReal hαr))
    have h1 := CheegerGromovCompactness.sqrt_normSq0S_ricCovTower_le_curvDerivNorm
      (Z.S.base.metric s) 0 y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at h1
    have h2 : Real.sqrt (normSq0S (Z.S.base.metric s) y 2
        (metricRicciAt (Z.S.base.metric s) y)) ≤ Real.sqrt (nR ^ 4) * max K 0 := by
      refine le_trans h1 ?_
      exact mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    refine h2.trans ?_
    rw [hr2, le_div_iff₀ ha0, hK']
    have hp : 0 ≤ Real.sqrt (nR ^ 4) * max K 0 :=
      mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
    nlinarith [ha.2]
  have hloc := RicciFlow.Bamler.Transport.kernel_worldline_wasserstein_le_on hn Z.flow
    Z.interval Z.K Z.kernel hr0 hα0 hs' hT z hRic
  -- the closed slab `[T - a, T]`
  have hab : Z.T - a < Z.T := by linarith
  have hcar : Icc (Z.T - a) Z.T ⊆ Z.D.carrier := Z.interval.out hs hT
  have hK : IsEvolvingHeatKernel Z.S.base.metric (Z.T - a) Z.T Z.K := Z.kernel _ _ hab hcar
  have hg : MetricFamilyLocallySmoothOn Z.S.base.metric (Z.T - a) Z.T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension hcar
  have hflow : Ioo (Z.T - a) Z.T ⊆ Z.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Z.regular
  have hS := Z.isSolutionOn
  have : PreconnectedSpace Z.M := hK.preconnectedSpace hab
  have hSR : ∀ q ∈ Ioo (Z.T - a) Z.T, ∀ (y : Z.M) (v : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (Z.S.base.metric q) y v v ≤
        deriv (fun q' => (Z.S.base.metric q').inner y v v) q := by
    intro q hq y v
    have hh := (metricDerivAt Z.S hS ⟨q, hflow hq⟩ y v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg le_rfl hab.le le_rfl le_rfl le_rfl
    le_rfl hSR z Z.p
  have hdz : conjugateKernelProbability Z.S.base.metric Z.K hK hab.le le_rfl le_rfl z =
      (Measure.dirac z).toProbabilityMeasure :=
    Subtype.ext (conjugateKernelMeasure_self _ _ _ _)
  have hdp : conjugateKernelProbability Z.S.base.metric Z.K hK hab.le le_rfl le_rfl Z.p =
      (Measure.dirac Z.p).toProbabilityMeasure :=
    Subtype.ext (conjugateKernelMeasure_self _ _ _ _)
  rw [hdz, hdp, riemannianWassersteinOne_dirac_dirac] at hmono
  set g := Z.S.base.metric (Z.T - a) with hgdef
  set νz := conjugateKernelProbability Z.S.base.metric Z.K hK le_rfl hab.le le_rfl z with hνz
  set νp := conjugateKernelProbability Z.S.base.metric Z.K hK le_rfl hab.le le_rfl Z.p with hνp
  have hloc' : (riemannianWassersteinOne g (Measure.dirac z).toProbabilityMeasure νz).toReal ≤
      10 * C₀ := by
    have e : RicciFlow.Analysis.Heat.Evolving.conjugateKernelProbabilityOn Z.S.base.metric Z.K
        Z.kernel Z.interval hs' hT (sub_le_self Z.T (sq_nonneg r)) z = νz := by
      apply Subtype.ext
      change conjugateKernelMeasure Z.S.base.metric Z.K Z.T z (Z.T - r ^ 2) =
        conjugateKernelMeasure Z.S.base.metric Z.K Z.T z (Z.T - a)
      rw [hr2]
    have hloc2 := hloc
    rw [e, hr2, riemannianWassersteinOne_comm] at hloc2
    have hpos := (mul_pos (RicciFlow.Bamler.Transport.localKernelLocationConstant_pos
      (Module.finrank ℝ E) (K := K') hα0) hr0).le
    refine (ENNReal.toReal_le_of_le_ofReal hpos hloc2).trans ?_
    have hCle : RicciFlow.Bamler.Transport.localKernelLocationConstant (Module.finrank ℝ E) α K'
        ≤ C₀ := le_max_left _ _
    have hC0 : 0 ≤ C₀ := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hCle hr0.le, mul_le_mul_of_nonneg_left hr10 hC0]
  have hL : ∫⁻ w, riemannianEDistOf g z w
      ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T - a) =
      riemannianWassersteinOne g (Measure.dirac z).toProbabilityMeasure νp := by
    have : BorelSpace Z.M := borelSpace_borelOf Z.M
    let : PseudoMetricSpace Z.M := g.toPseudoMetricSpace
    exact (ProbabilityMeasure.wassersteinOne_dirac z νp).symm
  rw [hL]
  have hfin : riemannianEDistOf (Z.S.base.metric Z.T) z Z.p ≠ ⊤ :=
    DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.le_ofReal_iff_toReal_le (riemannianWassersteinOne_ne_top _ _ _)
      (add_nonneg ENNReal.toReal_nonneg (by positivity))]
  have t1 := riemannianWassersteinOne_toReal_triangle g (Measure.dirac z).toProbabilityMeasure
    νz νp
  have hmono' : (riemannianWassersteinOne g νz νp).toReal ≤
      (riemannianEDistOf (Z.S.base.metric Z.T) z Z.p).toReal := hmono
  linarith

/-- **(PW-W) over (PW-S) alone.** -/
theorem weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slabOnly
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slab hslab limitRowKernelW1OfCurvBound

end RicciFlow.Bamler.Structure
