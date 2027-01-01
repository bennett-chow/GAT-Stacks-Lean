/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.LogSobolevFour
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.LowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EntropyBounds

/-!
# Four-dimensional entropy bounds

The critical logarithmic Sobolev inequality gives a real lower bound for the
actual W functional and smooth μ infimum, uniformly over bounded positive
scales. Dimension-general μ monotonicity transports it along a closed
four-dimensional Ricci flow. All densities and metric volumes are the canonical
ones in the pinned geometry library.

Source: Chow et al., *The Ricci Flow: Techniques and Applications, Part I*,
`MSM135/tex/chapters/chapter6.tex`, lemma `notes_and_commentary:lbl608`,
inequality `notes_and_commentary:lbl610`, and entropy monotonicity theorem
`notes_and_commentary:lbl561`, equation `notes_and_commentary:lbl563`.
-/

open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open MeasureTheory Set

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev
open scoped _root_.Manifold ContDiff ENNReal

private local instance instMeasurableSpaceEntropy
    {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance instBorelSpaceEntropy
    {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- A compact four-metric has W entropy bounded below uniformly over bounded positive scales. -/
theorem w_fixed_lower_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 4)
    (tauMax : Real) :
    ∃ B : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {v : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ v ->
        (∀ x : M, 0 < v x) ->
        (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ->
        B ≤
          wFunctional (riemannianVolumeMeasure I M g) 4 tau
            (fun x => metricScalarAt (I := I) (M := M) g x)
            (fun x =>
              g.inner x
                (gradientFun (I := I) g
                  (perelmanPotential 4 tau (fun y => v y * v y)) x)
                (gradientFun (I := I) g
                  (perelmanPotential 4 tau (fun y => v y * v y)) x))
            (perelmanPotential 4 tau (fun y => v y * v y)) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let R : M -> Real := fun x => metricScalarAt (I := I) (M := M) g x
  have hRcont : Continuous R := by
    simpa only [R] using (metricScalar_smooth (I := I) (M := M) g).continuous
  obtain ⟨K, hK⟩ := (isCompact_range hRcont.abs).bddAbove
  let K0 := max 0 K
  have hK0 : 0 ≤ K0 := le_max_left 0 K
  have hRlower (x : M) : -K0 ≤ R x := by
    have habs : |R x| ≤ K := hK ⟨x, rfl⟩
    have habs0 : |R x| ≤ K0 := habs.trans (le_max_right 0 K)
    exact (abs_le.mp habs0).1
  obtain ⟨L, hLog⟩ := logSobolev_closed_four (I := I) (M := M) g hdim tauMax
  refine ⟨-tauMax * K0 - L - ((4 : Real) / 2) *
      Real.log (4 * Real.pi) - 4, ?_⟩
  intro tau htau v hv hpos hmass
  have htau0 : 0 < tau := htau.1
  have htau_le : tau ≤ tauMax := htau.2
  have hmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [μ] using hmass
  let energy : M -> Real := fun x =>
    g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x)
  let entropy : M -> Real := fun x => v x ^ 2 * Real.log (v x ^ 2)
  let A : Real := ∫ x, energy x ∂μ
  let S : Real := ∫ x, R x * v x ^ 2 ∂μ
  let Ent : Real := ∫ x, entropy x ∂μ
  have henergy0 (x : M) : 0 ≤ energy x := by
    by_cases hzero : gradFun (I := I) g v x = 0
    · change 0 ≤ g.inner x
        (gradFun (I := I) g v x) (gradFun (I := I) g v x)
      rw [hzero]
      simpa only [map_zero] using (le_refl (0 : Real))
    · exact (g.pos x (gradFun (I := I) g v x) hzero).le
  have hA0 : 0 ≤ A := integral_nonneg henergy0
  have henergy_cont : Continuous energy := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨_, hv⟩) (gradG (I := I) g ⟨_, hv⟩)
    exact hinner.congr (fun _ => rfl)
  have hv2cont : Continuous (fun x => v x ^ 2) := hv.continuous.pow 2
  have hR2cont : Continuous (fun x => R x * v x ^ 2) := hRcont.mul hv2cont
  have hentcont : Continuous entropy := by
    have hlogv2 : Continuous (fun x => Real.log (v x ^ 2)) :=
      hv2cont.log fun x => pow_ne_zero 2 (hpos x).ne'
    exact hv2cont.mul hlogv2
  have henergy_int : Integrable energy μ :=
    henergy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv2int : Integrable (fun x => v x ^ 2) μ :=
    hv2cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR2int : Integrable (fun x => R x * v x ^ 2) μ :=
    hR2cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hentint : Integrable entropy μ :=
    hentcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS0 : -K0 ≤ S := by
    have hnegint : Integrable (fun x => (-K0) * v x ^ 2) μ := hv2int.const_mul _
    have hmono :
        (∫ x, (-K0) * v x ^ 2 ∂μ) ≤ ∫ x, R x * v x ^ 2 ∂μ := by
      exact integral_mono hnegint hR2int fun x =>
        mul_le_mul_of_nonneg_right (hRlower x) (sq_nonneg (v x))
    change -K0 ≤ ∫ x, R x * v x ^ 2 ∂μ
    calc
      -K0 = ∫ x, (-K0) * v x ^ 2 ∂μ := by
        rw [integral_const_mul, hmass']
        ring
      _ ≤ ∫ x, R x * v x ^ 2 ∂μ := hmono
  have hscaledS : -tauMax * K0 ≤ tau * S := by
    calc
      -tauMax * K0 ≤ -tau * K0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr htau_le) hK0]
      _ ≤ tau * S := by
        simpa only [mul_neg, mul_one, neg_mul] using
          mul_le_mul_of_nonneg_left hS0 htau0.le
  have hLog' := hLog htau hv hpos hmass
  change Ent ≤ 2 * tau * A - ((4 : Real) / 2) * Real.log tau + L at hLog'
  have hW :
      wFunctional μ 4 tau R
          (fun x =>
            g.inner x
              (gradientFun (I := I) g
                (perelmanPotential 4 tau (fun y => v y * v y)) x)
              (gradientFun (I := I) g
                (perelmanPotential 4 tau (fun y => v y * v y)) x))
          (perelmanPotential 4 tau (fun y => v y * v y)) =
        4 * tau * A + tau * S - Ent +
          (Real.log (perelmanDensityPrefactor 4 tau) - 4) := by
    rw [w_square_form μ g 4 htau0 R hv hpos]
    calc
      (∫ x,
          4 * tau * g.inner x
              (gradientFun (I := I) g v x)
              (gradientFun (I := I) g v x) +
            tau * R x * (v x * v x) -
            (v x * v x) * Real.log (v x * v x) +
            (Real.log (perelmanDensityPrefactor 4 tau) - (4 : Real)) *
              (v x * v x) ∂μ) =
          ∫ x,
            (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x +
              (Real.log (perelmanDensityPrefactor 4 tau) - 4) * v x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [energy, entropy, gradient_eq_gradFun, pow_two]
        ring
      _ = 4 * tau * A + tau * S - Ent +
          (Real.log (perelmanDensityPrefactor 4 tau) - 4) := by
        let c := Real.log (perelmanDensityPrefactor 4 tau) - 4
        have hdir : Integrable (fun x => (4 * tau) * energy x) μ :=
          henergy_int.const_mul _
        have hscal : Integrable (fun x => tau * (R x * v x ^ 2)) μ :=
          hR2int.const_mul _
        have hnorm : Integrable (fun x => c * v x ^ 2) μ :=
          hv2int.const_mul _
        calc
          (∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x +
              c * v x ^ 2 ∂μ) =
              (∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x ∂μ) +
                ∫ x, c * v x ^ 2 ∂μ := by
            exact integral_add ((hdir.add hscal).sub hentint) hnorm
          _ = ((∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) ∂μ) -
                ∫ x, entropy x ∂μ) + ∫ x, c * v x ^ 2 ∂μ := by
            congr 1
            simpa only [Pi.add_apply] using
              (integral_sub (hdir.add hscal) hentint)
          _ = (((∫ x, (4 * tau) * energy x ∂μ) +
                  ∫ x, tau * (R x * v x ^ 2) ∂μ) -
                ∫ x, entropy x ∂μ) + ∫ x, c * v x ^ 2 ∂μ := by
            rw [integral_add hdir hscal]
          _ = 4 * tau * A + tau * S - Ent +
              (Real.log (perelmanDensityPrefactor 4 tau) - 4) := by
            dsimp only [A, S, Ent, c]
            rw [integral_const_mul, integral_const_mul, integral_const_mul, hmass']
            ring
  have hpref := log_prefactor 4 htau0
  have hbase : (4 * Real.pi : Real) ≠ 0 :=
    (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [show 4 * Real.pi * tau = (4 * Real.pi) * tau by ring,
    Real.log_mul hbase htau0.ne'] at hpref
  norm_num at hpref
  change -tauMax * K0 - L - ((4 : Real) / 2) * Real.log (4 * Real.pi) - 4 ≤
    wFunctional μ 4 tau R
      (fun x =>
        g.inner x
          (gradientFun (I := I) g
            (perelmanPotential 4 tau (fun y => v y * v y)) x)
          (gradientFun (I := I) g
            (perelmanPotential 4 tau (fun y => v y * v y)) x))
      (perelmanPotential 4 tau (fun y => v y * v y))
  rw [hW, hpref]
  nlinarith [mul_nonneg htau0.le hA0]

/-- The same dimension-four entropy bound for every smooth positive unit-mass density. -/
theorem w_density_lower_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 4)
    (tauMax : Real) :
    ∃ B : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        (∀ x : M, 0 < u x) ->
        (∫ x, u x ∂(riemannianVolumeMeasure I M g)) = 1 ->
        B ≤
          wFunctional (riemannianVolumeMeasure I M g) 4 tau
            (fun x => metricScalarAt (I := I) (M := M) g x)
            (fun x =>
              g.inner x
                (gradientFun (I := I) g (perelmanPotential 4 tau u) x)
                (gradientFun (I := I) g (perelmanPotential 4 tau u) x))
            (perelmanPotential 4 tau u) := by
  obtain ⟨B, hB⟩ := w_fixed_lower_four (I := I) (M := M) g hdim tauMax
  refine ⟨B, ?_⟩
  intro tau htau u hu hpos hmass
  let v : M -> Real := fun x => Real.sqrt (u x)
  have hv : ContMDiff I 𝓘(Real, Real) ∞ v := by
    intro x
    have hsqrt : ContMDiffAt 𝓘(Real, Real) 𝓘(Real, Real) ∞ Real.sqrt (u x) :=
      (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt
    exact hsqrt.comp x (hu x)
  have hvpos (x : M) : 0 < v x := Real.sqrt_pos.2 (hpos x)
  have hv_sq (x : M) : v x * v x = u x := by
    change Real.sqrt (u x) * Real.sqrt (u x) = u x
    exact Real.mul_self_sqrt (hpos x).le
  have hmassv :
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 := by
    calc
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) =
          ∫ x, u x ∂(riemannianVolumeMeasure I M g) := by
        apply integral_congr_ae
        filter_upwards with x
        simpa only [pow_two] using hv_sq x
      _ = 1 := hmass
  have hbound := hB htau hv hvpos hmassv
  have huv : (fun x => v x * v x) = u := funext hv_sq
  simpa only [huv] using hbound

end

end DifferentialGeometry.PDE.RicciFlow.Entropy

namespace DifferentialGeometry.PDE.RicciFlow.Entropy
open MeasureTheory Set Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Perelman.CanonicalNeighborhood.FiniteHorn
open scoped _root_.Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The dimension-four smooth entropy infimum has one real lower bound over
all bounded positive scales, including scales approaching zero. -/
theorem muSmooth_lower_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (tauMax : ℝ) :
    ∃ L : ℝ, ∀ τ ∈ Ioc (0 : ℝ) tauMax, (L : EReal) ≤ muSmooth g τ := by
  obtain ⟨L, hL⟩ := w_fixed_lower_four g hdim tauMax
  refine ⟨L, fun τ hτ => ?_⟩
  unfold muSmooth
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hp => ?_
  apply EReal.coe_le_coe
  rw [entropyValue_eq_wFunctional g hτ.1 w hw hp, hdim]
  simpa only [Geometry.Connection.gradient_eq_gradFun] using hL hτ hw hp w.normalized

private theorem muSmooth_le_flowW
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) {θ : ℝ} (hθ : 0 < θ) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hpos : ∀ x : M, 0 < v x)
    (hmass : (∫ x, v x ∂riemannianVolumeMeasure I M (S.base.metric t)) = 1) :
    muSmooth (S.base.metric t) θ ≤ (flowW S t θ v : EReal) := by
  let u : M → ℝ := fun x => Real.sqrt (v x)
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    intro x
    exact ((Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt).comp x (hv x)
  have hup (x : M) : 0 < u x := Real.sqrt_pos.mpr (hpos x)
  have husq (x : M) : u x ^ 2 = v x := Real.sq_sqrt (hpos x).le
  have humass : (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M (S.base.metric t)) = 1 := by
    simpa only [husq] using hmass
  obtain ⟨w, hw⟩ := exists_entropyTest_of_contMDiff (S.base.metric t) hu hup humass
  have hwu : ContMDiff I 𝓘(ℝ, ℝ) ∞ w.value := hw ▸ hu
  have hwp : ∀ x, 0 < w.value x := hw ▸ hup
  have hh : muSmooth (S.base.metric t) θ ≤ (entropyValue (S.base.metric t) θ w : EReal) :=
    iInf_le_of_le w (iInf_le_of_le hwu (iInf_le _ hwp))
  apply hh.trans_eq
  congr 1
  rw [entropyValue_eq_wFunctional _ hθ w hwu hwp]
  have huv : (fun x => w.value x * w.value x) = v := by
    funext x
    rw [hw, ← pow_two, husq]
  rw [huv]
  rfl

/-- Actual compact four-dimensional Ricci flow has a uniform W lower bound
away from its initial time and below any fixed positive spatial scale. -/
theorem flowW_uniform_lower_four
    {Tmax : ℝ} (hTmax : 0 < Tmax)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 4)
    (ρ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, ∀ t : RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 Tmax hTmax),
      a ≤ (t : ℝ) → ∀ θ : ℝ, 0 < θ → θ ≤ ρ ^ 2 → ∀ v : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ v → (∀ x : M, 0 < v x) →
      (∫ x, v x ∂riemannianVolumeMeasure I M (S.base.metric (t : ℝ))) = 1 →
      L ≤ flowW S (t : ℝ) θ v := by
  obtain ⟨L, hL⟩ := muSmooth_lower_four (S.base.metric (a / 2)) hdim (ρ ^ 2 + Tmax + 1)
  refine ⟨L, fun t hta θ hθ hθρ v hv hp hm => ?_⟩
  have hat : a / 2 ≤ (t : ℝ) := (half_lt_self ha).le.trans hta
  have hreg : Icc (a / 2) (t : ℝ) ⊆ (RealTimeInterval.closedOpen 0 Tmax hTmax).regular := by
    intro s hs
    exact ⟨(half_pos ha).trans_le hs.1, hs.2.trans_lt t.2.2⟩
  have hτ : θ + (t : ℝ) - a / 2 ∈ Ioc (0 : ℝ) (ρ ^ 2 + Tmax + 1) := by
    constructor <;> linarith [t.2.2]
  have hmono := mu_monotone S hS (by omega : 2 ≤ Module.finrank ℝ E) hat hreg hθ
  exact_mod_cast (hL _ hτ).trans (hmono.trans (muSmooth_le_flowW S t hθ hv hp hm))
end DifferentialGeometry.PDE.RicciFlow.Entropy
