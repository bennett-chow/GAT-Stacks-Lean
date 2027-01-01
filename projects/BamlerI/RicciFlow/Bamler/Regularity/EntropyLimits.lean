/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Convergence.IntegralLowerSemicontinuity
import RicciFlow.MeasureTheory.Information.ShiftedEntropy
import RicciFlow.Topology.Order.ShiftedLiminf

/-!
# One-sided entropy limits

ER-ENTROPY-liminf, EntropyRevision iteration136, lem:entropy-liminf.
The actual pointed convergence adapter produces the entropy lower bound.
EReal preserves divergent positive tails; finite entropy assumptions are explicit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported

universe u uE uH
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.term k).M := borel (X.term k).M
private local instance (k : ℕ) : BorelSpace (X.term k).M := ⟨rfl⟩


/-- The global potential lower bound passes to the actual positive local limit. -/
theorem potential_limit_lower_bound
    {Y : Type*} [TopologicalSpace Y] {u : ℕ → Y → ℝ} {v F : Y → ℝ}
    (c C : ℝ) (hconv : TendstoLocallyUniformly u v atTop)
    (hu : ∀ k x, u k x ≤ Real.exp (C - c))
    (hveq : ∀ x, v x = Real.exp (-c - F x)) : ∀ x, -C ≤ F x := by
  intro x
  have hlim : v x ≤ Real.exp (C - c) :=
    le_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (Eventually.of_forall fun k => hu k x)
  rw [hveq x] at hlim
  have hh := Real.exp_le_exp.mp hlim
  linarith

/-- Shifted entropy is lower semicontinuous under actual pointed metric convergence.
The nonnegative integral is extended-valued; no positive-tail hypothesis is used. -/
theorem FlowMetricConvergenceData.shifted_entropy_liminf
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (beta psi : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt beta psi)
    (t : ℝ) (ht : t ∈ Icc beta psi)
    (u f : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (v F : P.M → ℝ)
    (c C : ℝ) (hu : ∀ k, Measurable (u k)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly (fun k y => u k (Phi.map (co.φ k) y)) v atTop)
    (hueq : ∀ k x, u k x = Real.exp (-c - f k x))
    (hveq : ∀ x, v x = Real.exp (-c - F x))
    (hbound : ∀ k x, -C ≤ f k x) :
    (∫⁻ x, ENNReal.ofReal ((F x + C) * v x)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ≤
    liminf (fun k => ∫⁻ x, ENNReal.ofReal ((f k x + C) * u k x)
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t))
      atTop := by
  have hurange : ∀ k x, u k x ∈ Icc 0 (Real.exp (C - c)) := by
    intro k x
    rw [hueq k x]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith [hbound k x])⟩
  have htransform := tendstoLocallyUniformly_shiftedEntropyDensity c C hconv
    (fun k x => hurange k (Phi.map (co.φ k) x))
  have hh := co.lintegral_density_le_liminf Phi R bf hSrc hTgt beta psi t ht
    (fun k x => shiftedEntropyDensity c C (u k x))
    (fun x => shiftedEntropyDensity c C (v x))
    (fun k => (continuous_shiftedEntropyDensity c C).measurable.comp (hu k))
    ((continuous_shiftedEntropyDensity c C).comp hv) htransform
  have hseq (k) (x) : shiftedEntropyDensity c C (u k x) = (f k x + C) * u k x := by
    rw [hueq k x, shiftedEntropyDensity_eq]
  have hlim (x) : shiftedEntropyDensity c C (v x) = (F x + C) * v x := by
    rw [hveq x, shiftedEntropyDensity_eq]
  simpa only [hseq, hlim] using hh

/-- Finite real entropies satisfy the source lower bound, with an extended-real liminf
so that a sequence diverging to positive infinity remains correctly represented. -/
theorem FlowMetricConvergenceData.entropy_liminf
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (beta psi : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt beta psi)
    (t : ℝ) (ht : t ∈ Icc beta psi)
    (u f : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (v F : P.M → ℝ)
    (c C : ℝ) (hu : ∀ k, Measurable (u k)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly (fun k y => u k (Phi.map (co.φ k) y)) v atTop)
    (hueq : ∀ k x, u k x = Real.exp (-c - f k x))
    (hveq : ∀ x, v x = Real.exp (-c - F x))
    (hbound : ∀ k x, -C ≤ f k x)
    (hui : ∀ k, Integrable (u k)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (hfi : ∀ k, Integrable (fun x => f k x * u k x)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (humass : ∀ k, (∫ x, u k x ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) = 1)
    (hvi : Integrable v (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)))
    (hFi : Integrable (fun x => F x * v x)
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)))
    (hvmass : (∫ x, v x ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) = 1) :
    (((∫ x, F x * v x ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) : ℝ) : EReal) ≤
    liminf (fun k => (((∫ x, f k x * u k x
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) : ℝ) : EReal)) atTop := by
  have hnn (k) (x) : 0 ≤ (f k x + C) * u k x := by
    rw [hueq k x]
    exact mul_nonneg (by linarith [hbound k x]) (Real.exp_pos _).le
  have hFb := potential_limit_lower_bound c C hconv
    (fun k x => by
      rw [hueq]
      exact Real.exp_le_exp.mpr (by linarith [hbound k (Phi.map (co.φ k) x)])) hveq
  have hnlim (x) : 0 ≤ (F x + C) * v x := by
    rw [hveq]
    exact mul_nonneg (by linarith [hFb x]) (Real.exp_pos _).le
  have h := co.shifted_entropy_liminf Phi R bf hSrc hTgt beta psi t ht
    u f v F c C hu hv hconv hueq hveq hbound
  rw [lintegral_shifted_potential_eq _ v F C hvi hFi hvmass hnlim] at h
  simp_rw [lintegral_shifted_potential_eq _ _ _ C (hui _) (hfi _) (humass _) (hnn _)] at h
  exact Filter.ereal_le_liminf_of_ofReal_add_le_liminf
    (fun k => integral_potential_add_nonneg _ _ _ C (hui k) (hfi k) (humass k) (hnn k)) h
/-- The normalized shifted-integral representation of entropy obeys the lower bound
also when the limiting positive entropy is infinite. For a probability limit,
the left side is exactly its extended potential entropy. -/
theorem FlowMetricConvergenceData.entropy_liminf_extended
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (beta psi : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt beta psi)
    (t : ℝ) (ht : t ∈ Icc beta psi)
    (u f : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (v F : P.M → ℝ)
    (c C : ℝ) (hu : ∀ k, Measurable (u k)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly (fun k y => u k (Phi.map (co.φ k) y)) v atTop)
    (hueq : ∀ k x, u k x = Real.exp (-c - f k x))
    (hveq : ∀ x, v x = Real.exp (-c - F x))
    (hbound : ∀ k x, -C ≤ f k x)
    (hui : ∀ k, Integrable (u k)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (hfi : ∀ k, Integrable (fun x => f k x * u k x)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (humass : ∀ k, (∫ x, u k x ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) = 1)
 :
    ((∫⁻ x, ENNReal.ofReal ((F x + C) * v x)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) : EReal) - (C : EReal) ≤
    liminf (fun k => (((∫ x, f k x * u k x
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) : ℝ) : EReal)) atTop := by
  have hnn (k) (x) : 0 ≤ (f k x + C) * u k x := by
    rw [hueq k x]
    exact mul_nonneg (by linarith [hbound k x]) (Real.exp_pos _).le
  have h := co.shifted_entropy_liminf Phi R bf hSrc hTgt beta psi t ht
    u f v F c C hu hv hconv hueq hveq hbound
  simp_rw [lintegral_shifted_potential_eq _ _ _ C (hui _) (hfi _) (humass _) (hnn _)] at h
  exact Filter.ereal_sub_le_liminf_of_le_shifted_liminf
    (fun k => integral_potential_add_nonneg _ _ _ C (hui k) (hfi k) (humass k) (hnn k)) h

end DifferentialGeometry.CheegerGromovCompactness
