/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedEarlierMass

/-! # A uniform positive small-ball probability from finite original tube tests -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Transport Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- A fixed short time works for all stages with the stated local curvature,
radius and covering constants. The original anchor and sample times may occur
on either side of one another. -/
theorem exists_uniform_original_sample_mass {u₀ η : ℝ} (hη : 0 < η) (hneg : u₀ + η < 0)
    {ι : Type v} (I : Finset ι) {q r ρ K A : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℝ≥0∞, 0 < m ∧ ∀ (j : ℕ) (c s : physicalWindow j)
      (x : S.Space) (z : ι → S.Space) (U : Set S.Space),
      |(c : ℝ)-u₀| ≤ δ → |(s : ℝ)-u₀| ≤ δ →
      1 / 2 ≤ ((B.measures j).probability c).toMeasure.real U →
      (∀ t : physicalWindow j, |(t : ℝ)-u₀| ≤ η →
        U ⊆ ⋃ i ∈ I, riemannianBallOf (M := S.Space)
          (R.physicalMetricFamily (B.index j) t) (z i) (q/4)) →
      (∀ t : physicalWindow j, |(t : ℝ)-u₀| ≤ η → ∀ i ∈ I,
        (riemannianEDistOf (R.physicalMetricFamily (B.index j) t) x (z i)).toReal + q/2 ≤ A) →
      (∀ t : physicalWindow j, |(t : ℝ)-u₀| ≤ η →
        ENNReal.ofReal ρ < curvatureRadius (B.originalSolution j) x t) →
      (∀ t : physicalWindow j, |(t : ℝ)-u₀| ≤ η → ∀ i ∈ I, ∀ v : ℝ, |v-u₀| ≤ η → ∀ y,
        riemannianEDistOf (R.physicalMetricFamily (B.index j) t) (z i) y < ENNReal.ofReal (2*q) →
        curvDerivNorm 0 (R.physicalMetricFamily (B.index j) v) y ≤ (q^2)⁻¹ ∧
        curvDerivNorm 1 (R.physicalMetricFamily (B.index j) v) y ≤ K) →
      m ≤ ((B.measures j).probability s).toMeasure
        (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) s) x r) := by
  let b := 1/(8*((I.card : ℝ)+1))
  have hb : 0 < b := by dsimp only [b]; positivity
  let H := localKernelLocationConstant 4 1 1
  have hH : 0 < H := localKernelLocationConstant_pos 4 (by norm_num)
  obtain ⟨L,hL,hLtest⟩ := B.exists_later_mass_of_original_cover.{u,v} 1 K
  obtain ⟨d,_,hpos,hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h6 : Tendsto (fun n => 6*d n) atTop (𝓝 0) := by simpa using hd.const_mul 6
  have hLlim : Tendsto (fun n => L/q^2*(6*d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h6.const_mul (L/q^2)
  have h64 : Tendsto (fun n => 64*d n) atTop (𝓝 0) := by simpa using hd.const_mul 64
  have hsqrt : Tendsto (fun n => 2*H*Real.sqrt (4*d n)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => 4*d n) atTop (𝓝 0) := by simpa using hd.const_mul 4
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp h4).const_mul (2*H))
  obtain ⟨n,hη',hunit,hscale,hcost,hρ',hsize⟩ :=
    ((h6.eventually_lt_const hη).and ((h6.eventually_lt_const zero_lt_one).and
      ((h6.eventually_lt_const (sq_pos_of_pos hq)).and ((hLlim.eventually_lt_const hb).and
      ((h64.eventually_lt_const (sq_pos_of_pos hρ)).and (hsqrt.eventually_lt_const hr)))))).exists
  let δ := d n
  have hδ : 0 < δ := hpos n
  let τ := 4*δ
  have hτ : 0 < τ := by positivity
  refine ⟨δ,hδ,ENNReal.ofReal (gaussianProfile (-(A/Real.sqrt τ))) * ENNReal.ofReal b,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gaussianProfile_mem_Ioo _).1).ne'
      (ENNReal.ofReal_pos.mpr hb).ne',?_⟩
  intro j c s x z U hc hs hmass hcover hdist hrad hcurv
  have hc' := abs_le.mp hc
  have hs' := abs_le.mp hs
  have he : 6*δ < η := hη'
  have hlate : (s : ℝ)+τ < 0 := by dsimp only [τ]; linarith [hs'.2]
  let t : physicalWindow j := ⟨(s : ℝ)+τ, lt_trans s.2.1 (lt_add_of_pos_right _ hτ),hlate.le⟩
  have ht : (t : ℝ) = (s : ℝ)+4*δ := rfl
  have hst : s < t := lt_add_of_pos_right _ hτ
  have hct : c < t := by change (c : ℝ) < t; rw [ht]; linarith [hc'.2,hs'.1]
  have hw : |(t : ℝ)-u₀| ≤ η := by rw [ht,abs_le]; constructor <;> linarith [hs'.1,hs'.2]
  have hbuf v (hv : v ∈ Icc (c : ℝ) (t : ℝ)) : |v-u₀| ≤ η := by
    rw [abs_le]
    constructor <;> linarith [hv.1,hv.2,hc'.1,(abs_le.mp hw).2]
  have hlength : (t : ℝ)-c ≤ 6*δ := by rw [ht]; linarith [hs'.2,hc'.1]
  have hq_sq : q^2 ≤ 1 := by nlinarith [sq_nonneg (1-q),mul_nonneg hq.le (sub_nonneg.mpr hq₁)]
  obtain ⟨i,hi,hm⟩ := hLtest j c t hct hlate I z hq (by simpa using hlength.trans hscale.le)
    ((mul_le_mul_of_nonneg_left hlength (by positivity)).trans hcost.le)
    U hmass (hcover t hw) (fun i hi v hv y hy => (hcurv t hw i hi v (hbuf v hv) y hy).1)
    (fun i hi v hv y hy => by
      have hsub := ENNReal.ofReal_le_ofReal (show q/2 ≤ 2*q by linarith)
      have hbnd := (hcurv t hw i hi v (hbuf v ⟨hv.1.le,hv.2.le⟩) y (hy.trans_le hsub)).2
      apply hbnd.trans
      have hx := Real.sqrt_le_iff.mpr (show 0 ≤ (1 : ℝ) ∧ v-c ≤ 1^2 from
        ⟨zero_le_one, by linarith [hv.2,(show 6*δ < 1 from hunit)]⟩)
      have hprod : q^2 * Real.sqrt (v-c) ≤ 1 := by
        simpa using mul_le_mul hq_sq hx (Real.sqrt_nonneg _) zero_le_one
      exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hq) (Real.sqrt_pos.mpr (sub_pos.mpr hv.1)))).mpr
        (by simpa using mul_le_mul_of_nonneg_left hprod hK))
  have heq : (t : ℝ)-s = τ := by change ((s : ℝ)+τ)-s = τ; ring
  apply B.earlier_mass_of_later_original_ball j s t hst hlate x (z i) hr hρ hτ
    heq.ge _ _ (hrad t hw) (hdist t hw i hi) hA hm
  · rw [heq]
    exact hsize.le
  · rw [heq]
    change 16*(4*δ) ≤ ρ^2
    linarith only [show 64*δ < ρ^2 from hρ']

end BryantBlueprint.PhysicalSourceSlabs
