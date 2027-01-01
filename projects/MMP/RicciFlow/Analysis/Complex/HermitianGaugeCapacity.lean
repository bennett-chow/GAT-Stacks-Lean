/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.UniformCrossingCapacity
/-! The complete fixed smooth Hermitian-gauge capacity statement family. -/

noncomputable section
open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.MixedLogCapacity
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

namespace DifferentialGeometry.ComplexDifferential.HermitianGaugeCapacity

/-- The EXISTING divisor profiles with the actual fixed Hermitian weights. -/
def gaugeCut (n : ℕ) (s : Finset (Fin (n + 2)))
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (χ : Model (n + 2) → ℝ)
    (k : ℕ) (x : Model (n + 2)) : ℝ :=
  χ x * ∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x

/-- Error against the SAME original spatial bump, which may meet every divisor. -/
def gaugeError (n : ℕ) (s : Finset (Fin (n + 2)))
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (x : Model (n + 2)) : ℝ :=
  gaugeCut n s φ (localCut n r hr) k x - localCut n r hr x

/-- Compact smooth data PRODUCE the comparison and energy constants; the weights
need not be psh or normalized to make their negative logarithms nonnegative. -/
def GaugeBoundsContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ), 0 < r → r < R → R ≤ 1/2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ φ : Fin (n + 2) → Model (n + 2) → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (φ i) Ω) →
  ∃ M D : ℝ, 0 < M ∧ 0 < D ∧
    ∀ (i : Fin (n + 2)) (x : Model (n + 2)), x ∈ Metric.closedBall 0 r →
      |φ i x| ≤ M ∧
      Real.exp (-M) * Complex.normSq (coord n i x) ≤ weightedNorm (coord n i) (φ i) x ∧
      weightedNorm (coord n i) (φ i) x ≤ Real.exp M * Complex.normSq (coord n i x) ∧
      (coord n i x ≠ 0 →
        logLimit (coord n i) (φ i) x = φ i x + logLimit (coord n i) (fun _ => 0) x) ∧
      (∀ T : RealForm (n + 2) (2 * (n + 1)), PositiveWeight T →
        weightedPair T (fderiv ℝ (φ i) x) (fderiv ℝ (φ i) x) ≤
          D * weightedTrace T (omega (n + 2)))

/-- Actual unit/frame covariance and zero-gauge compatibility; the sign of the
weight change is the native plus-log-norm sign, not an informal frame convention. -/
def FrameContract : Prop :=
  (∀ (n : ℕ) (s : Finset (Fin (n + 2))) (χ : Model (n + 2) → ℝ) (k : ℕ),
    gaugeCut n s (fun _ _ => 0) χ k = crossingCut n s χ k) ∧
  (∀ (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (φ : Fin (n + 2) → Model (n + 2) → ℝ),
    (∀ i, ContDiffOn ℝ ∞ (φ i) Ω) →
    ∀ a : Fin (n + 2) → Model (n + 2) → ℂ,
      (∀ i, ContDiffOn ℂ ∞ (a i) Ω) →
      (∀ i x, x ∈ (Ω : Set (Model (n + 2))) → a i x ≠ 0) →
    ∀ χ : Model (n + 2) → ℝ, tsupport χ ⊆ (Ω : Set (Model (n + 2))) →
      (∀ i, ContDiffOn ℝ ∞ (fun x => φ i x + Real.log (Complex.normSq (a i x))) Ω) ∧
      (∀ i x, x ∈ (Ω : Set (Model (n + 2))) →
        weightedNorm (fun y => a i y * coord n i y)
          (fun y => φ i y + Real.log (Complex.normSq (a i y))) x =
            weightedNorm (coord n i) (φ i) x) ∧
      (∀ i x, x ∈ (Ω : Set (Model (n + 2))) →
        ddC (fun y => φ i y + Real.log (Complex.normSq (a i y))) x = ddC (φ i) x) ∧
      (∀ k : ℕ, (fun x => χ x * ∏ i ∈ s,
        divisorProfile (fun y => a i y * coord n i y)
          (fun y => φ i y + Real.log (Complex.normSq (a i y))) ((k : ℝ) + 1) x) =
            gaugeCut n s φ χ k))

/-- The gauge and containing domain are fixed BEFORE every potential tuple,
component selection and C0 bound. No raw logarithmic energy is an input. -/
def MixedGaugeContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1/2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ φ : Fin (n + 2) → Model (n + 2) → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (φ i) Ω) →
  ∃ C : ℝ, 0 < C ∧ ∀ s : Finset (Fin (n + 2)),
    (∀ k, ContDiff ℝ ∞ (gaugeCut n s φ (localCut n r hr) k) ∧
      HasCompactSupport (gaugeCut n s φ (localCut n r hr) k) ∧
      tsupport (gaugeCut n s φ (localCut n r hr) k) ⊆
        Metric.closedBall (0 : Model (n + 2)) r ∩
          (regularSet n Ω s : Set (Model (n + 2)))) ∧
    (∀ k x, 0 ≤ gaugeCut n s φ (localCut n r hr) k x ∧
      gaugeCut n s φ (localCut n r hr) k x ≤ localCut n r hr x) ∧
    (∀ K : Set (Model (n + 2)), IsCompact K →
      K ⊆ (regularSet n Ω s : Set (Model (n + 2))) →
      ∀ᶠ k in atTop, ∀ x ∈ K, gaugeCut n s φ (localCut n r hr) k x = localCut n r hr x) ∧
    (∀ (u : Fin (n + 2) → Model (n + 2) → ℝ) (A : Fin (n + 2) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R u A →
      (∀ k, Integrable (fun x => gaugeError n s φ r hr k x ^ 2 *
          MixedLogMass.density u x) volume ∧
        0 ≤ (∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) ∧
        (∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) ≤
          C / ((k : ℝ) + 1) * ∏ j, A j) ∧
      Tendsto (fun k => ∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x)
        atTop (𝓝 0)) ∧
    (∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R v A →
      (∀ k, Integrable (weightedEnergy (energyWeight v) (gaugeError n s φ r hr k)) volume ∧
        0 ≤ (∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x) ∧
        (∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x) ≤
          C / ((k : ℝ) + 1) * ∏ j, A j) ∧
      Tendsto (fun k => ∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x)
        atTop (𝓝 0))

/-- The SAME fixed-gauge products realize uniform first-order capacity for an
actual native metric family on the entire common coordinate-union complement. -/
def PhysicalGaugeContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1/2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ φ : Fin (n + 2) → Model (n + 2) → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (φ i) Ω) →
  ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
    (ι : Type) (v : ι → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
    (∀ a, ContDiffOn ℝ ∞ (v a) Ω) →
    (∀ a, IsPSHOn (v a) Ω) →
    (∀ a x, x ∈ Metric.closedBall 0 R → |v a x| ≤ A) →
  ∀ g : ι → LocalMetric (n + 1) (regularSet n Ω s),
    (∀ a, Hermitian (g a)) →
    (∀ a x, x ∈ (regularSet n Ω s : Set (Model (n + 2))) →
      fundamentalForm (g a) x = ddC (v a) x) →
    let U := regularSet n Ω s
    (∀ (a : ι) (k : ℕ),
      Integrable (fun x : U => gaugeError n s φ r hr k x ^ 2) (physicalMeasure (g a)) ∧
      Integrable (fun x : U => physicalEnergy (g a) (gaugeError n s φ r hr k) x)
        (physicalMeasure (g a)) ∧
      IntegrableOn (fun x : U => physicalEnergy (g a)
        (gaugeCut n s φ (localCut n r hr) k) x)
        (UniformCrossingCapacity.innerRegion n Ω s r) (physicalMeasure (g a)) ∧
      (∫ x : U, gaugeError n s φ r hr k x ^ 2 ∂physicalMeasure (g a)) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : U, physicalEnergy (g a) (gaugeError n s φ r hr k) x
        ∂physicalMeasure (g a)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : U in UniformCrossingCapacity.innerRegion n Ω s r,
        physicalEnergy (g a) (gaugeCut n s φ (localCut n r hr) k) x
        ∂physicalMeasure (g a)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ a : ι,
      (∫ x : U, gaugeError n s φ r hr k x ^ 2 ∂physicalMeasure (g a)) < ε ∧
      (∫ x : U, physicalEnergy (g a) (gaugeError n s φ r hr k) x
        ∂physicalMeasure (g a)) < ε ∧
      (∫ x : U in UniformCrossingCapacity.innerRegion n Ω s r,
        physicalEnergy (g a) (gaugeCut n s φ (localCut n r hr) k) x
        ∂physicalMeasure (g a)) < ε)

/-- Complete fixed smooth Hermitian-gauge local capacity family. -/
def FullContract : Prop :=
  GaugeBoundsContract ∧ FrameContract ∧ MixedGaugeContract ∧ PhysicalGaugeContract

/-- Exact negative-log splitting off the zero set, with no sign assumption on the weight. -/
theorem logLimit_eq_add {d : ℕ} (f : Model d → ℂ) (φ : Model d → ℝ)
    {x : Model d} (hx : f x ≠ 0) :
    logLimit f φ x = φ x + logLimit f (fun _ => 0) x := by
  have hq : Complex.normSq (f x) ≠ 0 := (Complex.normSq_pos.mpr hx).ne'
  simp only [logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul]
  rw [Real.log_mul (Real.exp_ne_zero _) hq, Real.log_exp]
  ring

/-- A pointwise absolute gauge bound gives the actual exponential norm comparison. -/
theorem weightedNorm_bounds {d : ℕ} (f : Model d → ℂ) (φ : Model d → ℝ)
    {M : ℝ} {x : Model d} (hx : |φ x| ≤ M) :
    Real.exp (-M) * Complex.normSq (f x) ≤ weightedNorm f φ x ∧
      weightedNorm f φ x ≤ Real.exp M * Complex.normSq (f x) := by
  rcases abs_le.mp hx with ⟨hl, hu⟩
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu))
      (Complex.normSq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (Complex.normSq_nonneg _)

/-- Zero Hermitian weights recover the original coordinate product literally. -/
theorem gaugeCut_zero (n : ℕ) (s : Finset (Fin (n + 2))) (χ : Model (n + 2) → ℝ)
    (k : ℕ) : gaugeCut n s (fun _ _ => 0) χ k = crossingCut n s χ k := rfl

private theorem contDiffOn_unit_weight {d : ℕ} {Ω : Set (Model d)}
    {a : Model d → ℂ} {φ : Model d → ℝ} (ha : ContDiffOn ℂ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ContDiffOn ℝ ∞ (fun x => φ x + Real.log (Complex.normSq (a x))) Ω := by
  apply hφ.add
  have hq : ContDiffOn ℝ ∞ (fun x => Complex.normSq (a x)) Ω := by
    simpa only [Complex.normSq_eq_norm_sq] using (ha.restrict_scalars ℝ).norm_sq ℂ
  exact hq.log fun x hx => (Complex.normSq_pos.mpr (hne x hx)).ne'

/-- The actual divisor profile is invariant under the native plus-log frame change. -/
theorem divisorProfile_frame {d : ℕ} (f a : Model d → ℂ) (φ : Model d → ℝ)
    (t : ℝ) {x : Model d} (ha : a x ≠ 0) :
    divisorProfile (fun y => a y * f y)
      (fun y => φ y + Real.log (Complex.normSq (a y))) t x =
        divisorProfile f φ t x := by
  simp only [divisorProfile, mul_eq_zero, ha, false_or, logLimit,
    weightedNorm_frame f a φ ha]

/-- Compact support in the frame domain yields global equality of the raw cutoff functions. -/
theorem gaugeCut_frame {n : ℕ} {Ω : Set (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (φ : Fin (n + 2) → Model (n + 2) → ℝ)
    (a : Fin (n + 2) → Model (n + 2) → ℂ)
    (hne : ∀ i x, x ∈ Ω → a i x ≠ 0) (χ : Model (n + 2) → ℝ)
    (hχ : tsupport χ ⊆ Ω) (k : ℕ) :
    (fun x => χ x * ∏ i ∈ s, divisorProfile (fun y => a i y * coord n i y)
      (fun y => φ i y + Real.log (Complex.normSq (a i y))) ((k : ℝ) + 1) x) =
        gaugeCut n s φ χ k := by
  funext x
  by_cases hzero : χ x = 0
  · simp [gaugeCut, hzero]
  have hx : x ∈ Ω := hχ (subset_tsupport χ hzero)
  unfold gaugeCut
  congr 1
  apply Finset.prod_congr rfl
  intro i _hi
  exact divisorProfile_frame (coord n i) (a i) (φ i) _ (hne i x hx)

/-- Full exact zero-gauge and holomorphic-unit frame covariance. -/
theorem frame : FrameContract := by
  constructor
  · exact gaugeCut_zero
  intro n Ω s φ hφ a ha hne χ hχ
  refine ⟨fun i => contDiffOn_unit_weight (ha i) (hne i) (hφ i), ?_, ?_, ?_⟩
  · intro i x hx
    exact weightedNorm_frame (coord n i) (a i) (φ i) (hne i x hx)
  · intro i x hx
    exact ddC_frame_weight Ω.isOpen (ha i) (hne i) (hφ i) hx
  · exact fun k => gaugeCut_frame s φ a hne χ hχ k

private theorem fixed_compact_gauge_bounds {n : ℕ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hball : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    {φ : Model (n + 2) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ M D : ℝ, 0 < M ∧ 0 < D ∧ ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
      |φ x| ≤ M ∧ ∀ T : RealForm (n + 2) (2 * (n + 1)), PositiveWeight T →
        weightedPair T (fderiv ℝ φ x) (fderiv ℝ φ x) ≤
          D * weightedTrace T (omega (n + 2)) := by
  let β : ContDiffBump (0 : Model (n + 2)) :=
    { rIn := (r + R) / 2, rOut := R, rIn_pos := by linarith,
      rIn_lt_rOut := by linarith }
  have hb : tsupport β ⊆ Ω := by simpa only [β.tsupport_eq] using hball
  let v : Model (n + 2) → ℝ := fun y => β y * φ y
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport β
    · exact β.contDiff.contDiffAt.mul (hφ.contDiffAt (hΩ.mem_nhds (hb hx)))
    · apply (show ContDiffAt ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) x from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [v, hy, Pi.zero_apply, zero_mul]
  have hvc : HasCompactSupport v := β.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := hv.continuous.bounded_above_of_compact_support hvc
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound hv hvc
  refine ⟨max M 1, D, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hD, ?_⟩
  intro x hx
  have hxb : x ∈ Metric.ball (0 : Model (n + 2)) β.rIn := by
    have hx' := Metric.mem_closedBall.mp hx
    apply Metric.mem_ball.mpr
    change dist x 0 < (r + R) / 2
    linarith
  have heq : v =ᶠ[𝓝 x] φ := by
    filter_upwards [β.eventuallyEq_one_of_mem_ball hxb] with y hy
    simp only [v, hy, Pi.one_apply, one_mul]
  constructor
  · have hm := hM x
    rw [heq.eq_of_nhds] at hm
    have hm' : |φ x| ≤ M := by simpa only [Real.norm_eq_abs] using hm
    exact hm'.trans (le_max_left _ _)
  · intro T hT
    rw [← heq.fderiv_eq]
    exact hDb T hT x

/-- Fixed compact gauge data produce constants valid for every positive weight. -/
theorem gauge_bounds : GaugeBoundsContract := by
  intro n r R hr hrR _hR Ω hball φ hφ
  choose M D hM hD hbound using fun i =>
    fixed_compact_gauge_bounds hr hrR Ω.isOpen hball (hφ i)
  refine ⟨∑ i, M i, ∑ i, D i, ?_, ?_, ?_⟩
  · exact Finset.sum_pos (fun i _hi => hM i) Finset.univ_nonempty
  · exact Finset.sum_pos (fun i _hi => hD i) Finset.univ_nonempty
  intro i x hx
  have hMi : M i ≤ ∑ j, M j :=
    Finset.single_le_sum (fun j _hj => (hM j).le) (Finset.mem_univ i)
  have hDi : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _hj => (hD j).le) (Finset.mem_univ i)
  have hb := (hbound i x hx).1.trans hMi
  refine ⟨hb, (weightedNorm_bounds (coord n i) (φ i) hb).1,
    (weightedNorm_bounds (coord n i) (φ i) hb).2,
    fun hne => logLimit_eq_add (coord n i) (φ i) hne, ?_⟩
  intro T hT
  apply (hbound i x hx).2 T hT |>.trans
  apply mul_le_mul_of_nonneg_right hDi
  exact hT.2 _ (omega_comp_complexJ _) (fun w => by rw [omega_diagonal]; positivity)

/-- The raw gauged product is globally smooth because its spatial bump is supported
inside the fixed domain where the gauge is smooth. -/
theorem gaugeCut_contDiff {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) {χ : Model (n + 2) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    ContDiff ℝ ∞ (gaugeCut n s φ χ k) := by
  have hp : ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s,
      divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) Ω :=
    contDiffOn_prod fun i _ => contDiffOn_divisorProfile Ω.isOpen
      (coord n i).contDiff.contDiffOn (hφ i) (by positivity)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hp.contDiffAt (Ω.isOpen.mem_nhds (hs hx)))
  · apply (show ContDiffAt ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) x from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [gaugeCut, hy, Pi.zero_apply, zero_mul]

/-- Gauged cutoff support avoids every selected divisor, including their crossings. -/
theorem gaugeCut_support {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) {χ : Model (n + 2) → ℝ}
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    HasCompactSupport (gaugeCut n s φ χ k) ∧
      tsupport (gaugeCut n s φ χ k) ⊆ tsupport χ ∩ (regularSet n Ω s : Set _) := by
  classical
  have hsub : tsupport (gaugeCut n s φ χ k) ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro x hx
  refine ⟨hsub hx, (mem_regularSet_iff Ω s x).mpr ⟨hs (hsub hx), ?_⟩⟩
  intro i hi
  have he : gaugeCut n s φ χ k = fun y => divisorCut (coord n i) (φ i) χ k y *
      ∏ j ∈ s.erase i, divisorProfile (coord n j) (φ j) ((k : ℝ) + 1) y := by
    funext y
    dsimp only [gaugeCut, divisorCut]
    rw [← Finset.mul_prod_erase s _ hi]
    ring
  have hsi : tsupport (gaugeCut n s φ χ k) ⊆
      tsupport (divisorCut (coord n i) (φ i) χ k) := by
    rw [he]
    exact tsupport_mul_subset_left
  have hdiv := divisorCut_support Ω.isOpen (coord n i).contDiff.contDiffOn
    (hφ i) hc hs k
  exact (hdiv.2 (hsi hx)).2.2

/-- Every gauged product lies between zero and its nonnegative original bump. -/
theorem gaugeCut_bounds {n : ℕ} (s : Finset (Fin (n + 2)))
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) {χ : Model (n + 2) → ℝ}
    (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) (x : Model (n + 2)) :
    0 ≤ gaugeCut n s φ χ k x ∧ gaugeCut n s φ χ k x ≤ χ x := by
  have h0 : 0 ≤ ∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x :=
    Finset.prod_nonneg fun i _ => (divisorProfile_mem_Icc _ _ _ _).1
  have h1 : (∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (divisorProfile_mem_Icc _ _ _ _).1)
      (fun i _ => (divisorProfile_mem_Icc _ _ _ _).2)
  exact ⟨mul_nonneg (hχ x) h0, mul_le_of_le_one_right (hχ x) h1⟩

private theorem gaugeError_tsupport {n : ℕ} (s : Finset (Fin (n + 2)))
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    tsupport (gaugeError n s φ r hr k) ⊆ tsupport (localCut n r hr) := by
  have he : gaugeError n s φ r hr k = fun x => localCut n r hr x *
      ((∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) - 1) := by
    funext x
    dsimp [gaugeError, gaugeCut]
    ring
  rw [he]
  exact tsupport_mul_subset_left

private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω) :
    tsupport (localCut n r hr) ⊆ Ω := by
  rw [(localCut n r hr).tsupport_eq]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

/-- Smooth compact error against the same unaltered spatial bump. -/
theorem gaugeError_smooth_compact {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (k : ℕ) :
    ContDiff ℝ ∞ (gaugeError n s φ r hr k) ∧ HasCompactSupport (gaugeError n s φ r hr k) :=
  ⟨(gaugeCut_contDiff s hφ (localCut n r hr).contDiff (localCut_subset hr hR hb) k).sub
      (localCut n r hr).contDiff,
    (localCut n r hr).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (gaugeError_tsupport s φ r hr k)⟩

private theorem contDiffOn_gauge_log {n : ℕ}
    {Ω : Set (Model (n + 2))} (i : Fin (n + 2))
    {φ : Model (n + 2) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hne : ∀ x ∈ Ω, coord n i x ≠ 0) :
    ContDiffOn ℝ ∞ (logLimit (coord n i) φ) Ω :=
  ((contDiffOn_weightedNorm (coord n i).contDiff.contDiffOn hφ).log
    (fun x hx => mt (weightedNorm_eq_zero (coord n i) φ x).mp (hne x hx))).neg

/-- Uniform compact-subset recovery uses the actual fixed weighted logarithms. -/
theorem gaugeCut_eventually_eq_on_compact {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {φ : Fin (n + 2) → Model (n + 2) → ℝ} (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    (χ : Model (n + 2) → ℝ) {K : Set (Model (n + 2))}
    (hK : IsCompact K) (hKU : K ⊆ (regularSet n Ω s : Set (Model (n + 2)))) :
    ∀ᶠ k in atTop, ∀ x ∈ K, gaugeCut n s φ χ k x = χ x := by
  have hi (i : Fin (n + 2)) (hsi : i ∈ s) : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x = 1 := by
    have hn : ∀ y ∈ (regularSet n Ω s : Set (Model (n + 2))), coord n i y ≠ 0 :=
      fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hsi
    have hs : (regularSet n Ω s : Set (Model (n + 2))) ⊆ Ω :=
      fun y hy => ((mem_regularSet_iff Ω s y).mp hy).1
    have hc := ((contDiffOn_gauge_log i ((hφ i).mono hs) hn).continuousOn).mono hKU
    obtain ⟨M, hM⟩ := hK.bddAbove_image hc
    obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hℓ : logLimit (coord n i) (φ i) x ≤ (k : ℝ) + 1 :=
      (hM (Set.mem_image_of_mem _ hx)).trans (by linarith)
    simp only [divisorProfile, ite_eq_right (hn x (hKU hx))]
    exact Analysis.CutoffProfile.one_of_le_one
      ((div_le_iff₀ (by positivity)).mpr (by simpa using hℓ))
  filter_upwards [(eventually_all_finset s).mpr hi] with k hk x hx
  simp only [gaugeCut, Finset.prod_eq_one (fun i hi => hk i hi x hx), mul_one]

private theorem weightedPair_add_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * (weightedPair T p p + weightedPair T q q) := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm ⊢
  linarith

private theorem fderiv_gauge_log {n : ℕ} (i : Fin (n + 2))
    {φ : Model (n + 2) → ℝ} {x : Model (n + 2)}
    (hφ : DifferentiableAt ℝ φ x) (hx : coord n i x ≠ 0) :
    fderiv ℝ (logLimit (coord n i) φ) x = fderiv ℝ φ x +
      fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  have he : logLimit (coord n i) φ =ᶠ[𝓝 x]
      (fun y => φ y + logLimit (coord n i) (fun _ => 0) y) := by
    filter_upwards [(coord n i).continuous.continuousAt.eventually_ne hx] with y hy
    exact logLimit_eq_add (coord n i) φ hy
  rw [he.fderiv_eq]
  apply fderiv_add hφ
  have hU : IsOpen {y | coord n i y ≠ 0} := isOpen_ne.preimage (coord n i).continuous
  exact ((contDiffOn_gauge_log i contDiffOn_const (fun y hy => hy)).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem coordinate_fderiv_log_regularized {n : ℕ} (i : Fin (n + 2)) {ε : ℝ} (hε : 0 < ε)
    {x : Model (n + 2)} (hx : coord n i x ≠ 0) :
    fderiv ℝ ((logLimit (coord n i) (fun _ => 0))) x =
      ((weightedNorm (coord n i) (fun _ => 0) x + ε) /
        weightedNorm (coord n i) (fun _ => 0) x) •
          fderiv ℝ ((logPotential (coord n i) (fun _ => 0) ε)) x := by
  let s := weightedNorm (coord n i) (fun _ => 0)
  have hs : 0 < s x := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hd := (((contDiffOn_weightedNorm (coord n i).contDiff.contDiffOn
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) univ)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt s (fderiv ℝ s x) x at hd
  have hraw : fderiv ℝ ((logLimit (coord n i) (fun _ => 0))) x = -(s x)⁻¹ • fderiv ℝ s x := by
    change fderiv ℝ (fun y => -Real.log (s y)) x = _
    convert ((hd.log hs.ne').neg).fderiv using 1
    rw [neg_smul]
  have hreg : fderiv ℝ ((logPotential (coord n i) (fun _ => 0) ε)) x =
      -(s x + ε)⁻¹ • fderiv ℝ s x := by
    change fderiv ℝ (fun y => -Real.log (s y + ε)) x = _
    convert (((hd.add_const ε).log (add_pos hs hε).ne').neg).fderiv using 1
    rw [neg_smul]
  rw [hraw, hreg, smul_smul]
  congr 1
  change -(s x)⁻¹ = ((s x + ε) / s x) * -(s x + ε)⁻¹
  field_simp [hs.ne', (add_pos hs hε).ne']

/-- On a fixed-gauge transition band, a geometry-only index shift bounds the
actual logarithmic derivative by a regularized coordinate energy and the smooth gauge. -/
theorem profile_energy_shift {n : ℕ} (i : Fin (n + 2))
    {φ : Model (n + 2) → ℝ} {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    {x : Model (n + 2)} (hT : PositiveWeight (T x)) (hx : coord n i x ≠ 0)
    (hφ : DifferentiableAt ℝ φ x) {M : ℝ} (hM : |φ x| ≤ M)
    (q : ℕ) (hqM : M ≤ 4 * (q : ℝ)) (k : ℕ) :
    deriv Analysis.CutoffProfile.value (logLimit (coord n i) φ x / ((k : ℝ) + 1)) ^ 2 *
      weightedEnergy T (logLimit (coord n i) φ) x ≤
    2 * Analysis.CutoffProfile.derivBound ^ 2 * weightedEnergy T φ x +
      8 * Analysis.CutoffProfile.derivBound ^ 2 *
        weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x := by
  let t : ℝ := (k : ℝ) + 1
  let a := weightedNorm (coord n i) (fun _ => 0) x
  let e := epsilon (k + q)
  let c := (a + e) / a
  let D := deriv Analysis.CutoffProfile.value (logLimit (coord n i) φ x / t)
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : 0 < a := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hE : 0 ≤ weightedEnergy T (logPotential (coord n i) (fun _ => 0) e) x :=
    weightedPair_nonneg hT _
  have hG : 0 ≤ weightedEnergy T φ x := weightedPair_nonneg hT _
  by_cases hD : D = 0
  · change D ^ 2 * _ ≤ _
    rw [hD, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hl : logLimit (coord n i) φ x / t < 2 := by
    by_contra h
    exact hD (Analysis.CutoffProfile.deriv_zero_of_ge (not_lt.mp h))
  have hea : e ≤ a := by
    calc
      e = Real.exp (-4 * (((k + q : ℕ) : ℝ) + 1)) := rfl
      _ ≤ Real.exp (Real.log a) := by
        apply Real.exp_le_exp.mpr
        have hlt := (div_lt_iff₀ ht).mp hl
        rw [logLimit_eq_add (coord n i) φ hx] at hlt
        have hh : logLimit (coord n i) (fun _ => 0) x = -Real.log a := rfl
        rw [hh] at hlt
        have hm := (abs_le.mp hM).1
        push_cast
        dsimp only [t] at hlt
        linarith
      _ = a := Real.exp_log ha
  have hc0 : 0 ≤ c := div_nonneg (add_pos ha (epsilon_mem_Ioc _).1).le ha.le
  have hc2 : c ≤ 2 := (div_le_iff₀ ha).mpr (by linarith)
  have hc : c ^ 2 ≤ 4 := by nlinarith
  have hDb : D ^ 2 ≤ Analysis.CutoffProfile.derivBound ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using
      Analysis.CutoffProfile.abs_deriv_le_derivBound (logLimit (coord n i) φ x / t)
  have hraw : weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x =
      c ^ 2 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) e) x := by
    unfold weightedEnergy
    rw [coordinate_fderiv_log_regularized i (ε := epsilon (k + q)) (epsilon_mem_Ioc (k + q)).1 hx,
      weightedPair_smul_left, weightedPair_smul_right]
    dsimp only [c, a, e]
    ring
  have hsplit : weightedEnergy T (logLimit (coord n i) φ) x ≤
      2 * (weightedEnergy T φ x + 4 *
        weightedEnergy T (logPotential (coord n i) (fun _ => 0) e) x) := by
    change weightedPair (T x) _ _ ≤ _
    rw [fderiv_gauge_log i hφ hx]
    apply (weightedPair_add_bound hT _ _).trans
    change 2 * (weightedEnergy T φ x + weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x) ≤ _
    rw [hraw]
    nlinarith [mul_le_mul_of_nonneg_right hc hE]
  change D ^ 2 * _ ≤ _
  have hmul := mul_le_mul hDb hsplit (weightedPair_nonneg hT _) (sq_nonneg _)
  dsimp only [e] at hmul
  nlinarith only [hmul]

private theorem coordinate_log_lower {n : ℕ} (i : Fin (n + 2))
    {x : Model (n + 2)} (hx : coord n i x ≠ 0) (hn : ‖x‖ ≤ 1 / 2) :
    Real.log 4 ≤ logLimit (coord n i) (fun _ => 0) x := by
  have hc : ‖coord n i x‖ ≤ ‖x‖ := by
    exact PiLp.norm_apply_le x i
  have hp : 0 < Complex.normSq (coord n i x) := Complex.normSq_pos.mpr hx
  have hs : Complex.normSq (coord n i x) ≤ (4 : ℝ)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq]
    norm_num
    nlinarith [norm_nonneg (coord n i x)]
  have hh := Real.log_le_log hp hs
  rw [Real.log_inv] at hh
  simpa only [logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul, neg_neg] using neg_le_neg hh

private theorem product_gauge_tail {n : ℕ} (s : Finset (Fin (n + 2)))
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (k : ℕ) {x : Model (n + 2)}
    (hx : ∀ i, coord n i x ≠ 0) (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ i, logLimit (coord n i) (φ i) x ≤ C * logLimit (coord n i) (fun _ => 0) x) :
    ((∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) - 1) ^ 2 ≤
      C * (∑ i, logLimit (coord n i) (fun _ => 0) x) / ((k : ℝ) + 1) := by
  classical
  have ht : 0 < (k : ℝ) + 1 := by positivity
  have hsum : 0 ≤ ∑ i, logLimit (coord n i) (fun _ => 0) x :=
    Finset.sum_nonneg (fun i _ => hn i)
  by_cases hh : ∀ i ∈ s, logLimit (coord n i) (φ i) x ≤ (k : ℝ) + 1
  · have hp : ∀ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x = 1 := by
      intro i hi
      simp only [divisorProfile, ite_eq_right (hx i)]
      exact Analysis.CutoffProfile.one_of_le_one ((div_le_iff₀ ht).mpr (by simpa using hh i hi))
    rw [Finset.prod_eq_one hp, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (mul_nonneg hC hsum) ht.le
  · push Not at hh
    obtain ⟨i, _, hi⟩ := hh
    have hp0 : 0 ≤ ∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x :=
      Finset.prod_nonneg (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
    have hp1 : (∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
        (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).2)
    have hb : ((∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) - 1) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
    have hle : logLimit (coord n i) (φ i) x ≤
        C * ∑ j, logLimit (coord n j) (fun _ => 0) x :=
      (hlog i).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)) hC)
    exact hb.trans ((le_div_iff₀ ht).mpr (by linarith))

/-- Fixed bounded gauges admit a positive multiple of the coordinate logarithm as
majorant, without requiring the gauged logarithm itself to be positive. -/
theorem gauge_log_majorant {n : ℕ} (i : Fin (n + 2))
    (φ : Model (n + 2) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    {x : Model (n + 2)} (hx : coord n i x ≠ 0) (hn : ‖x‖ ≤ 1 / 2) (hφ : |φ x| ≤ M) :
    logLimit (coord n i) φ x ≤ (1 + M / Real.log 4) * logLimit (coord n i) (fun _ => 0) x := by
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl := coordinate_log_lower i hx hn
  have hm : M ≤ (M / Real.log 4) * logLimit (coord n i) (fun _ => 0) x := by
    calc
      M = (M / Real.log 4) * Real.log 4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg hM hp.le)
  rw [logLimit_eq_add (coord n i) φ hx]
  have hh := (abs_le.mp hφ).2
  nlinarith

open DifferentialGeometry.ComplexDifferential.UniformCrossingCapacity
open DifferentialGeometry.ComplexDifferential.MixedMass

private theorem coord_eq_swap (n : ℕ) (i : Fin (n + 2)) (x : Model (n + 2)) :
    coord n i x = DivisorNormal.coordinate n (swapCoord n i x) := by
  have h := coord_swapCoord (n := n) i (swapCoord n i x)
  simpa only [swapCoord_involutive] using h

private theorem logPotential_coord (n : ℕ) (i : Fin (n + 2)) (ε : ℝ) (x : Model (n + 2)) :
    logPotential (coord n i) (fun _ => 0) ε x = MixedLogMass.ell n ε (swapCoord n i x) := by
  simp only [logPotential, MixedLogMass.ell, weightedNorm, coord_eq_swap]

private theorem logLimit_coord (n : ℕ) (i : Fin (n + 2)) (x : Model (n + 2)) :
    logLimit (coord n i) (fun _ => 0) x = CoordinateLog.rawLog n (swapCoord n i x) := by
  simp only [logLimit, CoordinateLog.rawLog, weightedNorm, coord_eq_swap,
    neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq]

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right


private theorem field_eval_continuousOn {d k : ℕ} {Ω : Set (Model d)}
    {F : Model d → RealForm d k} (hF : ContinuousOn F Ω) (b : Fin k → Model d) :
    ContinuousOn (fun x => F x b) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model d) ℝ b).continuous.comp_continuousOn hF

private theorem mixed_ddC_contDiffOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContDiffOn ℝ ∞ (mixedField (fun i => ddC (u i))) Ω :=
  contDiffOn_mixedField (fun i => contDiffOn_ddC hΩ (hu i))

private theorem density_continuousOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContinuousOn (MixedLogMass.density u) Ω := by
  have hc := field_eval_continuousOn (mixed_ddC_contDiffOn hΩ hu).continuousOn
    (realFrame (n + 1) (2 * (n + 2)) rfl)
  exact hc

private theorem density_nonneg {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (hp : ∀ i, IsPSHOn (u i) Ω) {x : Model (n + 2)} (hx : x ∈ Ω) :
    0 ≤ MixedLogMass.density u x :=
  mixed_top_nonneg (n + 1) (fun i => ddC (u i) x)
    (fun i => ⟨MixedLocalMass.ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)),
      hp i x hx⟩)

private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem weightedEnergy_tsupport_subset {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (u : Model (n + 1) → ℝ) :
    tsupport (weightedEnergy T u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp [weightedEnergy, hd])

private theorem compact_weighted_energy_integrable {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) {u : Model (n + 1) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (weightedEnergy T u) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω :=
    (hu.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hcont : ContinuousOn (weightedEnergy T u) Ω :=
    (contDiffOn_weightedPair hT hd hd).continuousOn
  have hsub := weightedEnergy_tsupport_subset T u
  exact (local_continuous_of_tsupport hΩ hcont (hsub.trans hs)).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsub)


private theorem ae_coord_ne_zero (n : ℕ) (i : Fin (n + 2)) :
    ∀ᵐ x : Model (n + 2), coord n i x ≠ 0 := by
  apply ae_iff.mpr
  have hh := (swapCoord_measurePreserving i).preimage_null (CoordinateLog.coordinate_zero_null n)
  simpa only [Set.preimage_ofPred_eq, ← coord_eq_swap, not_not] using hh



private theorem gaugeError_tail {n : ℕ} (s : Finset (Fin (n + 2)))
    {φ : Fin (n + 2) → Model (n + 2) → ℝ} {r : ℝ} (hr : 0 < r) (k : ℕ)
    {x : Model (n + 2)} (hx : ∀ i, coord n i x ≠ 0)
    (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ i, logLimit (coord n i) (φ i) x ≤ C * logLimit (coord n i) (fun _ => 0) x) :
    gaugeError n s φ r hr k x ^ 2 ≤
      C * (∑ i, logLimit (coord n i) (fun _ => 0) x) / ((k : ℝ) + 1) := by
  have hχ : (localCut n r hr x)^2 ≤ 1 := by
    nlinarith [(localCut n r hr).nonneg (x := x), (localCut n r hr).le_one (x := x)]
  have h := product_gauge_tail s φ k hx hn hC hlog
  calc
    _ = localCut n r hr x ^ 2 *
        ((∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) - 1)^2 := by
          dsimp [gaugeError, gaugeCut]; ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
    _ ≤ _ := by simpa using h

/-- Uniform mass recovery for the actual product of profiles, including the empty product. -/
theorem gauge_mass_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    {φ : Fin (n + 2) → Model (n + 2) → ℝ} (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    {M : ℝ} (hM : 0 ≤ M)
    (hbφ : ∀ i x, x ∈ Metric.closedBall 0 (MixedLogMass.middle r R) → |φ i x| ≤ M)
    (s : Finset (Fin (n + 2)))
    {u : Fin (n + 2) → Model (n + 2) → ℝ} {A : Fin (n + 2) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (fun x => gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) volume ∧
    0 ≤ (∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) ∧
    (∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) ≤
      (1 + M / Real.log 4) * ((n + 2 : ℕ) : ℝ) * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 /
        ((k : ℝ) + 1) * ∏ i, A i := by
  have hΩ := Ω.isOpen
  let L := 1 + M / Real.log 4
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  let t : ℝ := (k : ℝ) + 1
  let F := fun x => gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x
  let H := fun i x => logLimit (coord n i) (fun _ => 0) x * MixedLogMass.density u x
  have hm (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
      (∫ x in Metric.ball 0 q, H i x) ≤ B * ∏ j, A j := by
    simpa only [H, logLimit_coord] using (coordinate_ball_mass
      (hr.trans hrq) hqR hR1 hΩ hb hu i).1
  have her := gaugeError_smooth_compact hr hR hb s hφ k
  have hsub := (gaugeError_tsupport s φ r hr k).trans (localCut_subset hr hR hb)
  have hi : Integrable F := by
    simpa only [F, pow_two, Pi.mul_apply] using
      compact_mul_integrable hΩ (her.1.continuous.mul her.1.continuous)
        (her.2.mul_right (f' := gaugeError n s φ r hr k))
        (tsupport_mul_subset_left.trans hsub) (density_continuousOn hΩ hu.1)
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (gaugeError n s φ r hr k) := by
      intro h
      have hh := gaugeError_tsupport s φ r hr k h
      rw [(localCut n r hr).tsupport_eq] at hh
      exact hx (Metric.closedBall_subset_ball hrq hh)
    simp only [F, image_eq_zero_of_notMem_tsupport hxe, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hn : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 q
    · exact mul_nonneg (sq_nonneg _) (density_nonneg hΩ hu.1 hu.2.1
        (hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx))))
    · rw [hz x hx]
  have hsumI : IntegrableOn (fun x => ∑ i, H i x) (Metric.ball 0 q) volume :=
    integrable_finsetSum _ (fun i _ => (hm i).1)
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 q)] (fun x => (L / t) * ∑ i, H i x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.mpr (ae_coord_ne_zero n))] with x hx hx0
    have hxR := Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)
    have hnorm : ‖x‖ ≤ 1 / 2 := by
      have hh : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
      linarith
    have he := mul_le_mul_of_nonneg_right
      (gaugeError_tail s hr k hx0 (fun i => (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le.trans
        (coordinate_log_lower i (hx0 i) hnorm)) hL
        (fun i => gauge_log_majorant i (φ i) hM (hx0 i) hnorm 
          (hbφ i x (Metric.ball_subset_closedBall hx))))
      (density_nonneg hΩ hu.1 hu.2.1 (hb hxR))
    convert he using 1
    simp only [H, ← Finset.sum_mul]
    dsimp [t]
    ring
  refine ⟨hi, integral_nonneg hn, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 q, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 q, (L / t) * ∑ i, H i x :=
      integral_mono_ae hi.integrableOn (hsumI.const_mul _) hdom
    _ = (L / t) * ∑ i, ∫ x in Metric.ball 0 q, H i x := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hm i).1)]
    _ ≤ (L / t) * ∑ _i : Fin (n + 2), B * ∏ j, A j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hm i).2)) (by dsimp [t]; positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp [t, B, q, L]; ring

private theorem weightedPair_finset_left {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) (q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) q = ∑ i ∈ s, weightedPair T (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_left, ih]

private theorem weightedPair_finset_right {n : ℕ} {ι : Type*}
    (T : RealForm (n + 1) (2 * n)) (s : Finset ι)
    (p : Model (n + 1) →L[ℝ] ℝ) (q : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T p (∑ i ∈ s, q i) = ∑ i ∈ s, weightedPair T p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, weightedPair_add_right, ih]

private theorem weightedPair_abs_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    |weightedPair T p q| ≤ (weightedPair T p p + weightedPair T q q) / 2 := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  have hp := weightedPair_nonneg hT (p + q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weightedPair_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (∑ i ∈ s, p i) (∑ i ∈ s, p i) ≤
      (s.card : ℝ) * ∑ i ∈ s, weightedPair T (p i) (p i) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, weightedPair T (p i) (p j) := by
      rw [weightedPair_finset_left]
      simp_rw [weightedPair_finset_right]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (weightedPair T (p i) (p i) + weightedPair T (p j) (p j)) / 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (weightedPair_abs_bound hT (p i) (p j))
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring


private theorem profile_hasFDerivAt {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 2))} (i : Fin (n + 2))
    {φ : Model (n + 2) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    (hn : ∀ y ∈ (U : Set (Model (n + 2))), coord n i y ≠ 0) (k : ℕ) (x : U) :
    HasFDerivAt (divisorProfile (coord n i) φ ((k : ℝ) + 1))
      ((deriv Analysis.CutoffProfile.value
        (logLimit (coord n i) φ x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) φ) x) (x : Model (n + 2)) := by
  have hℓ := contDiffOn_gauge_log i hφ hn
  have hd := ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
    (by simp)).hasFDerivAt
  have hdiv : HasFDerivAt
      (fun y => logLimit (coord n i) φ y / ((k : ℝ) + 1))
      ((1 / ((k : ℝ) + 1)) • fderiv ℝ (logLimit (coord n i) φ) x)
      (x : Model (n + 2)) := by
    convert hd.const_smul (1 / ((k : ℝ) + 1)) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have h := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (logLimit (coord n i) φ x / ((k : ℝ) + 1))).hasDerivAt.comp_hasFDerivAt
      (x : Model (n + 2)) hdiv
  have he : divisorProfile (coord n i) φ ((k : ℝ) + 1) =ᶠ[𝓝 (x : Model (n + 2))]
      (fun y => Analysis.CutoffProfile.value
        (logLimit (coord n i) φ y / ((k : ℝ) + 1))) := by
    filter_upwards [(coord n i).continuous.continuousAt.eventually_ne (hn x x.property)]
      with y hy
    simp only [divisorProfile, ite_eq_right hy]
  apply (h.congr_of_eventuallyEq he).congr_fderiv
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_gaugeCut_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) (x : regularSet n Ω s) :
    fderiv ℝ (fun y => gaugeCut n s φ χ k y - χ y) x =
      ((∏ i ∈ s, divisorProfile (coord n i) (φ i) ((k : ℝ) + 1) x) - 1) •
        fderiv ℝ χ x +
      ∑ i ∈ s, (χ x * (∏ j ∈ s.erase i,
        divisorProfile (coord n j) (φ j) ((k : ℝ) + 1) x) *
        deriv Analysis.CutoffProfile.value
          (logLimit (coord n i) (φ i) x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (coord n i) (φ i)) x := by
  have h (i) (hi : i ∈ s) := profile_hasFDerivAt i
    ((hφ i).mono (fun _ hx => ((mem_regularSet_iff Ω s _).mp hx).1))
    (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi) k x
  have hp := HasFDerivAt.finsetProd h
  have hc := (hχ.differentiable (by simp) (x : Model (n + 2))).hasFDerivAt
  have hd := ((hc.mul hp).sub hc).fderiv
  change fderiv ℝ (fun y => gaugeCut n s φ χ k y - χ y) x = _ at hd
  rw [hd]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [add_sub_assoc, add_comm]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring


private theorem weightedPair_add_finset_bound {n : ℕ} {ι : Type*}
    {T : RealForm (n + 1) (2 * n)} (hT : PositiveWeight T)
    (s : Finset ι) (p₀ : Model (n + 1) →L[ℝ] ℝ)
    (p : ι → Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p₀ + ∑ i ∈ s, p i) (p₀ + ∑ i ∈ s, p i) ≤
      ((s.card : ℝ) + 1) *
        (weightedPair T p₀ p₀ + ∑ i ∈ s, weightedPair T (p i) (p i)) := by
  simpa only [Finset.sum_insertNone, Option.elim_none, Option.elim_some,
    Finset.card_insertNone, Nat.cast_add, Nat.cast_one] using
    weightedPair_finset_bound hT s.insertNone (fun i => i.elim p₀ p)


/-- The full product derivative is dominated by regularized energies only on the
actual transition bands; no untruncated logarithmic energy is assumed. -/
theorem gauge_energy_pointwise {n : ℕ} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) (k q : ℕ)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hxΩ : x ∈ (Ω : Set (Model (n + 2))))
    {M L : ℝ} (hbφ : ∀ i, |φ i x| ≤ M) (hMq : M ≤ 4 * q) (hL : 0 ≤ L)
    (hlog : ∀ i, logLimit (coord n i) (φ i) x ≤ L * logLimit (coord n i) (fun _ => 0) x)
    (hp : PositiveWeight (T x)) (hx : ∀ i, coord n i x ≠ 0)
    (hn : ∀ i, 0 ≤ logLimit (coord n i) (fun _ => 0) x) :
    weightedEnergy T (gaugeError n s φ r hr k) x ≤
      ((s.card : ℝ) + 1) *
        ((L / ((k : ℝ) + 1)) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) *
          weightedEnergy T (localCut n r hr) x) +
        (Analysis.CutoffProfile.derivBound ^ 2 / ((k : ℝ) + 1) ^ 2) *
          ∑ i, localCut n r hr x ^ 2 * (2 * weightedEnergy T (φ i) x +
            8 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) := by
  classical
  let χ := localCut n r hr
  let t : ℝ := (k : ℝ) + 1
  let z i := divisorProfile (coord n i) (φ i) t x
  let a := (∏ i ∈ s, z i) - 1
  let b i := χ x * (∏ j ∈ s.erase i, z j) *
    deriv Analysis.CutoffProfile.value (logLimit (coord n i) (φ i) x / t) / t
  let G i := χ x ^ 2 * (2 * weightedEnergy T (φ i) x +
    8 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)
  let c : ℝ := Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hG i : 0 ≤ G i := mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg (by norm_num) (weightedPair_nonneg hp _))
      (mul_nonneg (by norm_num) (weightedPair_nonneg hp _)))
  have ha : a ^ 2 * weightedEnergy T χ x ≤
      (L * (∑ i, logLimit (coord n i) (fun _ => 0) x) / t) * weightedEnergy T χ x :=
    mul_le_mul_of_nonneg_right (product_gauge_tail s φ k hx hn hL hlog) (weightedPair_nonneg hp _)
  have hb (i : Fin (n + 2)) : b i ^ 2 *
      weightedEnergy T (logLimit (coord n i) (φ i)) x ≤ c * G i := by
    have hq0 : 0 ≤ ∏ j ∈ s.erase i, z j :=
      Finset.prod_nonneg (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
    have hq1 : (∏ j ∈ s.erase i, z j) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).1)
        (fun _ _ => (divisorProfile_mem_Icc _ _ _ _).2)
    have hq2 : (∏ j ∈ s.erase i, z j)^2 ≤ 1 := by nlinarith
    have hderiv := mul_le_mul_of_nonneg_left (profile_energy_shift i hp (hx i)
      (((hφ i).contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp))
      (hbφ i) q hMq k)
      (div_nonneg (sq_nonneg (χ x)) (sq_nonneg t))
    have hn0 : 0 ≤ (χ x ^ 2 / t ^ 2) *
        (deriv Analysis.CutoffProfile.value (logLimit (coord n i) (φ i) x / t)^2 *
          weightedEnergy T (logLimit (coord n i) (φ i)) x) := by
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (weightedPair_nonneg hp _))
    calc
      _ = (∏ j ∈ s.erase i, z j)^2 * ((χ x^2 / t^2) *
          (deriv Analysis.CutoffProfile.value (logLimit (coord n i) (φ i) x / t)^2 *
            weightedEnergy T (logLimit (coord n i) (φ i)) x)) := by
        dsimp only [b]
        ring_nf
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hq2 hn0
      _ ≤ _ := by convert hderiv using 1 <;> dsimp [c, G, t] <;> ring
  have hsG : (∑ i ∈ s, c * G i) ≤ c * ∑ i, G i := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hG i)
  have hsum := weightedPair_add_finset_bound hp s (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x)
    (fun i => b i • fderiv ℝ (logLimit (coord n i) (φ i)) x)
  let xU : regularSet n Ω s := ⟨x, (mem_regularSet_iff Ω s x).mpr
    ⟨hxΩ, fun i _ => hx i⟩⟩
  have hde := fderiv_gaugeCut_sub s hφ χ.contDiff k xU
  change fderiv ℝ (gaugeError n s φ r hr k) x = _ at hde
  change weightedPair (T x) _ _ ≤ _
  rw [hde]
  change weightedPair (T x) (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x +
    ∑ i ∈ s, b i • fderiv ℝ (logLimit (coord n i) (φ i)) x) _ ≤ _
  have h1 : weightedPair (T x) (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x)
      (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x) ≤
      (L / t) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) * weightedEnergy T χ x) := by
    simp only [weightedPair_smul_left, weightedPair_smul_right]
    convert ha using 1 <;> dsimp [weightedEnergy] <;> ring
  have h2 : (∑ i ∈ s, weightedPair (T x)
      (b i • fderiv ℝ (logLimit (coord n i) (φ i)) x)
      (b i • fderiv ℝ (logLimit (coord n i) (φ i)) x)) ≤ c * ∑ i, G i := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsG
    simp only [weightedPair_smul_left, weightedPair_smul_right]
    convert hb i using 1
    dsimp [weightedEnergy]
    ring
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))


private theorem gauge_energy_majorant {n : ℕ} (s : Finset (Fin (n + 2)))
    {r : ℝ} (hr : 0 < r) (k q : ℕ)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    {φ : Fin (n + 2) → Model (n + 2) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hxΩ : x ∈ (Ω : Set (Model (n + 2))))
    {M L D E ρ : ℝ} (hbφ : ∀ i, |φ i x| ≤ M) (hMq : M ≤ 4 * q)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E) (hρ : 0 ≤ ρ)
    (hlog : ∀ i, logLimit (coord n i) (φ i) x ≤ L * logLimit (coord n i) (fun _ => 0) x)
    (hp : PositiveWeight (T x)) (hx : ∀ i, coord n i x ≠ 0)
    (hl : ∀ i, Real.log 4 ≤ logLimit (coord n i) (fun _ => 0) x)
    (hχ : weightedEnergy T (localCut n r hr) x ≤ D * ρ)
    (hφE : ∀ i, weightedEnergy T (φ i) x ≤ E * ρ) :
    weightedEnergy T (gaugeError n s φ r hr k) x ≤
      ((n : ℝ) + 3) *
        (((L * D + 2 * Analysis.CutoffProfile.derivBound ^ 2 * E / Real.log 4) /
            ((k : ℝ) + 1)) * ∑ i, logLimit (coord n i) (fun _ => 0) x * ρ +
          (8 * Analysis.CutoffProfile.derivBound ^ 2 / ((k : ℝ) + 1)^2) *
            ∑ i, localCut n r hr x ^ 2 * weightedEnergy T
              (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x) := by
  let t : ℝ := (k : ℝ) + 1
  let b : ℝ := Analysis.CutoffProfile.derivBound ^ 2
  let H := ∑ i, logLimit (coord n i) (fun _ => 0) x * ρ
  let G := ∑ i, localCut n r hr x ^ 2 * weightedEnergy T
    (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hn i : 0 ≤ logLimit (coord n i) (fun _ => 0) x := hlog4.le.trans (hl i)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) hρ)
  have hG : 0 ≤ G := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (sq_nonneg _) (weightedPair_nonneg hp _))
  have hχ2 : (localCut n r hr x)^2 ≤ 1 := by
    nlinarith [(localCut n r hr).nonneg (x := x), (localCut n r hr).le_one (x := x)]
  have hφB (i : Fin (n + 2)) : localCut n r hr x ^ 2 * weightedEnergy T (φ i) x ≤
      (E / Real.log 4) * (logLimit (coord n i) (fun _ => 0) x * ρ) := by
    calc
      _ ≤ 1 * weightedEnergy T (φ i) x :=
        mul_le_mul_of_nonneg_right hχ2 (weightedPair_nonneg hp _)
      _ ≤ E * ρ := by simpa using hφE i
      _ = (E / Real.log 4) * (Real.log 4 * ρ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl i) hρ)
        (div_nonneg hE hlog4.le)
  have hsumφ : (∑ i, localCut n r hr x ^ 2 * weightedEnergy T (φ i) x) ≤
      (E / Real.log 4) * H := by
    simpa only [H, Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hφB i)
  have hfirst : (L / t) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) *
      weightedEnergy T (localCut n r hr) x) ≤ (L * D / t) * H := by
    have hh := mul_le_mul_of_nonneg_left hχ
      (mul_nonneg (div_nonneg hL ht.le) (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)))
    calc
      _ = ((L / t) * ∑ i, logLimit (coord n i) (fun _ => 0) x) *
          weightedEnergy T (localCut n r hr) x := by ring
      _ ≤ ((L / t) * ∑ i, logLimit (coord n i) (fun _ => 0) x) * (D * ρ) := hh
      _ = _ := by simp only [H, ← Finset.sum_mul]; ring
  have hsecond : (b / t ^ 2) *
      (∑ i, localCut n r hr x ^ 2 * (2 * weightedEnergy T (φ i) x +
        8 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) ≤
      (2 * b * E / Real.log 4 / t) * H + (8 * b / t ^ 2) * G := by
    have hb : 0 ≤ b := sq_nonneg _
    have hsplit : (∑ i, localCut n r hr x ^ 2 * (2 * weightedEnergy T (φ i) x +
        8 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) =
        2 * (∑ i, localCut n r hr x ^ 2 * weightedEnergy T (φ i) x) + 8 * G := by
      simp only [G, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit]
    have hscaled := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hsumφ (by norm_num : (0 : ℝ) ≤ 2))
        (le_refl (8 * G)))
      (div_nonneg hb (sq_nonneg t))
    have hrec : 1 / t ^ 2 ≤ 1 / t := by
      apply one_div_le_one_div_of_le ht
      nlinarith
    have hdec := mul_le_mul_of_nonneg_left hrec
      (mul_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) hE) hlog4.le) hH)
    calc
      _ ≤ (b / t ^ 2) * (2 * ((E / Real.log 4) * H) + 8 * G) := hscaled
      _ = (2 * b * E / Real.log 4 * H) * (1 / t ^ 2) + (8 * b / t ^ 2) * G := by ring
      _ ≤ (2 * b * E / Real.log 4 * H) * (1 / t) + (8 * b / t ^ 2) * G :=
        add_le_add hdec le_rfl
      _ = _ := by ring
  have hm0 : 0 ≤ ((L * D + 2 * b * E / Real.log 4) / t) * H + (8 * b / t^2) * G := by
    dsimp [b]
    positivity
  have hcard : (s.card : ℝ) + 1 ≤ (n : ℝ) + 3 := by
    have hh : s.card ≤ n + 2 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
    have hh' : (s.card : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hh
    linarith
  have hh := gauge_energy_pointwise s hr k q hφ hxΩ hbφ hMq hL hlog hp hx hn
  apply hh.trans
  have hsum := add_le_add hfirst hsecond
  have hrew : (L * D / t) * H +
      ((2 * b * E / Real.log 4 / t) * H + (8 * b / t ^ 2) * G) =
      ((L * D + 2 * b * E / Real.log 4) / t) * H + (8 * b / t^2) * G := by ring
  rw [hrew] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    (mul_le_mul_of_nonneg_right hcard hm0)

private theorem quadratic_ddC {d : ℕ} (x : Model d) :
    ddC (fun y : Model d => ‖y‖ ^ 2) x = (2 : ℝ) • omega d := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, omega, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ddC_apply, ddC_apply, fderiv_norm_sq]
  have hh (y : Model d) : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) y =
      2 • innerSL ℝ := (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh x, hh 0]
  simp only [smul_eq_mul]
  ring

private theorem quadratic_psh (d : ℕ) : IsPSHOn (fun y : Model d => ‖y‖ ^ 2) univ := by
  intro x _ w
  rw [ddC_norm_sq]
  positivity



/-- Fixed smooth Hermitian gauges preserve the uniform mixed Dirichlet rate. -/
theorem gauge_energy_bound (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
      (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R v A → ∀ k,
      Integrable (weightedEnergy (energyWeight v) (gaugeError n s φ r hr k)) volume ∧
      0 ≤ (∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x) ∧
      (∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i := by
  have hΩ := Ω.isOpen
  let χ := localCut n r hr
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound
    (χ.contDiff : ContDiff ℝ ∞ (χ : Model (n + 2) → ℝ)) χ.hasCompactSupport
  obtain ⟨S, hS, hSb⟩ := coordinate_log_energy n r R hr hR hR1
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  obtain ⟨M, E, hM, hE, hME⟩ := gauge_bounds n q R (hr.trans hrq) hqR hR1 Ω hb φ hφ
  obtain ⟨j, hj⟩ := exists_nat_gt M
  have hjM : M ≤ 4 * (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let L := 1 + M / Real.log 4
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  let P := L * D + 2 * Analysis.CutoffProfile.derivBound ^ 2 * E / Real.log 4
  have hP : 0 < P := by dsimp [P]; positivity
  let S' := S * ((j : ℝ) + 1)
  have hS' : 0 < S' := by dsimp [S']; positivity
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  have hB : 0 < B := MixedLogMass.bound_pos n (hr.trans hrq) hqR hR1
  let d : ℝ := n + 2
  let C := (d + 1) * d * (P * B + 8 * Analysis.CutoffProfile.derivBound ^ 2 * S')
  refine ⟨C, by dsimp [C, d]; positivity, ?_⟩
  intro s v A hv k
  let T := energyWeight v
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons (fun x => ‖x‖ ^ 2) v
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  let t : ℝ := (k : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hv.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hv.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hv.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hv.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  let H := fun i x => logLimit (coord n i) (fun _ => 0) x * MixedLogMass.density w x
  have hm (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
      (∫ x in Metric.ball 0 q, H i x) ≤ B * ∏ j, A j := by
    simpa only [H, logLimit_coord, A', Fin.prod_cons, one_mul] using
      (coordinate_ball_mass (hr.trans hrq) hqR hR1 hΩ hb ⟨hws,hwp,hA',hwB⟩ i).1
  let G := fun i x => χ x ^ 2 * weightedEnergy T
    (logPotential (coord n i) (fun _ => 0) (epsilon (k + j))) x
  have hg (i : Fin (n + 2)) : Integrable (G i) ∧ (∫ x, G i x) ≤ S' * t * ∏ j, A j := by
    have h := hSb Ω hΩ hb v A hv i (k + j)
    refine ⟨h.1, h.2.trans ?_⟩
    have hkj : ((k + j : ℕ) : ℝ) + 1 ≤ ((j : ℝ) + 1) * t := by
      simp only [Nat.cast_add]
      dsimp [t]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) j)]
    have hpA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hv.2.2.1 i)
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj hS.le) hpA using 1
    dsimp only [S']; ring
  let F := weightedEnergy T (gaugeError n s φ r hr k)
  have her := gaugeError_smooth_compact hr hR hb s hφ k
  have hi : Integrable F := compact_weighted_energy_integrable hΩ
    (energyWeight_contDiffOn hΩ hv.1) her.1 her.2
    ((gaugeError_tsupport s φ r hr k).trans (localCut_subset hr hR hb))
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (gaugeError n s φ r hr k) := by
      intro h
      have hh := gaugeError_tsupport s φ r hr k h
      rw [(localCut n r hr).tsupport_eq] at hh
      exact hx (Metric.closedBall_subset_ball hrq hh)
    simp only [F, weightedEnergy, fderiv_of_notMem_tsupport ℝ hxe, weightedPair_zero_left]
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 q
    · exact weightedPair_nonneg (energyWeight_positive hΩ hv.1 hv.2.1
        (hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)))) _
    · rw [hz x hx]
  have hG0 (i : Fin (n + 2)) : ∀ x, 0 ≤ G i x := by
    intro x
    by_cases hx : x ∈ tsupport (χ : Model (n + 2) → ℝ)
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg
        (energyWeight_positive hΩ hv.1 hv.2.1 ((localCut_subset hr hR hb) hx)) _)
    · simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact le_rfl
  have hiH : IntegrableOn (fun x => ∑ i, H i x) (Metric.ball 0 q) volume :=
    integrable_finsetSum _ (fun i _ => (hm i).1)
  have hiG : Integrable (fun x => ∑ i, G i x) := integrable_finsetSum _ (fun i _ => (hg i).1)
  have hHB : (∫ x in Metric.ball 0 q, ∑ i, H i x) ≤ d * B * ∏ i, A i := by
    rw [integral_finsetSum _ (fun i _ => (hm i).1)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hm i).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] using hh
  have hGB : (∫ x in Metric.ball 0 q, ∑ i, G i x) ≤ d * S' * t * ∏ i, A i := by
    apply le_trans (setIntegral_le_integral hiG (Eventually.of_forall
      (fun x => Finset.sum_nonneg (fun i _ => hG0 i x))))
    rw [integral_finsetSum _ (fun i _ => (hg i).1)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hg i).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] using hh
  let c : ℝ := 8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 q)]
      (fun x => (d + 1) * ((P / t) * ∑ i, H i x + c * ∑ i, G i x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.mpr (ae_coord_ne_zero n))] with x hx hx0
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hqR.le) hx)
    have hp := energyWeight_positive hΩ hv.1 hv.2.1 (hb hxR)
    have hnorm : ‖x‖ ≤ 1 / 2 := by
      have hh : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
      linarith
    have hl i := coordinate_log_lower i (hx0 i) hnorm
    have hxq := Metric.ball_subset_closedBall hx
    have htr : 0 ≤ weightedTrace (T x) (omega (n + 2)) :=
      hp.2 _ (omega_comp_complexJ _) (fun z => by rw [omega_diagonal]; positivity)
    have hd : MixedLogMass.density w x = 2 * weightedTrace (T x) (omega (n + 2)) := by
      rw [show w = Fin.cons (fun y => ‖y‖ ^ 2) v from rfl,
        density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
    have hEb : weightedEnergy T χ x ≤ D * MixedLogMass.density w x := by
      have hh := hDb (T x) hp x
      change weightedEnergy T χ x ≤ D * weightedTrace (T x) (omega (n + 2)) at hh
      rw [hd]
      nlinarith
    have hφE (i : Fin (n + 2)) : weightedEnergy T (φ i) x ≤ E * MixedLogMass.density w x := by
      have hh := (hME i x hxq).2.2.2.2 (T x) hp
      change weightedEnergy T (φ i) x ≤ E * weightedTrace (T x) (omega (n + 2)) at hh
      rw [hd]
      nlinarith
    have hmaj := gauge_energy_majorant s hr k j hφ (hb hxR)
      (fun i => (hME i x hxq).1) hjM hL.le hD.le hE.le
      (density_nonneg hΩ hws hwp (hb hxR))
      (fun i => gauge_log_majorant i (φ i) hM.le (hx0 i) hnorm (hME i x hxq).1)
      hp hx0 hl hEb hφE
    convert hmaj using 1
    dsimp only [d, H, G, c, P, L]
    ring
  refine ⟨hi, integral_nonneg hF0, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 q, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 q, (d + 1) * ((P / t) * ∑ i, H i x + c * ∑ i, G i x) :=
      integral_mono_ae hi.integrableOn
        (((hiH.const_mul _).add (hiG.integrableOn.const_mul _)).const_mul _) hdom
    _ = (d + 1) * ((P / t) * (∫ x in Metric.ball 0 q, ∑ i, H i x) +
        c * (∫ x in Metric.ball 0 q, ∑ i, G i x)) := by
      rw [integral_const_mul, integral_add (hiH.const_mul _) (hiG.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (d + 1) * ((P / t) * (d * B * ∏ i, A i) + c * (d * S' * t * ∏ i, A i)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hHB (by positivity))
          (mul_le_mul_of_nonneg_left hGB (by dsimp [c]; positivity))) (by dsimp [d]; positivity)
    _ = _ := by change _ = C / t * ∏ i, A i; dsimp only [C, c]; field_simp


private theorem reciprocal_rate_tendsto {f : ℕ → ℝ} {C A : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hb : ∀ k, f k ≤ C / ((k : ℝ) + 1) * A) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) * A) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const A
    simpa only [mul_zero, zero_mul, mul_one_div] using h
  exact squeeze_zero h0 hb ht

/-- The complete coordinate-product mixed-capacity result, with one uniform geometric constant. -/
theorem mixed_gauge : MixedGaugeContract := by
  intro n r R hr hR hR1 Ω hb φ hφ
  obtain ⟨E, hE, hEb⟩ := gauge_energy_bound n r R hr hR hR1 Ω hb φ hφ
  obtain ⟨M, D, hM, _, hMb⟩ := gauge_bounds n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 hR1 Ω hb φ hφ
  let B := (1 + M / Real.log 4) * ((n + 2 : ℕ) : ℝ) *
    MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hB : 0 < B := mul_pos (mul_pos (by positivity) (by positivity))
    (MixedLogMass.bound_pos n (hr.trans (MixedLogMass.middle_between hR).1)
      (MixedLogMass.middle_between hR).2 hR1)
  let C := B + E
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hs := gaugeCut_support s hφ (localCut n r hr).hasCompactSupport
      (localCut_subset hr hR hb) k
    refine ⟨gaugeCut_contDiff s hφ (localCut n r hr).contDiff
      (localCut_subset hr hR hb) k, hs.1, ?_⟩
    have hsup : tsupport (localCut n r hr : Model (n + 2) → ℝ) = Metric.closedBall 0 r :=
      (localCut n r hr).tsupport_eq
    have hsub := hs.2
    rw [hsup] at hsub
    exact hsub
  · exact gaugeCut_bounds s φ (fun _ => (localCut n r hr).nonneg)
  · exact fun _ hK hKU => gaugeCut_eventually_eq_on_compact s hφ (localCut n r hr) hK hKU
  · intro u A hu
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hu.2.2.1 i)
    have he (k : ℕ) := gauge_mass_bound hr hR hR1 hb hφ hM.le (fun i x hx => (hMb i x hx).1) s hu k
    have hb' (k : ℕ) : (∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hBC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩
  · intro v A hv
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hv.2.2.1 i)
    have he := hEb s v A hv
    have hb' (k : ℕ) : (∫ x, weightedEnergy (energyWeight v) (gaugeError n s φ r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hEC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩

private theorem mixedWedge_const {d : ℕ} (α : RealForm d 2) (k : ℕ) :
    mixedWedge k (fun _ => α) = Kahler.wedgePower α k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mixedWedge, Kahler.wedgePower, ih]

private theorem regular_integral_eq {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {F : Model (n + 2) → ℝ} (hF : ∀ x, x ∉ Ω → F x = 0) :
    (∫ x in (regularSet n Ω s : Set (Model (n + 2))), F x) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_all_iff.mpr (ae_coord_ne_zero n)] with x hx hxU
  exact hF x (fun hxΩ => hxU ((mem_regularSet_iff Ω s x).mpr ⟨hxΩ, fun i _ => hx i⟩))

private theorem physicalEnergy_eq_of_fderiv_eq {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1)))
    (hd : fderiv ℝ u x = fderiv ℝ v x) : physicalEnergy g u x = physicalEnergy g v x := by
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (n.factorial : ℝ) ≠ 0)
    (density_pos g x.property).ne')
  rw [← weightedEnergy_eq_physicalEnergy hg x hu, ← weightedEnergy_eq_physicalEnergy hg x hv]
  simp only [weightedEnergy, hd]

/-- On the actual inner region the product and its error have identical physical gradients. -/
theorem physicalEnergy_gaugeCut_inner {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    {φ : Fin (n + 2) → Model (n + 2) → ℝ} (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)}
    (hg : Hermitian g) (k : ℕ) (x : regularSet n Ω s) (hx : x ∈ innerRegion n Ω s r) :
    physicalEnergy g (gaugeCut n s φ (localCut n r hr) k) x =
      physicalEnergy g (gaugeError n s φ r hr k) x := by
  have hχ : ContDiff ℝ ∞ (localCut n r hr : Model (n + 2) → ℝ) := (localCut n r hr).contDiff
  have hc := gaugeCut_contDiff s hφ (localCut n r hr).contDiff (localCut_subset hr hR hb) k
  have he := (gaugeError_smooth_compact hr hR hb s hφ k).1
  apply physicalEnergy_eq_of_fderiv_eq hg x (hc.differentiable (by simp) x)
    (he.differentiable (by simp) x)
  have hxball : (x : Model (n + 2)) ∈ Metric.ball 0 (localCut n r hr).rIn := by
    simpa only [Metric.mem_ball, dist_zero_right, localCut, innerRegion, Set.mem_ofPred_eq] using hx
  have hdχ : fderiv ℝ (localCut n r hr : Model (n + 2) → ℝ) x = 0 := by
    rw [((localCut n r hr).eventuallyEq_one_of_mem_ball hxball).fderiv_eq]
    change fderiv ℝ (fun _ : Model (n + 2) => (1 : ℝ)) x = 0
    exact fderiv_const_apply 1
  change fderiv ℝ (gaugeCut n s φ (localCut n r hr) k) x =
    fderiv ℝ (gaugeCut n s φ (localCut n r hr) k -
      (localCut n r hr : Model (n + 2) → ℝ)) x
  rw [fderiv_sub (hc.differentiable (by simp) x)
    (hχ.differentiable (by simp) x), hdχ, sub_zero]

/-- All three physical rates are obtained from native mixed-form estimates and the
actual Riemannian volume, on the full common complement of the coordinate union. -/
theorem physical_recovery (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) (hR1 : R ≤ 1 / 2)
    (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (φ : Fin (n + 2) → Model (n + 2) → ℝ) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin (n + 2)))
      (v : Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A → ContDiffOn ℝ ∞ v Ω → IsPSHOn v Ω →
      (∀ x ∈ Metric.closedBall 0 R, |v x| ≤ A) →
      ∀ g : LocalMetric (n + 1) (regularSet n Ω s), Hermitian g →
      (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))), fundamentalForm g x = ddC v x) →
      ∀ k,
      Integrable (fun x : regularSet n Ω s => gaugeError n s φ r hr k x ^ 2) (physicalMeasure g) ∧
      Integrable (fun x : regularSet n Ω s => physicalEnergy g (gaugeError n s φ r hr k) x)
        (physicalMeasure g) ∧
      IntegrableOn (fun x : regularSet n Ω s =>
        physicalEnergy g (gaugeCut n s φ (localCut n r hr) k) x)
        (innerRegion n Ω s r) (physicalMeasure g) ∧
      (∫ x : regularSet n Ω s, gaugeError n s φ r hr k x ^ 2 ∂physicalMeasure g) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s, physicalEnergy g (gaugeError n s φ r hr k) x
        ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s in innerRegion n Ω s r,
        physicalEnergy g (gaugeCut n s φ (localCut n r hr) k) x ∂physicalMeasure g) ≤
        C * A ^ (n + 1) / ((k : ℝ) + 1) := by
  obtain ⟨C, hC, hCb⟩ := mixed_gauge n r R hr hR hR1 Ω hb φ hφ
  refine ⟨C, hC, ?_⟩
  intro s v A hA hv hp hbA g hg hw
  let U := regularSet n Ω s
  let u : Fin (n + 2) → Model (n + 2) → ℝ := fun _ => v
  let w : Fin (n + 1) → Model (n + 2) → ℝ := fun _ => v
  have hfamily (m : ℕ) : PshFamily (Ω : Set (Model (n + 2))) R
      (fun _ : Fin m => v) (fun _ => A) :=
    ⟨fun _ => hv, fun _ => hp, fun _ => hA, fun _ => hbA⟩
  have hm := ((hCb s).2.2.2.1 u (fun _ => A) (hfamily (n + 2))).1
  have he := ((hCb s).2.2.2.2 w (fun _ => A) (hfamily (n + 1))).1
  have hfM : (1 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
  have hfE : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hfM0 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hfE0 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hwM (x : U) : MixedLogMass.density u x =
      ((n + 2).factorial : ℝ) * Kahler.density g x := by
    change topCoeff (n := n + 1) rfl (mixedWedge (n + 2) (fun _ => ddC v x)) = _
    rw [mixedWedge_const, ← hw x x.property]
    exact topCoeff_wedgePower hg x.property
  have hwE (x : U) : energyWeight w x = Kahler.weight g x := by
    change mixedWedge (n + 1) (fun _ => ddC v x) = _
    rw [mixedWedge_const, ← hw x x.property]
    rfl
  have hmass (k : ℕ) :
      Integrable (fun x : U => gaugeError n s φ r hr k x ^ 2) (physicalMeasure g) ∧
      (∫ x : U, gaugeError n s φ r hr k x ^ 2 ∂physicalMeasure g) =
        (1 / ((n + 2).factorial : ℝ)) *
          ∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x := by
    have ht := Semipositive.physical_integral_of_weighted hg
      (fun x => gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x)
      (fun x : U => gaugeError n s φ r hr k x ^ 2) ((n + 2).factorial : ℝ) hfM0
      (fun x => by rw [hwM x]; ring) (hm k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (gaugeError n s φ r hr k) :=
      fun h => hx ((gaugeError_tsupport s φ r hr k).trans (localCut_subset hr hR hb) h)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have henergy (k : ℕ) :
      Integrable (fun x : U => physicalEnergy g (gaugeError n s φ r hr k) x) (physicalMeasure g) ∧
      (∫ x : U, physicalEnergy g (gaugeError n s φ r hr k) x ∂physicalMeasure g) =
        (1 / ((n + 1).factorial : ℝ)) *
          ∫ x, weightedEnergy (energyWeight w) (gaugeError n s φ r hr k) x := by
    have heq (x : U) : weightedEnergy (energyWeight w) (gaugeError n s φ r hr k) x =
        ((n + 1).factorial : ℝ) * Kahler.density g x *
          physicalEnergy g (gaugeError n s φ r hr k) x := by
      change weightedPair (energyWeight w x) _ _ = _
      rw [hwE x]
      exact weightedEnergy_eq_physicalEnergy hg x
        ((gaugeError_smooth_compact hr hR hb s hφ k).1.differentiable (by simp) x)
    have ht := Semipositive.physical_integral_of_weighted hg
      (weightedEnergy (energyWeight w) (gaugeError n s φ r hr k))
      (fun x : U => physicalEnergy g (gaugeError n s φ r hr k) x) ((n + 1).factorial : ℝ) hfE0
      heq (he k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (gaugeError n s φ r hr k) :=
      fun h => hx ((gaugeError_tsupport s φ r hr k).trans (localCut_subset hr hR hb) h)
    simp only [weightedEnergy, fderiv_of_notMem_tsupport ℝ hn, weightedPair_zero_left]
  have hbm (k : ℕ) : (∫ x : U, gaugeError n s φ r hr k x ^ 2 ∂physicalMeasure g) ≤
      C * A ^ (n + 2) / ((k : ℝ) + 1) := by
    rw [(hmass k).2]
    calc
      _ ≤ ∫ x, gaugeError n s φ r hr k x ^ 2 * MixedLogMass.density u x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (hm k).2.1 hfM
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 2) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (hm k).2.2
      _ = _ := by ring
  have hbe (k : ℕ) : (∫ x : U, physicalEnergy g (gaugeError n s φ r hr k) x
      ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) := by
    rw [(henergy k).2]
    calc
      _ ≤ ∫ x, weightedEnergy (energyWeight w) (gaugeError n s φ r hr k) x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (he k).2.1 hfE
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 1) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (he k).2.2
      _ = _ := by ring
  intro k
  have hinner : MeasurableSet (innerRegion n Ω s r) :=
    (isOpen_lt continuous_subtype_val.norm continuous_const).measurableSet
  have hiEq : (fun x : U => physicalEnergy g (gaugeError n s φ r hr k) x) =ᵐ[
      (physicalMeasure g).restrict (innerRegion n Ω s r)]
      (fun x : U => physicalEnergy g (gaugeCut n s φ (localCut n r hr) k) x) := by
    filter_upwards [ae_restrict_mem hinner] with x hx
    exact (physicalEnergy_gaugeCut_inner s hr hR hb hφ hg k x hx).symm
  refine ⟨(hmass k).1, (henergy k).1, ((henergy k).1.integrableOn).congr hiEq, hbm k, hbe k, ?_⟩
  calc
    _ = ∫ x : U in innerRegion n Ω s r,
        physicalEnergy g (gaugeError n s φ r hr k) x ∂physicalMeasure g :=
      integral_congr_ae hiEq.symm
    _ ≤ ∫ x : U, physicalEnergy g (gaugeError n s φ r hr k) x ∂physicalMeasure g :=
      setIntegral_le_integral (henergy k).1 (Eventually.of_forall
        (fun x => physicalEnergy_nonneg g _ x))
    _ ≤ _ := hbe k

/-- Uniform physical capacity for every member of the original common C0 family. -/
theorem physical_family : PhysicalGaugeContract := by
  intro n r R hr hR hR1 Ω hb φ hφ
  obtain ⟨C, hC, hCb⟩ := physical_recovery n r R hr hR hR1 Ω hb φ hφ
  refine ⟨C, hC, ?_⟩
  intro s ι v A hA hv hp hbA g hg hw
  have hrate (a : ι) := hCb s (v a) A hA (hv a) (hp a) (hbA a) (g a) (hg a) (hw a)
  refine ⟨hrate, ?_⟩
  intro ε hε
  have ht (m : ℕ) : Tendsto (fun k : ℕ => C * A ^ m / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * A ^ m)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((ht (n + 2)).eventually (gt_mem_nhds hε)).and ((ht (n + 1)).eventually (gt_mem_nhds hε)))
  refine ⟨K, ?_⟩
  intro k hk a
  exact ⟨((hrate a k).2.2.2.1).trans_lt (hK k hk).1,
    ((hrate a k).2.2.2.2.1).trans_lt (hK k hk).2,
    ((hrate a k).2.2.2.2.2).trans_lt (hK k hk).2⟩


/-- The complete approved fixed smooth Hermitian-gauge capacity family. -/
theorem full_contract : FullContract := ⟨gauge_bounds, frame, mixed_gauge, physical_family⟩

end DifferentialGeometry.ComplexDifferential.HermitianGaugeCapacity
