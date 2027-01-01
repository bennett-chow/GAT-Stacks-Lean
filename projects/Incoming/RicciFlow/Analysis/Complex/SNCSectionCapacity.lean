/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.HermitianGaugeCapacity

/-!
# Capacity cutoffs from a single SNC section

The actual logarithmic profile of one holomorphic defining section, with its
multiplicities and fixed Hermitian weight, on the original complex model.
-/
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

namespace DifferentialGeometry.ComplexDifferential.SNCSectionCapacity

/-- Actual local SNC section; multiplicities outside s do not enter. -/
def sectionFunction (n : ℕ) (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (x : Model (n + 2)) : ℂ :=
  a x * ∏ i ∈ s, coord n i x ^ m i

/-- Absorbing the unit into the original Hermitian norm has the MINUS sign. -/
def effectiveGauge {d : ℕ} (a : Model d → ℂ) (ψ : Model d → ℝ) : Model d → ℝ :=
  fun x => ψ x - Real.log (Complex.normSq (a x))

/-- One existing native profile, not a product of profiles or a new truncation. -/
def sectionCut (n : ℕ) (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ χ : Model (n + 2) → ℝ) (k : ℕ) : Model (n + 2) → ℝ :=
  divisorCut (sectionFunction n s m a) ψ χ k

/-- Error against the original spatial bump. -/
def sectionError (n : ℕ) (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    (r : ℝ) (hr : 0 < r) (k : ℕ) : Model (n + 2) → ℝ :=
  fun x => sectionCut n s m a ψ (localCut n r hr) k x - localCut n r hr x

/-- Native section, domain, log and derivative identities; constants are derived
from fixed smooth unit/gauge data, without a psh or sign condition on that gauge. -/
def SectionGeometryContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ), 0 < r → r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω →
    ContDiffOn ℂ ∞ (sectionFunction n s m a) Ω ∧
    ContDiffOn ℝ ∞ (effectiveGauge a ψ) Ω ∧
    (∀ x ∈ (Ω : Set (Model (n + 2))),
      (sectionFunction n s m a x ≠ 0 ↔ x ∈ (regularSet n Ω s : Set (Model (n + 2)))) ∧
      weightedNorm (sectionFunction n s m a) ψ x =
        Real.exp (-effectiveGauge a ψ x) * ∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ∧
    (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))),
      logLimit (sectionFunction n s m a) ψ x = effectiveGauge a ψ x +
        ∑ i ∈ s, (m i : ℝ) * logLimit (coord n i) (fun _ => 0) x) ∧
    (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))),
      fderiv ℝ (logLimit (sectionFunction n s m a) ψ) x =
        fderiv ℝ (effectiveGauge a ψ) x +
          ∑ i ∈ s, (m i : ℝ) • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x) ∧
    (∃ M D : ℝ, 0 < M ∧ 0 < D ∧
      ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
        |effectiveGauge a ψ x| ≤ M ∧
        Real.exp (-M) * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ≤
          weightedNorm (sectionFunction n s m a) ψ x ∧
        weightedNorm (sectionFunction n s m a) ψ x ≤
          Real.exp M * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ∧
        (∀ T : RealForm (n + 2) (2 * (n + 1)), PositiveWeight T →
          weightedPair T (fderiv ℝ (effectiveGauge a ψ) x)
            (fderiv ℝ (effectiveGauge a ψ) x) ≤ D * weightedTrace T (omega (n + 2))))

/-- A change of local frame preserves the actual norm and single profile.
The frame change has PLUS log|b|²; this differs from absorbing the existing unit. -/
def SectionFrameContract : Prop :=
  ∀ (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a b : Model (n + 2) → ℂ) (ψ χ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ b Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), b x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω → tsupport χ ⊆ (Ω : Set (Model (n + 2))) →
    ContDiffOn ℝ ∞ (fun x => ψ x + Real.log (Complex.normSq (b x))) Ω ∧
    (∀ x ∈ (Ω : Set (Model (n + 2))),
      weightedNorm (sectionFunction n s m (fun y => b y * a y))
        (fun y => ψ y + Real.log (Complex.normSq (b y))) x =
          weightedNorm (sectionFunction n s m a) ψ x) ∧
    (∀ x ∈ (Ω : Set (Model (n + 2))),
      ddC (fun y => ψ y + Real.log (Complex.normSq (b y))) x = ddC ψ x) ∧
    (∀ k : ℕ, sectionCut n s m (fun y => b y * a y)
      (fun y => ψ y + Real.log (Complex.normSq (b y))) χ k =
        sectionCut n s m a ψ χ k)

/-- Fixed section data precede all mixed psh tuples and C0 bounds. -/
def MixedSectionContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω →
  ∃ C : ℝ, 0 < C ∧
    (∀ k, ContDiff ℝ ∞ (sectionCut n s m a ψ (localCut n r hr) k) ∧
      HasCompactSupport (sectionCut n s m a ψ (localCut n r hr) k) ∧
      tsupport (sectionCut n s m a ψ (localCut n r hr) k) ⊆
        Metric.closedBall (0 : Model (n + 2)) r ∩
          (regularSet n Ω s : Set (Model (n + 2)))) ∧
    (∀ k x, 0 ≤ sectionCut n s m a ψ (localCut n r hr) k x ∧
      sectionCut n s m a ψ (localCut n r hr) k x ≤ localCut n r hr x) ∧
    (∀ K : Set (Model (n + 2)), IsCompact K →
      K ⊆ (regularSet n Ω s : Set (Model (n + 2))) →
      ∀ᶠ k in atTop, ∀ x ∈ K, sectionCut n s m a ψ (localCut n r hr) k x = localCut n r hr x) ∧
    (∀ (u : Fin (n + 2) → Model (n + 2) → ℝ) (A : Fin (n + 2) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R u A →
      (∀ k, Integrable (fun x => sectionError n s m a ψ r hr k x ^ 2 *
          MixedLogMass.density u x) volume ∧
        0 ≤ (∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) ∧
        (∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) ≤
          C / ((k : ℝ) + 1) * ∏ j, A j) ∧
      Tendsto (fun k => ∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x)
        atTop (𝓝 0)) ∧
    (∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R v A →
      (∀ k, Integrable (weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k)) volume ∧
        0 ≤ (∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x) ∧
        (∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x) ≤
          C / ((k : ℝ) + 1) * ∏ j, A j) ∧
      Tendsto (fun k => ∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x)
        atTop (𝓝 0))

/-- Same actual common-domain metrics and physical measures, uniform before the family. -/
def PhysicalSectionContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω →
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (v : ι → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
    (∀ τ, ContDiffOn ℝ ∞ (v τ) Ω) →
    (∀ τ, IsPSHOn (v τ) Ω) →
    (∀ τ x, x ∈ Metric.closedBall 0 R → |v τ x| ≤ A) →
  ∀ g : ι → LocalMetric (n + 1) (regularSet n Ω s),
    (∀ τ, Hermitian (g τ)) →
    (∀ τ x, x ∈ (regularSet n Ω s : Set (Model (n + 2))) →
      fundamentalForm (g τ) x = ddC (v τ) x) →
    let U := regularSet n Ω s
    (∀ (τ : ι) (k : ℕ),
      Integrable (fun x : U => sectionError n s m a ψ r hr k x ^ 2) (physicalMeasure (g τ)) ∧
      Integrable (fun x : U => physicalEnergy (g τ) (sectionError n s m a ψ r hr k) x)
        (physicalMeasure (g τ)) ∧
      IntegrableOn (fun x : U => physicalEnergy (g τ)
        (sectionCut n s m a ψ (localCut n r hr) k) x)
        (UniformCrossingCapacity.innerRegion n Ω s r) (physicalMeasure (g τ)) ∧
      (∫ x : U, sectionError n s m a ψ r hr k x ^ 2 ∂physicalMeasure (g τ)) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : U, physicalEnergy (g τ) (sectionError n s m a ψ r hr k) x
        ∂physicalMeasure (g τ)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : U in UniformCrossingCapacity.innerRegion n Ω s r,
        physicalEnergy (g τ) (sectionCut n s m a ψ (localCut n r hr) k) x
        ∂physicalMeasure (g τ)) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ τ : ι,
      (∫ x : U, sectionError n s m a ψ r hr k x ^ 2 ∂physicalMeasure (g τ)) < ε ∧
      (∫ x : U, physicalEnergy (g τ) (sectionError n s m a ψ r hr k) x
        ∂physicalMeasure (g τ)) < ε ∧
      (∫ x : U in UniformCrossingCapacity.innerRegion n Ω s r,
        physicalEnergy (g τ) (sectionCut n s m a ψ (localCut n r hr) k) x
        ∂physicalMeasure (g τ)) < ε)

/-- Empty divisors and zero exponents are not claimed to have positive energy.
The empty profile is eventually the original bump globally. -/
def SectionBoundaryContract : Prop :=
  (∀ (n : ℕ) (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ χ : Model (n + 2) → ℝ) (k : ℕ),
    sectionFunction n s m a = sectionFunction n (s.filter (fun i => 0 < m i)) m a ∧
    sectionCut n s m a ψ χ k = sectionCut n (s.filter (fun i => 0 < m i)) m a ψ χ k) ∧
  (∀ (n : ℕ) (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ),
    sectionFunction n ∅ m a = a) ∧
  (∀ (n : ℕ) (i : Fin (n + 2)) (ψ χ : Model (n + 2) → ℝ) (k : ℕ),
    sectionCut n {i} (fun _ => 1) (fun _ => 1) ψ χ k = divisorCut (coord n i) ψ χ k) ∧
  (∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
    ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
      Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
    ∀ (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ),
      ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
      ContDiffOn ℝ ∞ ψ Ω →
      ∀ᶠ k in atTop, sectionCut n ∅ m a ψ (localCut n r hr) k = localCut n r hr ∧
        sectionError n ∅ m a ψ r hr k = 0)

/-- Entire proposed local single-section family; no theorem is asserted here. -/
def FullContract : Prop :=
  SectionGeometryContract ∧ SectionFrameContract ∧ MixedSectionContract ∧
    PhysicalSectionContract ∧ SectionBoundaryContract



/-- The defining section is holomorphic on the original coordinate domain. -/
theorem sectionFunction_contDiffOn {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) {a : Model (n + 2) → ℂ} {Ω : Set (Model (n + 2))}
    (ha : ContDiffOn ℂ ∞ a Ω) : ContDiffOn ℂ ∞ (sectionFunction n s m a) Ω := by
  apply ha.mul
  exact contDiffOn_prod fun i _hi => (coord n i).contDiff.contDiffOn.pow (m i)

/-- Absorbing a nonvanishing unit produces the actual smooth effective gauge. -/
theorem effectiveGauge_contDiffOn {d : ℕ} {a : Model d → ℂ} {ψ : Model d → ℝ}
    {Ω : Set (Model d)} (ha : ContDiffOn ℂ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ContDiffOn ℝ ∞ (effectiveGauge a ψ) Ω := by
  apply hψ.sub
  have hq : ContDiffOn ℝ ∞ (fun x => Complex.normSq (a x)) Ω := by
    simpa only [Complex.normSq_eq_norm_sq] using (ha.restrict_scalars ℝ).norm_sq ℂ
  exact hq.log fun x hx => (Complex.normSq_pos.mpr (hne x hx)).ne'

/-- Positive multiplicities give exactly the existing common regular domain. -/
theorem sectionFunction_ne_zero_iff {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {x : Model (n + 2)} (hx : x ∈ Ω) (ha : a x ≠ 0) :
    sectionFunction n s m a x ≠ 0 ↔ x ∈ (regularSet n Ω s : Set (Model (n + 2))) := by
  rw [mem_regularSet_iff]
  simp only [sectionFunction, mul_ne_zero_iff]
  constructor
  · intro h
    refine ⟨hx, fun i hi hz => ?_⟩
    exact (Finset.prod_ne_zero_iff.mp h.2 i hi) (by simp [hz, (hm i hi).ne'])
  · intro h
    exact ⟨ha, Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (h.2 i hi)⟩

/-- Exact norm factorization, including every selected multiplicity. -/
theorem weightedNorm_section {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    {x : Model (n + 2)} (ha : a x ≠ 0) :
    weightedNorm (sectionFunction n s m a) ψ x =
      Real.exp (-effectiveGauge a ψ x) * ∏ i ∈ s, Complex.normSq (coord n i x) ^ m i := by
  have he : Real.exp (-effectiveGauge a ψ x) =
      Real.exp (-ψ x) * Complex.normSq (a x) := by
    rw [effectiveGauge, neg_sub]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (Complex.normSq_pos.mpr ha)]
    ring
  rw [he]
  simp only [weightedNorm, sectionFunction, map_mul, map_prod, map_pow]
  ring

/-- The logarithm of the single section is the weighted sum of its coordinate
logarithms plus the fixed effective gauge, on the genuine regular domain. -/
theorem logLimit_section {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    {x : Model (n + 2)} (ha : a x ≠ 0) (hx : ∀ i ∈ s, coord n i x ≠ 0) :
    logLimit (sectionFunction n s m a) ψ x = effectiveGauge a ψ x +
      ∑ i ∈ s, (m i : ℝ) * logLimit (coord n i) (fun _ => 0) x := by
  have hp : ∀ i ∈ s, Complex.normSq (coord n i x) ^ m i ≠ 0 :=
    fun i hi => pow_ne_zero _ (Complex.normSq_pos.mpr (hx i hi)).ne'
  rw [logLimit, weightedNorm_section s m a ψ ha,
    Real.log_mul (Real.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr hp),
    Real.log_exp, Real.log_prod hp]
  simp only [Real.log_pow, logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul,
    mul_neg, Finset.sum_neg_distrib]
  ring

/-- The actual single-section cutoff is unchanged by a holomorphic frame change. -/
theorem section_frame : SectionFrameContract := by
  intro n Ω s m a b ψ χ hb hne hψ hχ
  have hsmooth : ContDiffOn ℝ ∞ (fun y => ψ y + Real.log (Complex.normSq (b y))) Ω := by
    apply hψ.add
    have hq : ContDiffOn ℝ ∞ (fun y => Complex.normSq (b y)) Ω := by
      simpa only [Complex.normSq_eq_norm_sq] using (hb.restrict_scalars ℝ).norm_sq ℂ
    exact hq.log fun x hx => (Complex.normSq_pos.mpr (hne x hx)).ne'
  have hf : sectionFunction n s m (fun y => b y * a y) =
      fun y => b y * sectionFunction n s m a y := by
    funext y
    simp only [sectionFunction]
    ring
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf]
    exact weightedNorm_frame (sectionFunction n s m a) b ψ (hne x hx)
  · intro x hx
    exact ddC_frame_weight Ω.isOpen hb hne hψ hx
  · intro k
    funext x
    by_cases hzero : χ x = 0
    · simp only [sectionCut, divisorCut, hzero, zero_mul]
    have hx : x ∈ Ω := hχ (subset_tsupport χ hzero)
    simp only [sectionCut, divisorCut, hf,
      HermitianGaugeCapacity.divisorProfile_frame (sectionFunction n s m a) b ψ _ (hne x hx)]


private theorem logLimit_contDiffOn {d : ℕ} {Ω : Set (Model d)}
    {f : Model d → ℂ} {ψ : Model d → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hne : ∀ x ∈ Ω, f x ≠ 0) :
    ContDiffOn ℝ ∞ (logLimit f ψ) Ω :=
  ((contDiffOn_weightedNorm hf hψ).log
    (fun x hx => mt (weightedNorm_eq_zero f ψ x).mp (hne x hx))).neg

/-- The actual real differential retains every multiplicity. -/
theorem fderiv_logLimit_section {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2))) (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {x : Model (n + 2)}
    (hx : x ∈ (regularSet n Ω s : Set (Model (n + 2)))) :
    fderiv ℝ (logLimit (sectionFunction n s m a) ψ) x =
      fderiv ℝ (effectiveGauge a ψ) x +
        ∑ i ∈ s, (m i : ℝ) • fderiv ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  let U := regularSet n Ω s
  have hsub : (U : Set (Model (n + 2))) ⊆ Ω :=
    fun y hy => ((mem_regularSet_iff Ω s y).mp hy).1
  have he : logLimit (sectionFunction n s m a) ψ =ᶠ[𝓝 x]
      (fun y => effectiveGauge a ψ y + ∑ i ∈ s,
        (m i : ℝ) * logLimit (coord n i) (fun _ => 0) y) := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact logLimit_section s m a ψ (hne y (hsub hy))
      ((mem_regularSet_iff Ω s y).mp hy).2
  have hg := ((effectiveGauge_contDiffOn ha hne hψ).contDiffAt
    (Ω.isOpen.mem_nhds (hsub hx))).differentiableAt (by simp)
  have hd (i : Fin (n + 2)) (hi : i ∈ s) :
      DifferentiableAt ℝ (logLimit (coord n i) (fun _ => 0)) x :=
    ((logLimit_contDiffOn (coord n i).contDiff.contDiffOn contDiffOn_const
      (fun y hy => ((mem_regularSet_iff Ω s y).mp hy).2 i hi)).contDiffAt
      (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [he.fderiv_eq]
  convert (hg.hasFDerivAt.add (HasFDerivAt.fun_sum
    (fun i hi => (hd i hi).hasFDerivAt.const_mul (m i : ℝ)))).fderiv using 1

/-- Complete section geometry with constants from fixed smooth data. -/
theorem section_geometry : SectionGeometryContract := by
  intro n r R hr hrR hR Ω hb s m hm a ψ ha hne hψ
  have hη := effectiveGauge_contDiffOn ha hne hψ
  refine ⟨sectionFunction_contDiffOn s m ha, hη, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨sectionFunction_ne_zero_iff Ω s m hm hx (hne x hx),
      weightedNorm_section s m a ψ (hne x hx)⟩
  · intro x hx
    have h := (mem_regularSet_iff Ω s x).mp hx
    exact logLimit_section s m a ψ (hne x h.1) h.2
  · exact fun x hx => fderiv_logLimit_section Ω s m ha hne hψ hx
  obtain ⟨M,D,hM,hD,hbη⟩ := HermitianGaugeCapacity.gauge_bounds n r R hr hrR hR Ω hb
    (fun _ => effectiveGauge a ψ) (fun _ => hη)
  refine ⟨M,D,hM,hD,fun x hx => ?_⟩
  have hh := hbη (0 : Fin (n + 2)) x hx
  have hxa : a x ≠ 0 := hne x (hb ((Metric.closedBall_subset_closedBall hrR.le) hx))
  have hn := HermitianGaugeCapacity.weightedNorm_bounds
    (fun y => ∏ i ∈ s, coord n i y ^ m i) (effectiveGauge a ψ) hh.1
  have hn' : Real.exp (-M) * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ≤
      Real.exp (-effectiveGauge a ψ x) * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ∧
      Real.exp (-effectiveGauge a ψ x) * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) ≤
        Real.exp M * (∏ i ∈ s, Complex.normSq (coord n i x) ^ m i) := by
    simpa only [weightedNorm, map_prod, map_pow] using hn
  rw [weightedNorm_section s m a ψ hxa]
  exact ⟨hh.1,hn'.1,hn'.2,hh.2.2.2.2⟩


private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω) :
    tsupport (localCut n r hr) ⊆ Ω := by
  rw [(localCut n r hr).tsupport_eq]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

/-- Smoothness of the single profile across every crossing, without changing its zero set. -/
theorem sectionCut_contDiff {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ χ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    ContDiff ℝ ∞ (sectionCut n s m a ψ χ k) :=
  contDiff_divisorCut Ω.isOpen (sectionFunction_contDiffOn s m ha) hψ hχ hs k

/-- The actual section cutoff has compact support in the same regular locus. -/
theorem sectionCut_support {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ χ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (k : ℕ) :
    HasCompactSupport (sectionCut n s m a ψ χ k) ∧
      tsupport (sectionCut n s m a ψ χ k) ⊆ tsupport χ ∩ (regularSet n Ω s : Set _) := by
  have h := divisorCut_support Ω.isOpen (sectionFunction_contDiffOn s m ha) hψ hc hs k
  refine ⟨h.1, fun x hx => ?_⟩
  have hh := h.2 hx
  exact ⟨hh.1, (sectionFunction_ne_zero_iff Ω s m hm hh.2.1 (hne x hh.2.1)).mp hh.2.2⟩

private theorem sectionError_tsupport {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    (r : ℝ) (hr : 0 < r) (k : ℕ) :
    tsupport (sectionError n s m a ψ r hr k) ⊆ tsupport (localCut n r hr) := by
  have he : sectionError n s m a ψ r hr k = fun x => localCut n r hr x *
      (divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1) := by
    funext x
    dsimp [sectionError, sectionCut, divisorCut]
    ring
  rw [he]
  exact tsupport_mul_subset_left

private theorem sectionError_smooth_compact {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (k : ℕ) :
    ContDiff ℝ ∞ (sectionError n s m a ψ r hr k) ∧
      HasCompactSupport (sectionError n s m a ψ r hr k) :=
  ⟨(sectionCut_contDiff s m ha hψ (localCut n r hr).contDiff
    (localCut_subset hr hR hb) k).sub (localCut n r hr).contDiff,
    (localCut n r hr).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (sectionError_tsupport s m a ψ r hr k)⟩

/-- Uniform recovery on compact subsets of the common regular domain. -/
theorem sectionCut_eventually_eq_on_compact {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (χ : Model (n + 2) → ℝ)
    {K : Set (Model (n + 2))} (hK : IsCompact K)
    (hKU : K ⊆ (regularSet n Ω s : Set (Model (n + 2)))) :
    ∀ᶠ k in atTop, ∀ x ∈ K, sectionCut n s m a ψ χ k x = χ x := by
  let U := regularSet n Ω s
  have hsub : (U : Set (Model (n + 2))) ⊆ Ω := fun y hy => ((mem_regularSet_iff Ω s y).mp hy).1
  have hn : ∀ y ∈ U, sectionFunction n s m a y ≠ 0 := fun y hy =>
    (sectionFunction_ne_zero_iff Ω s m hm (hsub hy) (hne y (hsub hy))).mpr hy
  have hlog := logLimit_contDiffOn ((sectionFunction_contDiffOn s m ha).mono hsub)
    (hψ.mono hsub) hn
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hlog.continuousOn.mono hKU)
  obtain ⟨N,hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N] with k hk x hx
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hl : logLimit (sectionFunction n s m a) ψ x ≤ (k : ℝ) + 1 :=
    (hM (mem_image_of_mem _ hx)).trans (by linarith)
  have hp : Analysis.CutoffProfile.value
      (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1)) = 1 :=
    Analysis.CutoffProfile.one_of_le_one
      ((div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr (by simpa using hl))
  simp only [sectionCut, divisorCut, divisorProfile, ite_eq_right (hn x (hKU hx)), hp, mul_one]

/-- A single transition band controls every selected coordinate with one shift,
including arbitrary positive multiplicities and a signed fixed effective gauge. -/
theorem section_transition_regularization {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ) {x : Model (n + 2)}
    (ha : a x ≠ 0) (hx : ∀ i ∈ s, coord n i x ≠ 0)
    (hl : ∀ i ∈ s, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {M : ℝ} (hM : |effectiveGauge a ψ x| ≤ M) (q : ℕ) (hq : M ≤ 4 * (q : ℝ))
    (k : ℕ)
    (hD : deriv Analysis.CutoffProfile.value
      (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1)) ≠ 0) :
    ∀ i ∈ s, epsilon (k + q) ≤ weightedNorm (coord n i) (fun _ => 0) x := by
  have ht : 0 < (k : ℝ) + 1 := by positivity
  have hband : logLimit (sectionFunction n s m a) ψ x < 2 * ((k : ℝ) + 1) := by
    apply (div_lt_iff₀ ht).mp
    by_contra h
    exact hD (Analysis.CutoffProfile.deriv_zero_of_ge (not_lt.mp h))
  rw [logLimit_section s m a ψ ha hx] at hband
  intro i hi
  have hmi : (1 : ℝ) ≤ m i := by exact_mod_cast hm i hi
  have hsum : logLimit (coord n i) (fun _ => 0) x ≤
      ∑ j ∈ s, (m j : ℝ) * logLimit (coord n j) (fun _ => 0) x := by
    calc
      _ ≤ (m i : ℝ) * logLimit (coord n i) (fun _ => 0) x := by nlinarith [hl i hi]
      _ ≤ _ := Finset.single_le_sum (fun j hj => mul_nonneg (Nat.cast_nonneg _) (hl j hj)) hi
  have hp : 0 < weightedNorm (coord n i) (fun _ => 0) x :=
    (weightedNorm_nonneg _ _ _).lt_of_ne' (mt (weightedNorm_eq_zero _ _ x).mp (hx i hi))
  calc
    epsilon (k + q) = Real.exp (-4 * (((k + q : ℕ) : ℝ) + 1)) := rfl
    _ ≤ Real.exp (Real.log (weightedNorm (coord n i) (fun _ => 0) x)) := by
      apply Real.exp_le_exp.mpr
      have hm0 := (abs_le.mp hM).1
      change -Real.log (weightedNorm (coord n i) (fun _ => 0) x) ≤ _ at hsum
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = _ := Real.exp_log hp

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



/-- The single-profile logarithmic differential is controlled on its genuine
transition band, with multiplicity squares and no raw logarithmic energy premise. -/
theorem section_profile_energy_shift {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2))) (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    {x : Model (n + 2)} (hx : x ∈ (regularSet n Ω s : Set (Model (n + 2))))
    (hT : PositiveWeight (T x))
    (hl : ∀ i ∈ s, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {M : ℝ} (hM : |effectiveGauge a ψ x| ≤ M)
    (q : ℕ) (hq : M ≤ 4 * (q : ℝ)) (k : ℕ) :
    deriv Analysis.CutoffProfile.value
      (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1)) ^ 2 *
      weightedEnergy T (logLimit (sectionFunction n s m a) ψ) x ≤
    Analysis.CutoffProfile.derivBound ^ 2 * ((s.card : ℝ) + 1) *
      (weightedEnergy T (effectiveGauge a ψ) x + 4 *
        ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
          (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x) := by
  let D := deriv Analysis.CutoffProfile.value
    (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1))
  have hE i : 0 ≤ weightedEnergy T
      (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x := weightedPair_nonneg hT _
  have hG : 0 ≤ weightedEnergy T (effectiveGauge a ψ) x := weightedPair_nonneg hT _
  by_cases hD : D = 0
  · change D^2 * _ ≤ _
    rw [hD, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      (add_nonneg hG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (Finset.sum_nonneg fun i _hi => mul_nonneg (sq_nonneg _) (hE i))))
  have hx' := (mem_regularSet_iff Ω s x).mp hx
  have he := section_transition_regularization s m hm a ψ (hne x hx'.1) hx'.2 hl hM q hq k hD
  have hraw (i : Fin (n + 2)) (hi : i ∈ s) :
      weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x ≤
        4 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x := by
    let z := weightedNorm (coord n i) (fun _ => 0) x
    let e := epsilon (k + q)
    let c := (z + e) / z
    have hz : 0 < z := (weightedNorm_nonneg _ _ _).lt_of_ne'
      (mt (weightedNorm_eq_zero _ _ x).mp (hx'.2 i hi))
    have hc0 : 0 ≤ c := div_nonneg (add_pos hz (epsilon_mem_Ioc _).1).le hz.le
    have hez : e ≤ z := he i hi
    have hc2 : c ≤ 2 := (div_le_iff₀ hz).mpr (by linarith)
    have hc : c^2 ≤ 4 := by nlinarith
    have hid : weightedEnergy T (logLimit (coord n i) (fun _ => 0)) x =
        c^2 * weightedEnergy T (logPotential (coord n i) (fun _ => 0) e) x := by
      unfold weightedEnergy
      rw [coordinate_fderiv_log_regularized i (epsilon_mem_Ioc (k + q)).1 (hx'.2 i hi),
        weightedPair_smul_left, weightedPair_smul_right]
      dsimp only [c,z,e]
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hc (hE i)
  have hsplit : weightedEnergy T (logLimit (sectionFunction n s m a) ψ) x ≤
      ((s.card : ℝ) + 1) * (weightedEnergy T (effectiveGauge a ψ) x +
        4 * ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
          (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x) := by
    unfold weightedEnergy
    rw [fderiv_logLimit_section Ω s m ha hne hψ hx]
    apply (weightedPair_add_finset_bound hT s _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [weightedPair_smul_left, weightedPair_smul_right]
    have hh := mul_le_mul_of_nonneg_left (hraw i hi) (sq_nonneg (m i : ℝ))
    dsimp only [weightedEnergy] at hh
    nlinarith only [hh]
  have hDb : D^2 ≤ Analysis.CutoffProfile.derivBound^2 := by
    apply sq_le_sq.mpr
    simpa only [D, abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using
      Analysis.CutoffProfile.abs_deriv_le_derivBound
        (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1))
  have hh := mul_le_mul hDb hsplit (weightedPair_nonneg hT _) (sq_nonneg _)
  exact hh.trans_eq (by ring)


/-- A fixed effective gauge and multiplicities give a logarithmic majorant
uniform over all subsequent mixed weights. -/
theorem section_log_majorant {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    {x : Model (n + 2)} (ha : a x ≠ 0) (hx : ∀ i, coord n i x ≠ 0)
    (hn : ‖x‖ ≤ 1 / 2) {M : ℝ} (hM : 0 ≤ M) (hη : |effectiveGauge a ψ x| ≤ M) :
    logLimit (sectionFunction n s m a) ψ x ≤
      (M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)) *
        ∑ i, logLimit (coord n i) (fun _ => 0) x := by
  let H := ∑ i, logLimit (coord n i) (fun _ => 0) x
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h0 i : 0 ≤ logLimit (coord n i) (fun _ => 0) x :=
    h4.le.trans (coordinate_log_lower i (hx i) hn)
  have hi i : logLimit (coord n i) (fun _ => 0) x ≤ H :=
    Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hH : Real.log 4 ≤ H := (coordinate_log_lower (0 : Fin (n + 2)) (hx 0) hn).trans (hi 0)
  have hMb : M ≤ (M / Real.log 4) * H := by
    calc
      M = (M / Real.log 4) * Real.log 4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_nonneg hM h4.le)
  have hs : (∑ i ∈ s, (m i : ℝ) * logLimit (coord n i) (fun _ => 0) x) ≤
      (∑ i ∈ s, (m i : ℝ)) * H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (Nat.cast_nonneg _)
  rw [logLimit_section s m a ψ ha (fun i _ => hx i)]
  have hη' := (abs_le.mp hη).2
  change _ ≤ (M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)) * H
  nlinarith only [hMb,hs,hη']

private theorem sectionError_tail {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) {x : Model (n + 2)}
    (ha : a x ≠ 0) (hx : ∀ i, coord n i x ≠ 0)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hL : logLimit (sectionFunction n s m a) ψ x ≤ C * H) :
    sectionError n s m a ψ r hr k x ^ 2 ≤ C * H / ((k : ℝ) + 1) := by
  have hne : sectionFunction n s m a x ≠ 0 :=
    mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))
  have hχ : (localCut n r hr x)^2 ≤ 1 := by
    nlinarith [(localCut n r hr).nonneg (x := x), (localCut n r hr).le_one (x := x)]
  have ht : 0 < (k : ℝ) + 1 := by positivity
  have hp := divisorProfile_mem_Icc (sectionFunction n s m a) ψ ((k : ℝ) + 1) x
  have hbound : (divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1)^2 ≤ 1 := by
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have htail : (divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1)^2 ≤
      C * H / ((k : ℝ) + 1) := by
    by_cases he : logLimit (sectionFunction n s m a) ψ x ≤ (k : ℝ) + 1
    · have hp1 : divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x = 1 := by
        simp only [divisorProfile, ite_eq_right hne]
        exact Analysis.CutoffProfile.one_of_le_one ((div_le_iff₀ ht).mpr (by simpa using he))
      rw [hp1, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact div_nonneg (mul_nonneg hC hH) ht.le
    · exact hbound.trans ((le_div_iff₀ ht).mpr (by have hh := lt_of_not_ge he; linarith))
  calc
    _ = localCut n r hr x ^ 2 *
        (divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1)^2 := by
      dsimp [sectionError, sectionCut, divisorCut]
      ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using htail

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





/-- Mixed mass recovery for the same SINGLE profile, with all multiplicities retained. -/
theorem section_mass_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {M : ℝ} (hM : 0 ≤ M)
    (hbη : ∀ x, x ∈ Metric.closedBall 0 (MixedLogMass.middle r R) →
      |effectiveGauge a ψ x| ≤ M)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} {A : Fin (n + 2) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (fun x => sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) volume ∧
    0 ≤ (∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) ∧
    (∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) ≤
      (M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)) * ((n + 2 : ℕ) : ℝ) *
        MixedLogMass.bound n (MixedLogMass.middle r R) R
          (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 /
          ((k : ℝ) + 1) * ∏ i, A i := by
  have hΩ := Ω.isOpen
  let L := M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  let t : ℝ := (k : ℝ) + 1
  let F := fun x => sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x
  let H := fun i x => logLimit (coord n i) (fun _ => 0) x * MixedLogMass.density u x
  have hm (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
      (∫ x in Metric.ball 0 q, H i x) ≤ B * ∏ j, A j := by
    simpa only [H, logLimit_coord] using (coordinate_ball_mass
      (hr.trans hrq) hqR hR1 hΩ hb hu i).1
  have her := sectionError_smooth_compact hr hR hb s m ha hψ k
  have hsub := (sectionError_tsupport s m a ψ r hr k).trans (localCut_subset hr hR hb)
  have hi : Integrable F := by
    simpa only [F, pow_two, Pi.mul_apply] using
      compact_mul_integrable hΩ (her.1.continuous.mul her.1.continuous)
        (her.2.mul_right (f' := sectionError n s m a ψ r hr k))
        (tsupport_mul_subset_left.trans hsub) (density_continuousOn hΩ hu.1)
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (sectionError n s m a ψ r hr k) := by
      intro h
      have hh := sectionError_tsupport s m a ψ r hr k h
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
      (sectionError_tail s m a ψ hr k (hne x (hb hxR)) hx0 hL
        (Finset.sum_nonneg (fun i _ => (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le.trans
          (coordinate_log_lower i (hx0 i) hnorm)))
        (section_log_majorant s m a ψ (hne x (hb hxR)) hx0 hnorm hM
          (hbη x (Metric.ball_subset_closedBall hx))))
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


private theorem weightedPair_add_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * (weightedPair T p p + weightedPair T q q) := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm ⊢
  linarith


private theorem single_profile_tail {d : ℕ} (f : Model d → ℂ) (ψ : Model d → ℝ)
    {x : Model d} (hne : f x ≠ 0) {t C H : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : logLimit f ψ x ≤ C * H) :
    (divisorProfile f ψ t x - 1)^2 ≤ C * H / t := by
  have hp := divisorProfile_mem_Icc f ψ t x
  by_cases he : logLimit f ψ x ≤ t
  · have hp1 : divisorProfile f ψ t x = 1 := by
      simp only [divisorProfile, ite_eq_right hne]
      exact Analysis.CutoffProfile.one_of_le_one ((div_le_iff₀ ht).mpr (by simpa using he))
    rw [hp1, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (mul_nonneg hC hH) ht.le
  · have hbound : (divisorProfile f ψ t x - 1)^2 ≤ 1 := by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
    exact hbound.trans ((le_div_iff₀ ht).mpr (by have hh := lt_of_not_ge he; linarith))

private theorem single_profile_hasFDerivAt {d : ℕ}
    {U : TopologicalSpace.Opens (Model d)} {f : Model d → ℂ} {ψ : Model d → ℝ}
    (hf : ContDiffOn ℂ ∞ f U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hn : ∀ y ∈ (U : Set (Model d)), f y ≠ 0) (k : ℕ) (x : U) :
    HasFDerivAt (divisorProfile f ψ ((k : ℝ) + 1))
      ((deriv Analysis.CutoffProfile.value (logLimit f ψ x / ((k : ℝ) + 1)) /
        ((k : ℝ) + 1)) • fderiv ℝ (logLimit f ψ) x) (x : Model d) := by
  have hℓ := logLimit_contDiffOn hf hψ hn
  have hd := ((hℓ.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)).hasFDerivAt
  have hdiv : HasFDerivAt (fun y => logLimit f ψ y / ((k : ℝ) + 1))
      ((1 / ((k : ℝ) + 1)) • fderiv ℝ (logLimit f ψ) x) (x : Model d) := by
    convert hd.const_smul (1 / ((k : ℝ) + 1)) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have h := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (logLimit f ψ x / ((k : ℝ) + 1))).hasDerivAt.comp_hasFDerivAt (x : Model d) hdiv
  have he : divisorProfile f ψ ((k : ℝ) + 1) =ᶠ[𝓝 (x : Model d)]
      (fun y => Analysis.CutoffProfile.value (logLimit f ψ y / ((k : ℝ) + 1))) := by
    filter_upwards [(hf.contDiffAt (U.isOpen.mem_nhds x.property)).continuousAt.eventually_ne
      (hn x x.property)] with y hy
    simp only [divisorProfile, ite_eq_right hy]
  apply (h.congr_of_eventuallyEq he).congr_fderiv
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_sectionCut_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ χ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (k : ℕ) (x : regularSet n Ω s) :
    fderiv ℝ (fun y => sectionCut n s m a ψ χ k y - χ y) x =
      (divisorProfile (sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1) • fderiv ℝ χ x +
      (χ x * deriv Analysis.CutoffProfile.value
        (logLimit (sectionFunction n s m a) ψ x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (logLimit (sectionFunction n s m a) ψ) x := by
  have hsub : (regularSet n Ω s : Set (Model (n + 2))) ⊆ Ω :=
    fun y hy => ((mem_regularSet_iff Ω s y).mp hy).1
  have hn : ∀ y ∈ (regularSet n Ω s : Set (Model (n + 2))), sectionFunction n s m a y ≠ 0 :=
    fun y hy => (sectionFunction_ne_zero_iff Ω s m hm (hsub hy) (hne y (hsub hy))).mpr hy
  have hp := single_profile_hasFDerivAt ((sectionFunction_contDiffOn s m ha).mono hsub)
    (hψ.mono hsub) hn k x
  have hc := (hχ.differentiable (by simp) (x : Model (n + 2))).hasFDerivAt
  have hd := ((hc.mul hp).sub hc).fderiv
  change fderiv ℝ (fun y => sectionCut n s m a ψ χ k y - χ y) x = _ at hd
  rw [hd]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  ring

/-- Full quadratic estimate for the actual single-profile error. -/
theorem section_energy_pointwise {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2))) (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {r : ℝ} (hr : 0 < r) (k q : ℕ)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hx : x ∈ (regularSet n Ω s : Set (Model (n + 2)))) (hT : PositiveWeight (T x))
    (hl : ∀ i ∈ s, 0 ≤ logLimit (coord n i) (fun _ => 0) x)
    {M C H : ℝ} (hM : |effectiveGauge a ψ x| ≤ M) (hq : M ≤ 4 * (q : ℝ))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : logLimit (sectionFunction n s m a) ψ x ≤ C * H) :
    weightedEnergy T (sectionError n s m a ψ r hr k) x ≤
      2 * (C * H / ((k : ℝ) + 1) * weightedEnergy T (localCut n r hr) x +
        (localCut n r hr x ^ 2 / ((k : ℝ) + 1)^2) *
          (Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1) *
            (weightedEnergy T (effectiveGauge a ψ) x + 4 *
              ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
                (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x))) := by
  let t : ℝ := (k : ℝ) + 1
  let f := sectionFunction n s m a
  let p := divisorProfile f ψ t x
  let d := deriv Analysis.CutoffProfile.value (logLimit f ψ x / t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx' := (mem_regularSet_iff Ω s x).mp hx
  have hfn := (sectionFunction_ne_zero_iff Ω s m hm hx'.1 (hne x hx'.1)).mpr hx
  have htail := single_profile_tail f ψ hfn ht hC hH hL
  have hshift := section_profile_energy_shift Ω s m hm ha hne hψ hx hT hl hM q hq k
  have hd := fderiv_sectionCut_sub s m hm ha hne hψ (localCut n r hr).contDiff k ⟨x,hx⟩
  change fderiv ℝ (sectionError n s m a ψ r hr k) x = _ at hd
  have hfirst := mul_le_mul_of_nonneg_right htail
    (show 0 ≤ weightedEnergy T (localCut n r hr) x from weightedPair_nonneg hT _)
  have hsecond := mul_le_mul_of_nonneg_left hshift
    (div_nonneg (sq_nonneg (localCut n r hr x)) (sq_nonneg t))
  calc
    _ ≤ 2 * ((p - 1)^2 * weightedEnergy T (localCut n r hr) x +
        (localCut n r hr x * d / t)^2 * weightedEnergy T (logLimit f ψ) x) := by
      unfold weightedEnergy
      rw [hd]
      convert weightedPair_add_bound hT _ _ using 1;
        simp only [weightedPair_smul_left, weightedPair_smul_right]
      dsimp only [p,d,t,f]
      ring
    _ ≤ _ := by
      have hs : (localCut n r hr x * d / t)^2 * weightedEnergy T (logLimit f ψ) x ≤
          (localCut n r hr x ^ 2 / t^2) *
            (Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1) *
              (weightedEnergy T (effectiveGauge a ψ) x + 4 *
                ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
                  (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) := by
        convert hsecond using 1
        · dsimp only [d,f]
          simp only [div_pow, mul_pow]
          ring
      exact mul_le_mul_of_nonneg_left (add_le_add hfirst hs) (by norm_num : (0 : ℝ) ≤ 2)


private theorem section_energy_majorant {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2))) (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {r : ℝ} (hr : 0 < r) (k q : ℕ)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))} {x : Model (n + 2)}
    (hxΩ : x ∈ (Ω : Set (Model (n + 2)))) (hp : PositiveWeight (T x))
    (hx : ∀ i, coord n i x ≠ 0)
    (hl : ∀ i, Real.log 4 ≤ logLimit (coord n i) (fun _ => 0) x)
    {M L D E ρ : ℝ} (hM : |effectiveGauge a ψ x| ≤ M) (hq : M ≤ 4 * (q : ℝ))
    (hL : 0 ≤ L) (_hD : 0 ≤ D) (hE : 0 ≤ E) (hρ : 0 ≤ ρ)
    (hlog : logLimit (sectionFunction n s m a) ψ x ≤
      L * ∑ i, logLimit (coord n i) (fun _ => 0) x)
    (hχ : weightedEnergy T (localCut n r hr) x ≤ D * ρ)
    (hη : weightedEnergy T (effectiveGauge a ψ) x ≤ E * ρ) :
    weightedEnergy T (sectionError n s m a ψ r hr k) x ≤
      ((2 * L * D + 2 * (Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1)) * E /
          Real.log 4) / ((k : ℝ) + 1)) *
        (∑ i, logLimit (coord n i) (fun _ => 0) x * ρ) +
      (8 * (Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1)) /
          ((k : ℝ) + 1)^2) *
        ∑ i ∈ s, (m i : ℝ)^2 * localCut n r hr x^2 *
          weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x := by
  let t : ℝ := (k : ℝ) + 1
  let b : ℝ := Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1)
  let H := ∑ i, logLimit (coord n i) (fun _ => 0) x * ρ
  let G := ∑ i ∈ s, (m i : ℝ)^2 * localCut n r hr x^2 *
    weightedEnergy T (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hn i : 0 ≤ logLimit (coord n i) (fun _ => 0) x := hlog4.le.trans (hl i)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) hρ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : Real.log 4 ≤ ∑ i, logLimit (coord n i) (fun _ => 0) x :=
    (hl 0).trans (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ 0))
  have hχ2 : localCut n r hr x ^ 2 ≤ 1 := by
    nlinarith [(localCut n r hr).nonneg (x := x), (localCut n r hr).le_one (x := x)]
  have hηB : localCut n r hr x^2 * weightedEnergy T (effectiveGauge a ψ) x ≤
      (E / Real.log 4) * H := by
    calc
      _ ≤ 1 * weightedEnergy T (effectiveGauge a ψ) x :=
        mul_le_mul_of_nonneg_right hχ2 (weightedPair_nonneg hp _)
      _ ≤ E * ρ := by simpa using hη
      _ = (E / Real.log 4) * (Real.log 4 * ρ) := by field_simp
      _ ≤ (E / Real.log 4) * ((∑ i, logLimit (coord n i) (fun _ => 0) x) * ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hρ) (div_nonneg hE hlog4.le)
      _ = _ := by simp only [H, Finset.sum_mul]
  have hfirst : L * (∑ i, logLimit (coord n i) (fun _ => 0) x) / t *
      weightedEnergy T (localCut n r hr) x ≤ (L * D / t) * H := by
    have hh := mul_le_mul_of_nonneg_left hχ
      (div_nonneg (mul_nonneg hL (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i))) ht.le)
    convert hh using 1
    simp only [H, ← Finset.sum_mul]
    ring
  have hsecond : localCut n r hr x^2 / t^2 *
      (b * (weightedEnergy T (effectiveGauge a ψ) x + 4 *
        ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
          (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) ≤
      (b * E / Real.log 4 / t) * H + (4 * b / t^2) * G := by
    have hsplit : localCut n r hr x^2 *
        (weightedEnergy T (effectiveGauge a ψ) x + 4 *
          ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
            (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x) =
        localCut n r hr x^2 * weightedEnergy T (effectiveGauge a ψ) x + 4 * G := by
      dsimp only [G]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hscaled := mul_le_mul_of_nonneg_left (add_le_add hηB (le_refl (4 * G)))
      (div_nonneg hb (sq_nonneg t))
    have hrec : 1 / t^2 ≤ 1 / t := by
      apply one_div_le_one_div_of_le ht
      nlinarith
    have hdec := mul_le_mul_of_nonneg_left hrec
      (mul_nonneg (div_nonneg (mul_nonneg hb hE) hlog4.le) hH)
    calc
      _ = (b / t^2) * (localCut n r hr x^2 *
          (weightedEnergy T (effectiveGauge a ψ) x + 4 *
            ∑ i ∈ s, (m i : ℝ)^2 * weightedEnergy T
              (logPotential (coord n i) (fun _ => 0) (epsilon (k + q))) x)) := by ring
      _ = (b / t^2) * (localCut n r hr x^2 * weightedEnergy T (effectiveGauge a ψ) x + 4 * G) :=
        congrArg (fun z => (b / t^2) * z) hsplit
      _ ≤ (b / t^2) * ((E / Real.log 4) * H + 4 * G) := hscaled
      _ = (b * E / Real.log 4 * H) * (1 / t^2) + (4 * b / t^2) * G := by ring
      _ ≤ (b * E / Real.log 4 * H) * (1 / t) + (4 * b / t^2) * G := add_le_add hdec le_rfl
      _ = _ := by ring
  have h := section_energy_pointwise Ω s m hm ha hne hψ hr k q
    ((mem_regularSet_iff Ω s x).mpr ⟨hxΩ, fun i _ => hx i⟩) hp
    (fun i _ => hn i) hM hq hL (Finset.sum_nonneg (fun i _ => hn i)) hlog
  apply h.trans
  convert mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num : (0 : ℝ) ≤ 2) using 1
  dsimp only [b,H,G,t]
  ring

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




/-- Uniform Dirichlet rate for the actual single section profile, including all multiplicities. -/
theorem section_energy_bound (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily (Ω : Set (Model (n + 2))) R v A → ∀ k,
      Integrable (weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k)) volume ∧
      0 ≤ (∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x) ∧
      (∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i := by
  have hΩ := Ω.isOpen
  let χ := localCut n r hr
  let η := effectiveGauge a ψ
  have hη : ContDiffOn ℝ ∞ η Ω := effectiveGauge_contDiffOn ha hne hψ
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound
    (χ.contDiff : ContDiff ℝ ∞ (χ : Model (n + 2) → ℝ)) χ.hasCompactSupport
  obtain ⟨S, hS, hSb⟩ := coordinate_log_energy n r R hr hR hR1
  let q := MixedLogMass.middle r R
  have hrq : r < q := (MixedLogMass.middle_between hR).1
  have hqR : q < R := (MixedLogMass.middle_between hR).2
  obtain ⟨M, E, hM, hE, hME⟩ := HermitianGaugeCapacity.gauge_bounds n q R
    (hr.trans hrq) hqR hR1 Ω hb (fun _ => η) (fun _ => hη)
  obtain ⟨j, hj⟩ := exists_nat_gt M
  have hjM : M ≤ 4 * (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let L := M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : 0 < L := add_pos_of_pos_of_nonneg (div_pos hM hlog4)
    (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i))
  let b : ℝ := Analysis.CutoffProfile.derivBound^2 * ((s.card : ℝ) + 1)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  let P := 2 * L * D + 2 * b * E / Real.log 4
  have hP : 0 < P := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let S' := S * ((j : ℝ) + 1)
  have hS' : 0 < S' := by dsimp [S']; positivity
  let B := MixedLogMass.bound n q R (hr.trans hrq) hqR
  have hB : 0 < B := MixedLogMass.bound_pos n (hr.trans hrq) hqR hR1
  let d : ℝ := n + 2
  let wgt : ℝ := ∑ i ∈ s, (m i : ℝ)^2
  have hwgt : 0 ≤ wgt := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  let C := P * d * B + 8 * b * wgt * S'
  refine ⟨C, add_pos_of_pos_of_nonneg (by dsimp [d]; positivity) (by positivity), ?_⟩
  intro v A hv k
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
  have hmH (i : Fin (n + 2)) : IntegrableOn (H i) (Metric.ball 0 q) volume ∧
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
  let F := weightedEnergy T (sectionError n s m a ψ r hr k)
  have her := sectionError_smooth_compact hr hR hb s m ha hψ k
  have hi : Integrable F := compact_weighted_energy_integrable hΩ
    (energyWeight_contDiffOn hΩ hv.1) her.1 her.2
    ((sectionError_tsupport s m a ψ r hr k).trans (localCut_subset hr hR hb))
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 q) : F x = 0 := by
    have hxe : x ∉ tsupport (sectionError n s m a ψ r hr k) := by
      intro h
      have hh := sectionError_tsupport s m a ψ r hr k h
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
    integrable_finsetSum _ (fun i _ => (hmH i).1)
  have hiG : Integrable (fun x => ∑ i ∈ s, (m i : ℝ)^2 * G i x) :=
    integrable_finsetSum _ (fun i _ => (hg i).1.const_mul _)
  have hHB : (∫ x in Metric.ball 0 q, ∑ i, H i x) ≤ d * B * ∏ i, A i := by
    rw [integral_finsetSum _ (fun i _ => (hmH i).1)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hmH i).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] using hh
  have hGB : (∫ x in Metric.ball 0 q, ∑ i ∈ s, (m i : ℝ)^2 * G i x) ≤
      wgt * S' * t * ∏ i, A i := by
    apply le_trans (setIntegral_le_integral hiG (Eventually.of_forall
      (fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hG0 i x)))))
    rw [integral_finsetSum _ (fun i _ => (hg i).1.const_mul _)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := s) (fun i _ =>
      mul_le_mul_of_nonneg_left (hg i).2 (sq_nonneg (m i : ℝ)))
    simpa only [wgt, ← Finset.sum_mul, ← mul_assoc] using hh
  let c : ℝ := 8 * b / t ^ 2
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 q)]
      (fun x => (P / t) * ∑ i, H i x + c * ∑ i ∈ s, (m i : ℝ)^2 * G i x) := by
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
    have hηE : weightedEnergy T η x ≤ E * MixedLogMass.density w x := by
      have hh := (hME 0 x hxq).2.2.2.2 (T x) hp
      change weightedEnergy T η x ≤ E * weightedTrace (T x) (omega (n + 2)) at hh
      rw [hd]
      nlinarith
    have hmaj := section_energy_majorant Ω s m hm ha hne hψ hr k j (hb hxR) hp hx0 hl
      (hME 0 x hxq).1 hjM hL.le hD.le hE.le (density_nonneg hΩ hws hwp (hb hxR))
      (section_log_majorant s m a ψ (hne x (hb hxR)) hx0 hnorm hM.le (hME 0 x hxq).1) hEb hηE
    convert hmaj using 1
    dsimp only [P,b,c,t,H,G]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hi, integral_nonneg hF0, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 q, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 q, (P / t) * ∑ i, H i x + c * ∑ i ∈ s, (m i : ℝ)^2 * G i x :=
      integral_mono_ae hi.integrableOn ((hiH.const_mul _).add (hiG.integrableOn.const_mul _)) hdom
    _ = (P / t) * (∫ x in Metric.ball 0 q, ∑ i, H i x) +
        c * (∫ x in Metric.ball 0 q, ∑ i ∈ s, (m i : ℝ)^2 * G i x) := by
      rw [integral_add (hiH.const_mul _) (hiG.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (P / t) * (d * B * ∏ i, A i) + c * (wgt * S' * t * ∏ i, A i) :=
      add_le_add (mul_le_mul_of_nonneg_left hHB (by positivity))
        (mul_le_mul_of_nonneg_left hGB (by dsimp [c]; positivity))
    _ = _ := by change _ = C / t * ∏ i, A i; dsimp only [C, c]; field_simp

private theorem reciprocal_rate_tendsto {f : ℕ → ℝ} {C A : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hb : ∀ k, f k ≤ C / ((k : ℝ) + 1) * A) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) * A) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const A
    simpa only [mul_zero, zero_mul, mul_one_div] using h
  exact squeeze_zero h0 hb ht


/-- The full mixed mass and Dirichlet capacity of one SNC defining section. -/
theorem mixed_section : MixedSectionContract := by
  intro n r R hr hR hR1 Ω hb s m hm a ψ ha hne hψ
  obtain ⟨E, hE, hEb⟩ := section_energy_bound n r R hr hR hR1 Ω hb s m hm a ψ ha hne hψ
  obtain ⟨M, D, hM, _, hMb⟩ := HermitianGaugeCapacity.gauge_bounds n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 hR1 Ω hb
    (fun _ => effectiveGauge a ψ) (fun _ => effectiveGauge_contDiffOn ha hne hψ)
  let B := (M / Real.log 4 + ∑ i ∈ s, (m i : ℝ)) * ((n + 2 : ℕ) : ℝ) *
    MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hL : 0 < M / Real.log 4 + ∑ i ∈ s, (m i : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos hM (Real.log_pos (by norm_num)))
      (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
  have hB : 0 < B := mul_pos (mul_pos hL (by positivity))
    (MixedLogMass.bound_pos n (hr.trans (MixedLogMass.middle_between hR).1)
      (MixedLogMass.middle_between hR).2 hR1)
  let C := B + E
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hs := sectionCut_support s m hm ha hne hψ (localCut n r hr).hasCompactSupport
      (localCut_subset hr hR hb) k
    refine ⟨sectionCut_contDiff s m ha hψ (localCut n r hr).contDiff
      (localCut_subset hr hR hb) k, hs.1, ?_⟩
    have hh : tsupport (localCut n r hr : Model (n + 2) → ℝ) = Metric.closedBall 0 r :=
      (localCut n r hr).tsupport_eq
    simpa only [hh] using hs.2
  · intro k x
    exact divisorCut_bounds (sectionFunction n s m a) ψ (localCut n r hr)
      (fun _ => (localCut n r hr).nonneg) k x
  · exact fun _ hK hKU => sectionCut_eventually_eq_on_compact s m hm ha hne hψ
      (localCut n r hr) hK hKU
  · intro u A hu
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hu.2.2.1 i)
    have he (k : ℕ) := section_mass_bound hr hR hR1 hb s m ha hne hψ hM.le
      (fun x hx => (hMb 0 x hx).1) hu k
    have hb' (k : ℕ) : (∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hBC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩
  · intro v A hv
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hv.2.2.1 i)
    have he := hEb v A hv
    have hb' (k : ℕ) : (∫ x, weightedEnergy (energyWeight v) (sectionError n s m a ψ r hr k) x) ≤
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

/-- The single section cutoff and its error have identical physical gradients on the inner region.
-/
theorem physicalEnergy_sectionCut_inner {n : ℕ}
    {Ω : TopologicalSpace.Opens (Model (n + 2))} (s : Finset (Fin (n + 2)))
    {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (m : Fin (n + 2) → ℕ) {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)}
    (hg : Hermitian g) (k : ℕ) (x : regularSet n Ω s) (hx : x ∈ innerRegion n Ω s r) :
    physicalEnergy g (sectionCut n s m a ψ (localCut n r hr) k) x =
      physicalEnergy g (sectionError n s m a ψ r hr k) x := by
  have hχ : ContDiff ℝ ∞ (localCut n r hr : Model (n + 2) → ℝ) := (localCut n r hr).contDiff
  have hc := sectionCut_contDiff s m ha hψ (localCut n r hr).contDiff (localCut_subset hr hR hb) k
  have he := (sectionError_smooth_compact hr hR hb s m ha hψ k).1
  apply physicalEnergy_eq_of_fderiv_eq hg x (hc.differentiable (by simp) x)
    (he.differentiable (by simp) x)
  have hxball : (x : Model (n + 2)) ∈ Metric.ball 0 (localCut n r hr).rIn := by
    simpa only [Metric.mem_ball, dist_zero_right, localCut, innerRegion, Set.mem_ofPred_eq] using hx
  have hdχ : fderiv ℝ (localCut n r hr : Model (n + 2) → ℝ) x = 0 := by
    rw [((localCut n r hr).eventuallyEq_one_of_mem_ball hxball).fderiv_eq]
    change fderiv ℝ (fun _ : Model (n + 2) => (1 : ℝ)) x = 0
    exact fderiv_const_apply 1
  change fderiv ℝ (sectionCut n s m a ψ (localCut n r hr) k) x =
    fderiv ℝ (sectionCut n s m a ψ (localCut n r hr) k -
      (localCut n r hr : Model (n + 2) → ℝ)) x
  rw [fderiv_sub (hc.differentiable (by simp) x)
    (hχ.differentiable (by simp) x), hdχ, sub_zero]

/-- All three physical rates are obtained from native mixed-form estimates and the
actual Riemannian volume, on the full common complement of the coordinate union. -/
theorem physical_recovery (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) (hR1 : R ≤ 1 / 2)
    (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A → ContDiffOn ℝ ∞ v Ω → IsPSHOn v Ω →
      (∀ x ∈ Metric.closedBall 0 R, |v x| ≤ A) →
      ∀ g : LocalMetric (n + 1) (regularSet n Ω s), Hermitian g →
      (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))), fundamentalForm g x = ddC v x) →
      ∀ k,
      Integrable (fun x : regularSet n Ω s => sectionError n s m a ψ r hr k x ^ 2)
        (physicalMeasure g) ∧
      Integrable (fun x : regularSet n Ω s => physicalEnergy g (sectionError n s m a ψ r hr k) x)
        (physicalMeasure g) ∧
      IntegrableOn (fun x : regularSet n Ω s =>
        physicalEnergy g (sectionCut n s m a ψ (localCut n r hr) k) x)
        (innerRegion n Ω s r) (physicalMeasure g) ∧
      (∫ x : regularSet n Ω s, sectionError n s m a ψ r hr k x ^ 2 ∂physicalMeasure g) ≤
        C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s, physicalEnergy g (sectionError n s m a ψ r hr k) x
        ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
      (∫ x : regularSet n Ω s in innerRegion n Ω s r,
        physicalEnergy g (sectionCut n s m a ψ (localCut n r hr) k) x ∂physicalMeasure g) ≤
        C * A ^ (n + 1) / ((k : ℝ) + 1) := by
  obtain ⟨C, hC, hCb⟩ := mixed_section n r R hr hR hR1 Ω hb s m hm a ψ ha hne hψ
  refine ⟨C, hC, ?_⟩
  intro v A hA hv hp hbA g hg hw
  let U := regularSet n Ω s
  let u : Fin (n + 2) → Model (n + 2) → ℝ := fun _ => v
  let w : Fin (n + 1) → Model (n + 2) → ℝ := fun _ => v
  have hfamily (m : ℕ) : PshFamily (Ω : Set (Model (n + 2))) R
      (fun _ : Fin m => v) (fun _ => A) :=
    ⟨fun _ => hv, fun _ => hp, fun _ => hA, fun _ => hbA⟩
  have hm := (hCb.2.2.2.1 u (fun _ => A) (hfamily (n + 2))).1
  have he := (hCb.2.2.2.2 w (fun _ => A) (hfamily (n + 1))).1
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
      Integrable (fun x : U => sectionError n s m a ψ r hr k x ^ 2) (physicalMeasure g) ∧
      (∫ x : U, sectionError n s m a ψ r hr k x ^ 2 ∂physicalMeasure g) =
        (1 / ((n + 2).factorial : ℝ)) *
          ∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x := by
    have ht := Semipositive.physical_integral_of_weighted hg
      (fun x => sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x)
      (fun x : U => sectionError n s m a ψ r hr k x ^ 2) ((n + 2).factorial : ℝ) hfM0
      (fun x => by rw [hwM x]; ring) (hm k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (sectionError n s m a ψ r hr k) :=
      fun h => hx ((sectionError_tsupport s m a ψ r hr k).trans (localCut_subset hr hR hb) h)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have henergy (k : ℕ) :
      Integrable (fun x : U => physicalEnergy g (sectionError n s m a ψ r hr k) x)
        (physicalMeasure g) ∧
      (∫ x : U, physicalEnergy g (sectionError n s m a ψ r hr k) x ∂physicalMeasure g) =
        (1 / ((n + 1).factorial : ℝ)) *
          ∫ x, weightedEnergy (energyWeight w) (sectionError n s m a ψ r hr k) x := by
    have heq (x : U) : weightedEnergy (energyWeight w) (sectionError n s m a ψ r hr k) x =
        ((n + 1).factorial : ℝ) * Kahler.density g x *
          physicalEnergy g (sectionError n s m a ψ r hr k) x := by
      change weightedPair (energyWeight w x) _ _ = _
      rw [hwE x]
      exact weightedEnergy_eq_physicalEnergy hg x
        ((sectionError_smooth_compact hr hR hb s m ha hψ k).1.differentiable (by simp) x)
    have ht := Semipositive.physical_integral_of_weighted hg
      (weightedEnergy (energyWeight w) (sectionError n s m a ψ r hr k))
      (fun x : U => physicalEnergy g (sectionError n s m a ψ r hr k) x) ((n + 1).factorial : ℝ) hfE0
      heq (he k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq s
    intro x hx
    have hn : x ∉ tsupport (sectionError n s m a ψ r hr k) :=
      fun h => hx ((sectionError_tsupport s m a ψ r hr k).trans (localCut_subset hr hR hb) h)
    simp only [weightedEnergy, fderiv_of_notMem_tsupport ℝ hn, weightedPair_zero_left]
  have hbm (k : ℕ) : (∫ x : U, sectionError n s m a ψ r hr k x ^ 2 ∂physicalMeasure g) ≤
      C * A ^ (n + 2) / ((k : ℝ) + 1) := by
    rw [(hmass k).2]
    calc
      _ ≤ ∫ x, sectionError n s m a ψ r hr k x ^ 2 * MixedLogMass.density u x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (hm k).2.1 hfM
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 2) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (hm k).2.2
      _ = _ := by ring
  have hbe (k : ℕ) : (∫ x : U, physicalEnergy g (sectionError n s m a ψ r hr k) x
      ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) := by
    rw [(henergy k).2]
    calc
      _ ≤ ∫ x, weightedEnergy (energyWeight w) (sectionError n s m a ψ r hr k) x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (he k).2.1 hfE
      _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 1) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (he k).2.2
      _ = _ := by ring
  intro k
  have hinner : MeasurableSet (innerRegion n Ω s r) :=
    (isOpen_lt continuous_subtype_val.norm continuous_const).measurableSet
  have hiEq : (fun x : U => physicalEnergy g (sectionError n s m a ψ r hr k) x) =ᵐ[
      (physicalMeasure g).restrict (innerRegion n Ω s r)]
      (fun x : U => physicalEnergy g (sectionCut n s m a ψ (localCut n r hr) k) x) := by
    filter_upwards [ae_restrict_mem hinner] with x hx
    exact (physicalEnergy_sectionCut_inner s hr hR hb m ha hψ hg k x hx).symm
  refine ⟨(hmass k).1, (henergy k).1, ((henergy k).1.integrableOn).congr hiEq, hbm k, hbe k, ?_⟩
  calc
    _ = ∫ x : U in innerRegion n Ω s r,
        physicalEnergy g (sectionError n s m a ψ r hr k) x ∂physicalMeasure g :=
      integral_congr_ae hiEq.symm
    _ ≤ ∫ x : U, physicalEnergy g (sectionError n s m a ψ r hr k) x ∂physicalMeasure g :=
      setIntegral_le_integral (henergy k).1 (Eventually.of_forall
        (fun x => physicalEnergy_nonneg g _ x))
    _ ≤ _ := hbe k

/-- Uniform physical capacity for every member of the original common C0 family. -/
theorem physical_family : PhysicalSectionContract := by
  intro n r R hr hR hR1 Ω hb s m hm a ψ ha hne hψ
  obtain ⟨C, hC, hCb⟩ := physical_recovery n r R hr hR hR1 Ω hb s m hm a ψ ha hne hψ
  refine ⟨C, hC, ?_⟩
  intro ι v A hA hv hp hbA g hg hw
  have hrate (a : ι) := hCb (v a) A hA (hv a) (hp a) (hbA a) (g a) (hg a) (hw a)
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



/-- Dropping zero multiplicities preserves the actual section and its single profile. -/
theorem sectionFunction_filter {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) :
    sectionFunction n s m a = sectionFunction n (s.filter (fun i => 0 < m i)) m a := by
  funext x
  apply congrArg (fun z => a x * z)
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hm : m i = 0 := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)
  simp only [hm, pow_zero]

/-- An empty divisor has eventually zero error, including a nonconstant nowhere-zero unit. -/
theorem sectionCut_empty_eventually {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (m : Fin (n + 2) → ℕ) {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ∀ᶠ k in atTop, sectionCut n ∅ m a ψ (localCut n r hr) k = localCut n r hr ∧
      sectionError n ∅ m a ψ r hr k = 0 := by
  have hsub : tsupport (localCut n r hr) ⊆ (regularSet n Ω ∅ : Set (Model (n + 2))) := by
    intro x hx
    exact (mem_regularSet_iff Ω ∅ x).mpr
      ⟨localCut_subset hr hR hb hx, fun i hi => False.elim (Finset.notMem_empty i hi)⟩
  have he := sectionCut_eventually_eq_on_compact ∅ m (by simp) ha hne hψ
    (localCut n r hr) (localCut n r hr).hasCompactSupport hsub
  filter_upwards [he] with k hk
  have hf : sectionCut n ∅ m a ψ (localCut n r hr) k = localCut n r hr := by
    funext x
    by_cases hx : x ∈ tsupport (localCut n r hr)
    · exact hk x hx
    · simp only [sectionCut, divisorCut, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  refine ⟨hf, ?_⟩
  funext x
  simp only [sectionError, hf, Pi.zero_apply, sub_self]

/-- All degenerate multiplicity and empty-divisor conclusions retain the same profile. -/
theorem section_boundary : SectionBoundaryContract := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n s m a ψ χ k
    have h := sectionFunction_filter s m a
    exact ⟨h, congrArg (fun f => divisorCut f ψ χ k) h⟩
  · intro n m a
    funext x
    simp only [sectionFunction, Finset.prod_empty, mul_one]
  · intro n i ψ χ k
    change divisorCut (sectionFunction n {i} (fun _ => 1) (fun _ => 1)) ψ χ k = _
    congr 1
    funext x
    simp only [sectionFunction, Finset.prod_singleton, pow_one, one_mul]
  · intro n r R hr hR _hR1 Ω hb m a ψ ha hne hψ
    exact sectionCut_empty_eventually hr hR hb m ha hne hψ

/-- The complete approved single-section geometry, frame, mixed and physical capacity family. -/
theorem full_contract : FullContract :=
  ⟨section_geometry, section_frame, mixed_section, physical_family, section_boundary⟩

end DifferentialGeometry.ComplexDifferential.SNCSectionCapacity
