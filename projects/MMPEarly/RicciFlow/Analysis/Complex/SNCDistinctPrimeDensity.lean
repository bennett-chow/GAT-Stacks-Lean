/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import RicciFlow.Analysis.Complex.CanonicalHermitianChartVolume
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Distinct reduced-prime density on the original smooth resolution

This module proves the six approved analytic density contracts and eight concrete
consumers, including both sharp nonintegrability boundaries. It retains the original
sections, metrics, physical volume, factorial normalization, every admissible common
exponent, and all compact-away derivatives. The final conjunction is
`FCapacityDistinctPrimeDensity.Proof.wholeNativePackage`.

The original-X/resolution producer and actual adapted-measure producer (G1/G2)
remain separate obligations. This theorem does not establish PengMMP37 or D = delta_in.
-/

section PortPengC1DensityOriginal
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."

noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace FCapacityDistinctPrimeDensity
universe uM uV uI

/-- The native Pi model used by the frozen #772 family, in every dimension. -/
abbrev Model (n : ℕ) := Fin n → ℂ

/-- Closed coordinate polydisc in the original complex Pi model. -/
def closedPolydisc (n : ℕ) (R : ℝ) : Set (Model n) := {z | ∀ k, ‖z k‖ ≤ R}
/-- Open coordinate polydisc in the original complex Pi model. -/
def openPolydisc (n : ℕ) (R : ℝ) : Set (Model n) := {z | ∀ k, ‖z k‖ < R}

/-- A real exponent greater than one satisfying every negative discrepancy threshold. -/
def admissibleExponent {ι : Type uI} (a : ι → ℝ) (q : ℝ) : Prop :=
  1 < q ∧ ∀ i, a i < 0 → -1 < q * a i

/-- Existence of one common admissible exponent for the finite discrepancy family. -/
def ExponentChoiceContract : Prop :=
  ∀ (ι : Type uI) [Fintype ι] (a : ι → ℝ), (∀ i, -1 < a i) →
    ∃ q : ℝ, admissibleExponent a q

/-- The native basis-normalized Haar measure need not be the coordinate volume.
    This positive finite conversion factor must be proved, never set to one. -/
def NativeHaarConversionContract : Prop :=
  ∀ n : ℕ,
    let coordinateVolume : @Measure (Model n) (borel (Model n)) :=
      (congrArg (@Measure (Model n)) (BorelSpace.measurable_eq (α := Model n))).mp
        (volume : Measure (Model n))
    ∃ cHaar : ℝ, 0 < cHaar ∧
      modelHaar (E := Model n) = ENNReal.ofReal cHaar • coordinateVolume

/-- Union of the zero loci of the actual indexed squared norms. -/
def exceptional {A : Type*} {ι : Type uI} (r : ι → A → ℝ) : Set A :=
  {x | ∃ i, r i x = 0}

/-- Zero extension is an explicit representative choice, not a definition of p*Ω. -/
def density {A : Type*} {ι : Type uI} [Fintype ι]
    (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (x : A) : ℝ := by
  classical
  exact if x ∈ exceptional r then 0 else b x * ∏ i, (r i x) ^ (a i)

/-- The same indexed product with the common positive regularization parameter. -/
def regularized {A : Type*} {ι : Type uI} [Fintype ι]
    (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ)
    (ε : ℕ → ℝ) (j : ℕ) (x : A) : ℝ :=
  b x * ∏ i, (r i x + ε j) ^ (a i)

/-- All estimates are conclusions. In particular neither MemLp nor a mass bound
    is a field of the chart data or an input to either main contract. -/
def DensityConclusions {A : Type*} [MeasurableSpace A]
    {ι : Type uI} [Fintype ι] (ν : Measure A)
    (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ) (q : ℝ) : Prop :=
  let F := density r a b
  let Fj := regularized r a b ε
  let Ω := ν.withDensity (fun x => ENNReal.ofReal (F x))
  let Ωj := fun j => ν.withDensity (fun x => ENNReal.ofReal (Fj j x))
  ν (exceptional r) = 0 ∧ 0 < ν univ ∧ ν univ < (⊤ : ℝ≥0∞) ∧
  (∀ᵐ x ∂ν, 0 < F x) ∧ (∀ j, ∀ᵐ x ∂ν, 0 < Fj j x) ∧
  MemLp F (ENNReal.ofReal q) ν ∧ (∀ j, MemLp (Fj j) (ENNReal.ofReal q) ν) ∧
  Tendsto (fun j => eLpNorm (fun x => Fj j x - F x) (ENNReal.ofReal q) ν)
    atTop (𝓝 0) ∧
  Integrable F ν ∧ (∀ j, Integrable (Fj j) ν) ∧
  Tendsto (fun j => ∫ x, Fj j x ∂ν) atTop (𝓝 (∫ x, F x ∂ν)) ∧
  Ω (exceptional r) = 0 ∧ (∀ j, Ωj j (exceptional r) = 0) ∧
  Ω univ = ENNReal.ofReal (∫ x, F x ∂ν) ∧
  (∀ j, Ωj j univ = ENNReal.ofReal (∫ x, Fj j x ∂ν)) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    eLpNorm F (ENNReal.ofReal q) ν ≤ ENNReal.ofReal C ∧
    (∀ j, eLpNorm (Fj j) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal C) ∧
    c ≤ (∫ x, F x ∂ν) ∧ (∫ x, F x ∂ν) ≤ C ∧
    ∀ j, c ≤ (∫ x, Fj j x ∂ν) ∧ (∫ x, Fj j x ∂ν) ≤ C

/-- Smooth convergence means uniform convergence of every real derivative on
    every compact subset of the stated open regular locus. -/
def SmoothAway (n : ℕ) (U : Set (Model n))
    (F : Model n → ℝ) (Fj : ℕ → Model n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F U ∧ (∀ j, ContDiffOn ℝ ∞ (Fj j) U) ∧
  ∀ (k : ℕ) (K : Set (Model n)), IsCompact K → K ⊆ U →
    TendstoUniformlyOn (fun j z => iteratedFDeriv ℝ k (Fj j) z)
      (fun z => iteratedFDeriv ℝ k F z) atTop K

/-- Present components use an injective assignment to coordinates. Absent
    components retain their positive smooth squared norms, INCLUDING ε_j. -/
def localNorms (n : ℕ) {ι : Type uI} [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n)
    (u : ι → Model n → ℝ) (i : ι) (z : Model n) : ℝ :=
  if hi : i ∈ s then u i z * Complex.normSq (z (κ ⟨i, hi⟩)) else u i z

/-- The analytic chart theorem at EVERY admissible q, allowing the global proof
    to choose one q before selecting the finite chart cover. -/
def LocalDensityContract : Prop :=
  ∀ (n : ℕ) (ι : Type uI) [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n)
    (a : ι → ℝ) (u : ι → Model n → ℝ) (b v : Model n → ℝ)
    (ε : ℕ → ℝ) (R q : ℝ),
    0 < R → (∀ i, -1 < a i) → admissibleExponent a q →
    (∀ i, ContDiffOn ℝ ∞ (u i) (openPolydisc n (2 * R))) →
    (∀ i z, z ∈ openPolydisc n (2 * R) → 0 < u i z) →
    ContDiffOn ℝ ∞ b (openPolydisc n (2 * R)) →
    ContDiffOn ℝ ∞ v (openPolydisc n (2 * R)) →
    (∀ z ∈ openPolydisc n (2 * R), 0 < b z ∧ 0 < v z) →
    (∀ j, 0 < ε j) → Antitone ε → Tendsto ε atTop (𝓝 0) →
    let r := localNorms n s κ u
    let ν := (volume.restrict (closedPolydisc n R)).withDensity
      (fun z => ENNReal.ofReal (v z))
    DensityConclusions ν r a b ε q ∧
    SmoothAway n (openPolydisc n (2 * R) \ exceptional r)
      (density r a b) (regularized r a b ε)

section OriginalBundles
variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {V : ι → M → Type uV}
  [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
  [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
  [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i x, IsScalarTower ℝ ℂ (V i x)]
  [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
  [∀ i, FiberBundle ℂ (V i)]
  [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
  [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)]

/-- Same individual sections, simultaneous holomorphic coordinates, actual
    frames and units, exponent ONE, and distinct coordinate labels. These are
    geometric SNC data; no norm estimate or analytic conclusion is a field. -/
structure ReducedPrimeChart
    (σ : ∀ i, HolSection (E := Model n) (V := V i)) (x : M) where
  /-- The actual simultaneous holomorphic chart of the original manifold. -/
  chart : PartialDiffeomorph 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) (Model n) M ∞
  /-- The chart domain contains its coordinate origin. -/
  zero_mem : (0 : Model n) ∈ chart.source
  /-- The coordinate origin maps to the specified original point. -/
  center : chart 0 = x
  /-- The original prime indices meeting this chart. -/
  present : Finset ι
  /-- Distinct present primes have distinct coordinate labels. -/
  coordinate : {i // i ∈ present} ↪ Fin n
  /-- Actual local sections of the original indexed line bundles. -/
  frameSection : ∀ i y, V i y
  /-- Each section is a rank-one holomorphic frame on the chart target. -/
  frame : ∀ i, IsLocalFrameOn 𝓘(ℂ, Model n) ℂ ∞
    (fun _ : Fin 1 => frameSection i) chart.target
  /-- The actual nowhere-zero holomorphic coefficient factors. -/
  unit : ι → Model n → ℂ
  /-- Each coefficient factor is holomorphic on the chart domain. -/
  unit_smooth : ∀ i, ContDiffOn ℂ ∞ (unit i) chart.source
  /-- No coefficient factor vanishes on the chart domain. -/
  unit_nonzero : ∀ i z, z ∈ chart.source → unit i z ≠ 0
  /-- Each original section has its actual reduced coordinate factorization. -/
  coefficient : ∀ i z, z ∈ chart.source →
    (frame i).coeff 0 (chart z) (σ i (chart z)) =
      if hi : i ∈ present then unit i z * z (coordinate ⟨i, hi⟩) else unit i z

/-- Extract the actual squared norms from the actual Hermitian fibers; this
    equality is a proposed OUTPUT, not a hypothesis of the density theorem. -/
def ReducedNormExtractionContract : Prop :=
  ∀ (σ : ∀ i, HolSection (E := Model n) (V := V i))
    (H : ∀ i, LineMetric (E := Model n) (V := V i)),
    (∀ i, IsHermitian (H i)) → ∀ (x : M) (c : ReducedPrimeChart σ x),
    let u := fun i z => (H i).inner (c.chart z)
      (c.frameSection i (c.chart z)) (c.frameSection i (c.chart z)) *
        Complex.normSq (c.unit i z)
    (∀ i, ContDiffOn ℝ ∞ (u i) c.chart.source) ∧
    (∀ i z, z ∈ c.chart.source → 0 < u i z) ∧
    ∀ i z, z ∈ c.chart.source →
      normSquare (H i) (σ i) (c.chart z) = localNorms n c.present c.coordinate u i z

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M] [Nonempty M]

/-- Complete smooth resolution-side density family, with the actual sections
    and the original fixed physical metric. It does not construct X or p. -/
def ResolvedDensityContract : Prop :=
  ∀ (σ : ∀ i, HolSection (E := Model n) (V := V i))
    (H : ∀ i, LineMetric (E := Model n) (V := V i))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) M),
    (∀ i, IsHermitian (H i)) →
    (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x),
      g.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
    (ComplexManifold.canonicalFundamentalForm g).exteriorDerivative = 0 →
    (∀ x, Nonempty (ReducedPrimeChart σ x)) →
    ∀ (a : ι → ℝ) (b : M → ℝ) (ε : ℕ → ℝ),
      (∀ i, -1 < a i) → ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ b →
      (∀ x, 0 < b x) → (∀ j, 0 < ε j) → Antitone ε → Tendsto ε atTop (𝓝 0) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let ν := ENNReal.ofReal (Nat.factorial n : ℝ) •
        riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
      let r := fun i x => normSquare (H i) (σ i) x
      (∃ q : ℝ, admissibleExponent a q) ∧
      (∀ q : ℝ, admissibleExponent a q → DensityConclusions ν r a b ε q) ∧
      (∀ j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (regularized r a b ε j)) ∧
      (∀ (x : M) (c : ReducedPrimeChart σ x),
        SmoothAway n {z | z ∈ c.chart.source ∧ c.chart z ∉ exceptional r}
          (fun z => density r a b (c.chart z))
          (fun j z => regularized r a b ε j (c.chart z)))
end OriginalBundles

/-- Literal physical normalization and actual chart transport, separately
    visible so that neither the reference measure nor its factorial is hidden.
    The density is relative to the DG native modelHaar, not silently to volume. -/
def PhysicalChartContract : Prop :=
  ∀ (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) M),
    (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x),
      g.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
    ∀ c : PartialDiffeomorph 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) (Model n) M ∞,
      (∀ z ∈ c.source,
        let D := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c z
        let «ω» := ComplexManifold.canonicalFundamentalForm g
        paramDensity g c z =
          |ContinuousAlternatingMap.twoFormWedgePower («ω» (c z)) n
            (fun k => D (DifferentialGeometry.AnalyticMMP.nativeComplexFrame n k))| /
              (Nat.factorial n : ℝ) ∧
        0 < ContinuousAlternatingMap.twoFormWedgePower («ω» (c z)) n
          (fun k => D (DifferentialGeometry.AnalyticMMP.ordinaryComplexFrame n k)) /
            (Nat.factorial n : ℝ)) ∧
      (∀ K : Set (Model n), IsCompact K → K ⊆ c.source →
        @Measure.map (Model n) M (borel (Model n)) (borel M) c
          (((modelHaar (E := Model n)).restrict K).withDensity
          (fun z => ENNReal.ofReal (paramDensity g c z))) = μ.restrict (c '' K))

/-- One literal conjunction for whole-family statement review. It retains all
    original contexts, and still does NOT assert a producer from a klt X. -/
def WholeAnalyticContract : Prop :=
  ExponentChoiceContract.{uI} ∧ NativeHaarConversionContract ∧
  LocalDensityContract.{uI} ∧ PhysicalChartContract.{uM} ∧
  ∀ (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M] [Nonempty M]
    (ι : Type uI) [Fintype ι] [DecidableEq ι] (V : ι → M → Type uV)
    [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
    [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
    [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
    [∀ i x, IsScalarTower ℝ ℂ (V i x)]
    [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
    [∀ i, FiberBundle ℂ (V i)]
    [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
    [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)],
      ReducedNormExtractionContract (n := n) (M := M) (V := V) ∧
      ResolvedDensityContract (n := n) (M := M) (V := V)

end FCapacityDistinctPrimeDensity

end

end PortPengC1DensityOriginal

section PortC1ScalarCore
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
open DifferentialGeometry.Integral.Measure
namespace FCapacityDistinctPrimeDensity.Proof

private theorem isAddHaarMeasure_cast {E : Type*} [AddGroup E] [TopologicalSpace E]
    {m m' : MeasurableSpace E} (h : m = m') (μ : @Measure E m)
    [@Measure.IsAddHaarMeasure E _ _ m μ] :
    @Measure.IsAddHaarMeasure E _ _ m' ((congrArg (@Measure E) h).mp μ) := by
  cases h
  change @Measure.IsAddHaarMeasure E _ _ m μ
  infer_instance

/-- The native basis Haar measure differs from coordinate volume by a positive finite scalar. -/
theorem nativeHaarConversion : NativeHaarConversionContract := by
  intro n
  let coordinateVolume : @Measure (Model n) (borel (Model n)) :=
    (congrArg (@Measure (Model n)) (BorelSpace.measurable_eq (α := Model n))).mp
      (volume : Measure (Model n))
  have hcoord : @Measure.IsAddHaarMeasure (Model n) _ _ (borel (Model n))
      coordinateVolume := isAddHaarMeasure_cast
        (BorelSpace.measurable_eq (α := Model n)) (volume : Measure (Model n))
  let : MeasurableSpace (Model n) := borel (Model n)
  let : BorelSpace (Model n) := ⟨rfl⟩
  let : Measure.IsAddHaarMeasure coordinateVolume := hcoord
  let c := Measure.addHaarScalarFactor (modelHaar (E := Model n)) coordinateVolume
  refine ⟨(c : ℝ), ?_, ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (modelHaar (E := Model n)) coordinateVolume
  · simpa only [c, coordinateVolume, ENNReal.ofReal_coe_nnreal,
      Measure.coe_nnreal_smul] using
      (Measure.isAddLeftInvariant_eq_smul (modelHaar (E := Model n)) coordinateVolume)

/-- The radial power on a complex disc is integrable above the real-dimensional threshold. -/
theorem integrableOn_complex_norm_rpow (t R : ℝ) (ht : -2 < t) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ t) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -t) (by norm_num) ?_ ?_ ?_
  · simpa using (show -t < 2 by linarith)
  · filter_upwards with z
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) t)]
  · exact (measurable_norm.pow_const t).aestronglyMeasurable

/-- Coordinate polydiscs are literal products of complex closed balls. -/
theorem closedPolydisc_eq_pi (n : ℕ) (R : ℝ) :
    closedPolydisc n R = Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℂ) R) := by
  ext z
  simp [closedPolydisc, Metric.mem_closedBall, dist_zero_right]

/-- Restricting the original Pi volume gives the product of the restricted coordinate volumes. -/
theorem volume_restrict_closedPolydisc (n : ℕ) (R : ℝ) :
    (volume : Measure (Model n)).restrict (closedPolydisc n R) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℂ).restrict (Metric.closedBall 0 R)) := by
  rw [closedPolydisc_eq_pi, volume_pi, Measure.restrict_pi_pi]

/-- Squared-norm powers of exponent greater than minus one are integrable on every closed disc. -/
theorem integrableOn_complex_normSq_rpow (a R : ℝ) (ha : -1 < a) :
    IntegrableOn (fun z : ℂ => Complex.normSq z ^ a) (Metric.closedBall 0 R) := by
  have h := (integrableOn_complex_norm_rpow (2 * a) (R + 1) (by linarith)).mono_set
    (Metric.closedBall_subset_ball (by linarith : R < R + 1))
  have hr (z : ℂ) : Complex.normSq z ^ a = ‖z‖ ^ (2 * a) := by
    simpa only [Complex.normSq_eq_norm_sq, Nat.cast_ofNat] using
      (Real.rpow_natCast_mul (norm_nonneg z) 2 a).symm
  simpa only [hr] using h

/-- Distinct-coordinate squared-norm powers have an integrable product on the polydisc. -/
theorem integrableOn_polydisc_normSq_product (n : ℕ) (R : ℝ) (a : Fin n → ℝ)
    (ha : ∀ k, -1 < a k) :
    IntegrableOn (fun z : Model n => ∏ k, Complex.normSq (z k) ^ a k)
      (closedPolydisc n R) := by
  change Integrable _ (volume.restrict (closedPolydisc n R))
  rw [volume_restrict_closedPolydisc]
  exact Integrable.fintype_prod fun k => integrableOn_complex_normSq_rpow (a k) R (ha k)

/-- Every coordinate hyperplane is null in the original Pi coordinate volume. -/
theorem volume_coordinate_hyperplane (n : ℕ) (k : Fin n) :
    (volume : Measure (Model n)) {z | z k = 0} = 0 := by
  exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℂ))
    (i := k) (measure_singleton (0 : ℂ))

/-- The complex radial threshold is sharp, including its nonintegrable endpoint. -/
theorem integrableOn_complex_norm_rpow_iff (t R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ t) (Metric.ball 0 R) ↔ -2 < t := by
  calc
    _ ↔ IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • y ^ t)
        (Ioo 0 R) := integrableOn_fun_norm_addHaar
          (volume : Measure ℂ) (f := fun y : ℝ => y ^ t) (r := R)
    _ ↔ IntegrableOn (fun y : ℝ => y ^ (1 + t)) (Ioo 0 R) := by
      apply integrableOn_congr_fun _ measurableSet_Ioo
      intro y hy
      norm_num
      rw [Real.rpow_add hy.1, Real.rpow_one]
    _ ↔ -2 < t := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]
      constructor <;> intro h <;> linarith

/-- Admissibility also controls all nonnegative discrepancies. -/
theorem admissibleExponent_mul_gt_neg_one {ι : Type*} (a : ι → ℝ) (q : ℝ)
    (hq : admissibleExponent a q) (i : ι) : -1 < q * a i := by
  by_cases hi : a i < 0
  · exact hq.2 i hi
  · have hmul : 0 ≤ q * a i := mul_nonneg (le_of_lt (lt_trans zero_lt_one hq.1))
      (le_of_not_gt hi)
    linarith

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1ScalarCore

section PortC1CoordinateLp
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace FCapacityDistinctPrimeDensity.Proof

/-- Distinct indexed coordinate factors are integrable at the sharp individual thresholds. -/
theorem integrableOn_polydisc_embedded_product {n : ℕ} {ι : Type*} [Fintype ι]
    (κ : ι ↪ Fin n) (R : ℝ) (a : ι → ℝ) (ha : ∀ i, -1 < a i) :
    IntegrableOn (fun z : Model n => ∏ i, Complex.normSq (z (κ i)) ^ a i)
      (closedPolydisc n R) := by
  classical
  let b : Fin n → ℝ := Function.extend κ a 0
  have hb (k : Fin n) : -1 < b k := by
    by_cases hk : ∃ i, κ i = k
    · obtain ⟨i, rfl⟩ := hk
      simpa only [b, κ.injective.extend_apply] using ha i
    · simp only [b, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
      norm_num
  have heq (z : Model n) : (∏ k, Complex.normSq (z k) ^ b k) =
      ∏ i, Complex.normSq (z (κ i)) ^ a i := by
    calc
      (∏ k, Complex.normSq (z k) ^ b k) =
          ∏ k ∈ Finset.univ.map κ, Complex.normSq (z k) ^ b k := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro k _ hk
        have hk' : ¬ ∃ i, κ i = k := by simpa only [Finset.mem_map,
          Finset.mem_univ, true_and] using hk
        rw [show b k = 0 from Function.extend_apply' _ _ _ hk', Real.rpow_zero]
      _ = ∏ i, Complex.normSq (z (κ i)) ^ a i := by
        simp only [Finset.prod_map, b, κ.injective.extend_apply]
  simpa only [heq] using integrableOn_polydisc_normSq_product n R b hb

/-- The Lq condition for a distinct-coordinate monomial is exactly supplied by its scaled
individual exponents; no product of arbitrary Lq functions is used. -/
theorem memLp_polydisc_embedded_product {n : ℕ} {ι : Type*} [Fintype ι]
    (κ : ι ↪ Fin n) (R : ℝ) (a : ι → ℝ) (q : ℝ) (hq : 0 < q)
    (ha : ∀ i, -1 < q * a i) :
    MemLp (fun z : Model n => ∏ i, Complex.normSq (z (κ i)) ^ a i)
      (ENNReal.ofReal q) (volume.restrict (closedPolydisc n R)) := by
  have hm : Measurable (fun z : Model n => ∏ i, Complex.normSq (z (κ i)) ^ a i) := by
    apply Finset.measurable_prod
    intro i _
    exact (Complex.continuous_normSq.comp (continuous_apply (κ i))).measurable.pow_const _
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
  have heq (z : Model n) : ‖∏ i, Complex.normSq (z (κ i)) ^ a i‖ ^
      (ENNReal.ofReal q).toReal = ∏ i, Complex.normSq (z (κ i)) ^ (q * a i) := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (Complex.normSq_nonneg _) _), ENNReal.toReal_ofReal hq.le,
      ← Real.finsetProd_rpow]
    · apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_mul (Complex.normSq_nonneg _), mul_comm (a i) q]
    · intro i _
      exact Real.rpow_nonneg (Complex.normSq_nonneg _) _
  simpa only [heq, IntegrableOn] using
    integrableOn_polydisc_embedded_product κ R (fun i => q * a i) ha

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1CoordinateLp

section PortC1PolydiscGeometry
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace FCapacityDistinctPrimeDensity.Proof


/-- The actual closed coordinate polydisc is compact in every dimension, including zero. -/
theorem isCompact_closedPolydisc (n : ℕ) (R : ℝ) : IsCompact (closedPolydisc n R) := by
  rw [closedPolydisc_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

/-- A positive-radius polydisc has positive finite original coordinate volume. -/
theorem volume_closedPolydisc_pos_finite (n : ℕ) (R : ℝ) (hR : 0 < R) :
    0 < (volume : Measure (Model n)) (closedPolydisc n R) ∧
      (volume : Measure (Model n)) (closedPolydisc n R) < ∞ := by
  refine ⟨?_, (isCompact_closedPolydisc n R).measure_lt_top⟩
  apply (Metric.measure_ball_pos (volume : Measure (Model n)) (0 : Model n) hR).trans_le
  apply measure_mono
  intro z hz k
  have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (norm_le_pi_norm z k).trans hz'.le

/-- The closed radius-R polydisc lies in the open radius-2R polydisc. -/
theorem closedPolydisc_subset_openPolydisc_double (n : ℕ) {R : ℝ} (hR : 0 < R) :
    closedPolydisc n R ⊆ openPolydisc n (2 * R) := by
  intro z hz k
  exact (hz k).trans_lt (by linarith)

/-- A bounded nonnegative density gives an upper comparison with the original measure. -/
theorem withDensity_le_const_smul {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {v : A → ℝ} {C : ℝ} (hv : ∀ᵐ x ∂μ, v x ≤ C) :
    μ.withDensity (fun x => ENNReal.ofReal (v x)) ≤ ENNReal.ofReal C • μ := by
  rw [← withDensity_const]
  exact withDensity_mono (hv.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

/-- Positive original units make the exceptional set null on the polydisc. -/
theorem localNorms_exceptional_null {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ) (R : ℝ)
    (hu : ∀ i z, z ∈ closedPolydisc n R → 0 < u i z) :
    (volume.restrict (closedPolydisc n R)) (exceptional (localNorms n s κ u)) = 0 := by
  have hcoords : ∀ᵐ z ∂(volume : Measure (Model n)), ∀ i, z (κ i) ≠ 0 := by
    rw [ae_all_iff]
    intro i
    simpa only [ae_iff, not_not] using volume_coordinate_hyperplane n (κ i)
  have hgood : ∀ᵐ z ∂volume.restrict (closedPolydisc n R),
      z ∉ exceptional (localNorms n s κ u) := by
    filter_upwards [ae_restrict_mem (isCompact_closedPolydisc n R).measurableSet,
      ae_restrict_of_ae hcoords] with z hz hn
    rintro ⟨i, hi⟩
    have hp : 0 < localNorms n s κ u i z := by
      unfold localNorms
      split
      · exact mul_pos (hu i z hz) (Complex.normSq_pos.mpr (hn _))
      · exact hu i z hz
    exact hp.ne' hi
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hgood

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1PolydiscGeometry

section PortC1LocalBounds
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FCapacityDistinctPrimeDensity.Proof


/-- The fixed upper factor retains both the sign of the discrepancy and the common epsilon bound. -/
def powerBound (d U T E a : ℝ) : ℝ := if a < 0 then d ^ a else (U * T + E) ^ a

/-- The power bound is positive for positive unit bounds and positive regularization range. -/
theorem powerBound_pos {d U T E a : ℝ} (hd : 0 < d) (hU : 0 ≤ U)
    (hT : 0 ≤ T) (hE : 0 < E) : 0 < powerBound d U T E a := by
  unfold powerBound
  split
  · exact Real.rpow_pos_of_pos hd _
  · exact Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg hU hT) hE) _

/-- A perturbed local factor is bounded by a fixed constant times its negative coordinate power. -/
theorem regularized_power_le {d U T E u t ε a : ℝ} (hd : 0 < d)
    (hdu : d ≤ u) (huU : u ≤ U) (ht : 0 < t) (htT : t ≤ T)
    (hε : 0 ≤ ε) (hεE : ε ≤ E) :
    (u * t + ε) ^ a ≤ powerBound d U T E a * t ^ min a 0 := by
  by_cases ha : a < 0
  · rw [powerBound, ite_eq_left ha, min_eq_left ha.le]
    calc
      (u * t + ε) ^ a ≤ (d * t) ^ a :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hd ht)
          ((mul_le_mul_of_nonneg_right hdu ht.le).trans (le_add_of_nonneg_right hε)) ha.le
      _ = d ^ a * t ^ a := Real.mul_rpow hd.le ht.le
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    have hu : 0 ≤ u := (hd.trans_le hdu).le
    rw [powerBound, ite_eq_right ha, min_eq_right ha0, Real.rpow_zero, mul_one]
    apply Real.rpow_le_rpow (add_nonneg (mul_nonneg hu ht.le) hε) _ ha0
    exact add_le_add (mul_le_mul huU htT ht.le (hu.trans huU)) hεE

/-- Positive continuous functions on a compact set admit simultaneous positive lower
and upper constants, including the empty compact set. -/
theorem compact_positive_bounds {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) {f : A → ℝ} (hf : ContinuousOn f K)
    (hp : ∀ x ∈ K, 0 < f x) :
    ∃ d U : ℝ, 0 < d ∧ 0 < U ∧ ∀ x ∈ K, d ≤ f x ∧ f x ≤ U := by
  obtain ⟨d, hd, hdf⟩ := hK.exists_forall_le' hf hp
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf
  refine ⟨d, max 1 B, hd, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  exact ⟨hdf x hx, (hB (mem_image_of_mem f hx)).trans (le_max_right _ _)⟩

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1LocalBounds

section PortC1DominatedLp
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace FCapacityDistinctPrimeDensity.Proof

/-- A pointwise null sequence dominated by one Lp function converges in Lp for finite positive p. -/
theorem tendsto_eLpNorm_zero_of_dominated {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {μ : Measure A} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : ℕ → A → E} {g : A → ℝ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : MemLp g p μ) (hbound : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) p μ) atTop (𝓝 0) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hmeas (j : ℕ) : AEMeasurable (fun x => ‖f j x‖ₑ ^ p.toReal) μ :=
    (hf j).enorm.pow_const _
  have hb (j : ℕ) : (fun x => ‖f j x‖ₑ ^ p.toReal) ≤ᵐ[μ]
      (fun x => ‖g x‖ₑ ^ p.toReal) := by
    filter_upwards [hbound j] with x hx
    exact ENNReal.rpow_le_rpow (by simpa only [enorm_le_iff_norm_le] using hx) hp.le
  have hl : ∀ᵐ x ∂μ, Tendsto (fun j => ‖f j x‖ₑ ^ p.toReal) atTop
      (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [hlim] with x hx
    simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hp] using
      hx.enorm.ennrpow_const p.toReal
  have hI := tendsto_lintegral_of_dominated_convergence'
    (fun x => ‖g x‖ₑ ^ p.toReal) hmeas hb
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hg).ne hl
  have hI0 : Tendsto (fun j => ∫⁻ x, ‖f j x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using hI
  have hn (j : ℕ) : eLpNorm (f j) p μ =
      (∫⁻ x, ‖f j x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (hf j)
  simpa only [hn, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
    hI0.ennrpow_const (1 / p.toReal)

/-- A positive convergent sequence with positive limit has common positive
lower and upper bounds. -/
theorem exists_common_positive_bounds {m : ℕ → ℝ} {l : ℝ}
    (hm : ∀ j, 0 < m j) (hl : 0 < l) (h : Tendsto m atTop (𝓝 l)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ c ≤ l ∧ l ≤ C ∧ ∀ j, c ≤ m j ∧ m j ≤ C := by
  obtain ⟨B, hB⟩ := (h.inv₀ hl.ne').bddAbove_range
  obtain ⟨U, hU⟩ := h.bddAbove_range
  let L := max 1 (max B l⁻¹)
  let C := max 1 (max U l)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1 / L, C, one_div_pos.mpr hL, hC, ?_, ?_, ?_⟩
  · simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr hl)
        ((le_max_right B l⁻¹).trans (le_max_right 1 _))
  · exact (le_max_right U l).trans (le_max_right 1 _)
  · intro j
    constructor
    · simpa only [one_div, inv_inv] using
        one_div_le_one_div_of_le (inv_pos.mpr (hm j))
          ((hB ⟨j, rfl⟩).trans ((le_max_left B l⁻¹).trans (le_max_right 1 _)))
    · exact (hU ⟨j, rfl⟩).trans ((le_max_left U l).trans (le_max_right 1 _))

/-- An almost everywhere positive integrable function has positive mass for any nonzero measure. -/
theorem integral_pos_of_ae_pos {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hμ : 0 < μ Set.univ) (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hf).mpr
  have hs : Function.support f =ᵐ[μ] Set.univ := by
    filter_upwards [hp] with x hx
    change (f x ≠ 0) = True
    exact propext ⟨fun _ => trivial, fun _ => hx.ne'⟩
  rwa [measure_congr hs]

/-- The total with-density mass equals the ordinary integral
for a nonnegative integrable density. -/
theorem withDensity_mass {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ f x) :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) Set.univ =
      ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hf hp).symm

/-- Domination produces the entire measure-theoretic density package. The geometric producer
must separately construct this majorant from its unchanged chart data. -/
theorem densityConclusions_of_domination {A ι : Type*} [MeasurableSpace A] [Fintype ι]
    (μ : Measure A) (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ)
    (q : ℝ) (hq : 1 < q) (hμpos : 0 < μ Set.univ) (hμfin : μ Set.univ < ∞)
    (hE : μ (exceptional r) = 0)
    (hF : AEStronglyMeasurable (density r a b) μ)
    (hFj : ∀ j, AEStronglyMeasurable (regularized r a b ε j) μ)
    (hp : ∀ᵐ x ∂μ, 0 < density r a b x)
    (hpj : ∀ j, ∀ᵐ x ∂μ, 0 < regularized r a b ε j x)
    (g : A → ℝ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hbound : ∀ᵐ x ∂μ, ‖density r a b x‖ ≤ ‖g x‖)
    (hboundj : ∀ j, ∀ᵐ x ∂μ, ‖regularized r a b ε j x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => regularized r a b ε j x) atTop
      (𝓝 (density r a b x))) : DensityConclusions μ r a b ε q := by
  let : IsFiniteMeasure μ := ⟨hμfin⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  have hfLp := hg.of_le hF hbound
  have hfjLp (j : ℕ) := hg.of_le (hFj j) (hboundj j)
  have hfi := hfLp.integrable hq1
  have hfji (j : ℕ) := (hfjLp j).integrable hq1
  have hgi := hg.integrable hq1
  have hconv : Tendsto (fun j => eLpNorm
      (fun x => regularized r a b ε j x - density r a b x) (ENNReal.ofReal q) μ)
      atTop (𝓝 0) := by
    apply tendsto_eLpNorm_zero_of_dominated (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top (fun j => (hFj j).sub hF) (hg.norm.const_mul 2)
    · intro j
      filter_upwards [hboundj j, hbound] with x hj hx
      calc
        ‖regularized r a b ε j x - density r a b x‖ ≤
            ‖regularized r a b ε j x‖ + ‖density r a b x‖ := norm_sub_le _ _
        _ ≤ ‖g x‖ + ‖g x‖ := add_le_add hj hx
        _ = ‖2 * ‖g x‖‖ := by rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]; norm_num; ring
    · filter_upwards [hlim] with x hx
      simpa only [Pi.sub_apply, sub_self] using hx.sub_const (density r a b x)
  have hmass := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    hFj hgi.norm hboundj hlim
  have hmpos := integral_pos_of_ae_pos hμpos hfi hp
  have hmjpos (j : ℕ) := integral_pos_of_ae_pos hμpos (hfji j) (hpj j)
  obtain ⟨c, C₀, hc, hC₀, hcl, hlC, hjbounds⟩ :=
    exists_common_positive_bounds hmjpos hmpos hmass
  let C := max C₀ (eLpNorm g (ENNReal.ofReal q) μ).toReal
  have hCC : C₀ ≤ C := le_max_left _ _
  have hNorm : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C := by
    calc
      eLpNorm g (ENNReal.ofReal q) μ =
          ENNReal.ofReal (eLpNorm g (ENNReal.ofReal q) μ).toReal :=
        (ENNReal.ofReal_toReal hg.ne).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨hE, hμpos, hμfin, hp, hpj, hfLp, hfjLp, hconv, hfi, hfji, hmass,
    withDensity_absolutelyContinuous _ _ hE,
    (fun _ => withDensity_absolutelyContinuous _ _ hE),
    withDensity_mass hfi (hp.mono fun _ h => h.le),
    (fun j => withDensity_mass (hfji j) ((hpj j).mono fun _ h => h.le)),
    c, C, hc, hC₀.trans_le hCC, ?_, ?_, hcl, hlC.trans hCC, ?_⟩
  · exact (eLpNorm_mono_ae hF hbound).trans hNorm
  · intro j
    exact (eLpNorm_mono_ae (hFj j) (hboundj j)).trans hNorm
  · intro j
    exact ⟨(hjbounds j).1, (hjbounds j).2.trans hCC⟩

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1DominatedLp

section PortC1LocalDensity
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace FCapacityDistinctPrimeDensity.Proof


/-- The base factor is a single coordinate squared norm for a present prime and one otherwise. -/
def localBase (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (κ : {i // i ∈ s} ↪ Fin n) (i : ι) (z : Model n) : ℝ :=
  if hi : i ∈ s then Complex.normSq (z (κ ⟨i, hi⟩)) else 1

/-- Factor the actual local norm without removing the regularization of absent primes. -/
theorem localNorms_eq_mul_base (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ) (i : ι) (z : Model n) :
    localNorms n s κ u i z = u i z * localBase n s κ i z := by
  unfold localNorms localBase
  split
  · rfl
  · exact (mul_one _).symm

/-- Positive indexed squared norms identify the zero-extended density with its literal product. -/
theorem density_eq_product_of_pos {A ι : Type*} [Fintype ι]
    (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (x : A) (hr : ∀ i, 0 < r i x) :
    density r a b x = b x * ∏ i, r i x ^ a i := by
  have he : x ∉ exceptional r := fun ⟨i, hi⟩ => (hr i).ne' hi
  simp only [density, ite_eq_right he]

/-- At every point off the exceptional set, the original regularizations converge pointwise. -/
theorem tendsto_regularized_of_pos {A ι : Type*} [Fintype ι]
    (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (x : A) (hr : ∀ i, 0 < r i x) :
    Tendsto (fun j => regularized r a b ε j x) atTop (𝓝 (density r a b x)) := by
  rw [density_eq_product_of_pos r a b x hr]
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro i _
  have hbase : Tendsto (fun j => r i x + ε j) atTop (𝓝 (r i x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (hr i).ne')).tendsto.comp hbase

/-- The full indexed base product equals the distinct present-coordinate monomial. -/
theorem localBase_product (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (a : ι → ℝ) (z : Model n) :
    (∏ i, localBase n s κ i z ^ a i) =
      ∏ i : {i // i ∈ s}, Complex.normSq (z (κ i)) ^ a i := by
  classical
  calc
    (∏ i, localBase n s κ i z ^ a i) = ∏ i ∈ s, localBase n s κ i z ^ a i := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [localBase, hi]
    _ = ∏ i : {i // i ∈ s}, Complex.normSq (z (κ i)) ^ a i := by
      rw [Finset.prod_subtype s (fun _ => Iff.rfl)]
      apply Finset.prod_congr rfl
      intro i _
      simp [localBase, i.property]


/-- Every base factor is nonnegative, before removing any exceptional point. -/
theorem localBase_nonneg (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (κ : {i // i ∈ s} ↪ Fin n) (i : ι) (z : Model n) : 0 ≤ localBase n s κ i z := by
  unfold localBase
  split
  · exact Complex.normSq_nonneg _
  · exact zero_le_one

/-- Every present base factor has the actual coordinate radius bound. -/
theorem localBase_le (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (κ : {i // i ∈ s} ↪ Fin n) (R : ℝ) (hR : 0 < R) (i : ι) (z : Model n)
    (hz : z ∈ closedPolydisc n R) :
    localBase n s κ i z ≤ if i ∈ s then R ^ 2 else 1 := by
  unfold localBase
  split
  · rename_i hi
    rw [Complex.normSq_eq_norm_sq]
    have hk := hz (κ ⟨i, hi⟩)
    nlinarith [norm_nonneg (z (κ ⟨i, hi⟩))]
  · exact le_rfl

/-- Away from the actual exceptional set all base factors are strictly positive. -/
theorem localBase_pos_of_regular (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ) (z : Model n)
    (hz : z ∉ exceptional (localNorms n s κ u)) (i : ι) :
    0 < localBase n s κ i z := by
  apply lt_of_le_of_ne (localBase_nonneg n s κ i z)
  intro he
  apply hz
  refine ⟨i, ?_⟩
  rw [localNorms_eq_mul_base, ← he, mul_zero]

/-- The negative-power base monomial lies in every admissible Lq space. -/
theorem memLp_localBase_negative {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (R : ℝ) (a : ι → ℝ) (q : ℝ)
    (hq : admissibleExponent a q) :
    MemLp (fun z => ∏ i, localBase n s κ i z ^ min (a i) 0)
      (ENNReal.ofReal q) (volume.restrict (closedPolydisc n R)) := by
  simp only [localBase_product]
  apply memLp_polydisc_embedded_product κ R (fun i => min (a i) 0) q
    (zero_lt_one.trans hq.1)
  intro i
  by_cases hi : a i < 0
  · simpa only [min_eq_left hi.le] using hq.2 i hi
  · rw [min_eq_right (le_of_not_gt hi), mul_zero]
    norm_num

/-- Compact positive units produce a single Lq majorant for every regularization,
with the absent components and their epsilon terms retained in the factor estimates. -/
theorem local_majorant {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ)
    (a : ι → ℝ) (b : Model n → ℝ) (ε : ℕ → ℝ) (R q : ℝ)
    (hR : 0 < R) (hq : admissibleExponent a q)
    (hu : ∀ i, ContinuousOn (u i) (closedPolydisc n R))
    (hup : ∀ i z, z ∈ closedPolydisc n R → 0 < u i z)
    (hb : ContinuousOn b (closedPolydisc n R))
    (hbp : ∀ z ∈ closedPolydisc n R, 0 < b z)
    (hε : ∀ j, 0 < ε j) (hεanti : Antitone ε) :
    ∃ g : Model n → ℝ,
      MemLp g (ENNReal.ofReal q) (volume.restrict (closedPolydisc n R)) ∧
      ∀ z ∈ closedPolydisc n R, z ∉ exceptional (localNorms n s κ u) →
        ‖density (localNorms n s κ u) a b z‖ ≤ ‖g z‖ ∧
        ∀ j, ‖regularized (localNorms n s κ u) a b ε j z‖ ≤ ‖g z‖ := by
  classical
  choose d U hd hU hdu using fun i =>
    compact_positive_bounds (isCompact_closedPolydisc n R) (hu i) (hup i)
  obtain ⟨db, B, _, hB, hbB⟩ :=
    compact_positive_bounds (isCompact_closedPolydisc n R) hb hbp
  let T : ι → ℝ := fun i => if i ∈ s then R ^ 2 else 1
  let C : ℝ := B * ∏ i, powerBound (d i) (U i) (T i) (ε 0) (a i)
  let G : Model n → ℝ := fun z => ∏ i, localBase n s κ i z ^ min (a i) 0
  have hT (i : ι) : 0 ≤ T i := by dsimp only [T]; split <;> positivity
  have hC : 0 < C := mul_pos hB (Finset.prod_pos fun i _ =>
    powerBound_pos (hd i) (hU i).le (hT i) (hε 0))
  have hG (z : Model n) : 0 ≤ G z := Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (localBase_nonneg n s κ i z) _
  refine ⟨fun z => C * G z, (memLp_localBase_negative s κ R a q hq).const_mul C, ?_⟩
  intro z hz he
  have ht (i : ι) := localBase_pos_of_regular n s κ u z he i
  have hr (i : ι) : 0 < localNorms n s κ u i z := by
    rw [localNorms_eq_mul_base]
    exact mul_pos (hup i z hz) (ht i)
  have hprod (δ : ℝ) (hδ : 0 ≤ δ) (hδE : δ ≤ ε 0) :
      b z * ∏ i, (localNorms n s κ u i z + δ) ^ a i ≤ C * G z := by
    calc
      b z * ∏ i, (localNorms n s κ u i z + δ) ^ a i ≤
          B * ∏ i, (localNorms n s κ u i z + δ) ^ a i :=
        mul_le_mul_of_nonneg_right (hbB z hz).2 (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (add_nonneg (hr i).le hδ) _)
      _ ≤ B * ∏ i, (powerBound (d i) (U i) (T i) (ε 0) (a i) *
          localBase n s κ i z ^ min (a i) 0) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        apply Finset.prod_le_prod₀
        · intro i _
          exact Real.rpow_nonneg (add_nonneg (hr i).le hδ) _
        · intro i _
          rw [localNorms_eq_mul_base]
          exact regularized_power_le (hd i) (hdu i z hz).1 (hdu i z hz).2 (ht i)
            (localBase_le n s κ R hR i z hz) hδ hδE
      _ = C * G z := by rw [Finset.prod_mul_distrib]; exact (mul_assoc _ _ _).symm
  constructor
  · rw [density_eq_product_of_pos _ _ _ _ hr,
      Real.norm_of_nonneg (mul_nonneg (hbp z hz).le (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (hr i).le _)), Real.norm_of_nonneg (mul_nonneg hC.le (hG z))]
    simpa only [add_zero] using hprod 0 le_rfl (hε 0).le
  · intro j
    rw [regularized, Real.norm_of_nonneg (mul_nonneg (hbp z hz).le
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hr i).le (hε j).le) _)),
      Real.norm_of_nonneg (mul_nonneg hC.le (hG z))]
    exact hprod (ε j) (hε j).le (hεanti (Nat.zero_le j))


/-- The actual local norms are continuous wherever their original unit factors are continuous. -/
theorem localNorms_continuousOn {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ)
    (K : Set (Model n)) (hu : ∀ i, ContinuousOn (u i) K) (i : ι) :
    ContinuousOn (localNorms n s κ u i) K := by
  by_cases hi : i ∈ s
  · have heq : localNorms n s κ u i =
        fun z => u i z * Complex.normSq (z (κ ⟨i, hi⟩)) := by
      funext z
      simp only [localNorms, dite_eq_left hi]
    rw [heq]
    exact (hu i).mul
      (Complex.continuous_normSq.comp (continuous_apply (κ ⟨i, hi⟩))).continuousOn
  · have heq : localNorms n s κ u i = u i := by
      funext z
      simp only [localNorms, dite_eq_right hi]
    rw [heq]
    exact hu i

/-- The positive continuous local volume density gives a positive finite measure
and an upper scalar comparison with the original coordinate volume. -/
theorem weighted_polydisc_bounds {n : ℕ} (R : ℝ) (hR : 0 < R) (v : Model n → ℝ)
    (hv : ContinuousOn v (closedPolydisc n R))
    (hvp : ∀ z ∈ closedPolydisc n R, 0 < v z) :
    let μ := (volume : Measure (Model n)).restrict (closedPolydisc n R)
    let ν := μ.withDensity (fun z => ENNReal.ofReal (v z))
    0 < ν univ ∧ ν univ < ∞ ∧ ∃ V : ℝ, ν ≤ ENNReal.ofReal V • μ := by
  dsimp only
  let K := closedPolydisc n R
  let μ := (volume : Measure (Model n)).restrict K
  have hK := isCompact_closedPolydisc n R
  have hKae : ∀ᵐ z ∂μ, z ∈ K := ae_restrict_mem hK.measurableSet
  have hμpos : 0 < μ univ := by
    simpa only [μ, Measure.restrict_apply_univ] using
      (volume_closedPolydisc_pos_finite n R hR).1
  have hvi : Integrable v μ := by
    change IntegrableOn v K
    exact hv.integrableOn_compact hK
  have hvpos : ∀ᵐ z ∂μ, 0 < v z := hKae.mono fun z hz => hvp z hz
  have hmass := withDensity_mass hvi (hvpos.mono fun _ h => h.le)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmass]
    exact ENNReal.ofReal_pos.mpr (integral_pos_of_ae_pos hμpos hvi hvpos)
  · rw [hmass]
    exact ENNReal.ofReal_lt_top
  · obtain ⟨dv, V, _, _, hvV⟩ := compact_positive_bounds hK hv hvp
    exact ⟨V, withDensity_le_const_smul (hKae.mono fun z hz => (hvV z hz).2)⟩

/-- Positive measurable factors give a positive measurable density family
and pointwise convergence. -/
theorem density_family_properties {A ι : Type*} [MeasurableSpace A] [Fintype ι]
    (μ : Measure A) (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ)
    (hrm : ∀ i, AEMeasurable (r i) μ) (hbm : AEMeasurable b μ)
    (hrp : ∀ᵐ z ∂μ, ∀ i, 0 < r i z) (hbp : ∀ᵐ z ∂μ, 0 < b z)
    (hε : ∀ j, 0 < ε j) (hεlim : Tendsto ε atTop (𝓝 0)) :
    AEStronglyMeasurable (density r a b) μ ∧
    (∀ j, AEStronglyMeasurable (regularized r a b ε j) μ) ∧
    (∀ᵐ z ∂μ, 0 < density r a b z) ∧
    (∀ j, ∀ᵐ z ∂μ, 0 < regularized r a b ε j z) ∧
    (∀ᵐ z ∂μ, Tendsto (fun j => regularized r a b ε j z) atTop (𝓝 (density r a b z))) := by
  have hraw : AEStronglyMeasurable (fun z => b z * ∏ i, r i z ^ a i) μ := by
    convert
      (hbm.mul (Finset.aemeasurable_prod Finset.univ
        (fun i _ => (hrm i).pow_const (a i)))).aestronglyMeasurable using 1
    ext z
    simp only [Pi.mul_apply, Finset.prod_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hraw.congr
    filter_upwards [hrp] with z hz
    exact (density_eq_product_of_pos r a b z hz).symm
  · intro j
    change AEStronglyMeasurable (fun z => b z * ∏ i, (r i z + ε j) ^ a i) μ
    convert
      (hbm.mul (Finset.aemeasurable_prod Finset.univ (fun i _ =>
        ((hrm i).add (aemeasurable_const (b := ε j))).pow_const (a i)))).aestronglyMeasurable
        using 1
    ext z
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.add_apply]
  · filter_upwards [hbp, hrp] with z hb hrz
    rw [density_eq_product_of_pos r a b z hrz]
    exact mul_pos hb (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hrz i) _)
  · intro j
    filter_upwards [hbp, hrp] with z hb hrz
    exact mul_pos hb (Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos (add_pos (hrz i) (hε j)) _)
  · filter_upwards [hrp] with z hz
    exact tendsto_regularized_of_pos r a b ε hεlim z hz

/-- All density conclusions on the actual weighted polydisc follow from compact positive units.
The majorant is constructed in the proof, rather than assumed in this local producer. -/
theorem localDensityConclusions {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (a : ι → ℝ)
    (u : ι → Model n → ℝ) (b v : Model n → ℝ) (ε : ℕ → ℝ) (R q : ℝ)
    (hR : 0 < R) (hq : admissibleExponent a q)
    (hu : ∀ i, ContinuousOn (u i) (closedPolydisc n R))
    (hup : ∀ i z, z ∈ closedPolydisc n R → 0 < u i z)
    (hb : ContinuousOn b (closedPolydisc n R))
    (hv : ContinuousOn v (closedPolydisc n R))
    (hbp : ∀ z ∈ closedPolydisc n R, 0 < b z)
    (hvp : ∀ z ∈ closedPolydisc n R, 0 < v z)
    (hε : ∀ j, 0 < ε j) (hεanti : Antitone ε) (hεlim : Tendsto ε atTop (𝓝 0)) :
    DensityConclusions ((volume.restrict (closedPolydisc n R)).withDensity
      (fun z => ENNReal.ofReal (v z))) (localNorms n s κ u) a b ε q := by
  let K := closedPolydisc n R
  let μ := (volume : Measure (Model n)).restrict K
  let ν := μ.withDensity (fun z => ENNReal.ofReal (v z))
  let r := localNorms n s κ u
  have hK := isCompact_closedPolydisc n R
  have hKm : MeasurableSet K := hK.measurableSet
  have hνac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hKae : ∀ᵐ z ∂μ, z ∈ K := ae_restrict_mem hKm
  have hνK : ∀ᵐ z ∂ν, z ∈ K := hνac.ae_le hKae
  obtain ⟨hνpos, hνfin, V, hνle⟩ := weighted_polydisc_bounds R hR v hv hvp
  have hEμ : μ (exceptional r) = 0 := localNorms_exceptional_null s κ u R hup
  have hEν : ν (exceptional r) = 0 := hνac hEμ
  have hregular : ∀ᵐ z ∂ν, z ∉ exceptional r := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hEν
  have hrp : ∀ᵐ z ∂ν, ∀ i, 0 < r i z := by
    filter_upwards [hνK, hregular] with z hz he i
    rw [show r i z = u i z * localBase n s κ i z from
      localNorms_eq_mul_base n s κ u i z]
    exact mul_pos (hup i z hz) (localBase_pos_of_regular n s κ u z he i)
  have hrm (i : ι) : AEMeasurable (r i) ν :=
    ((localNorms_continuousOn s κ u K hu i).aemeasurable hKm).mono_ac hνac
  have hbm : AEMeasurable b ν := (hb.aemeasurable hKm).mono_ac hνac
  obtain ⟨hF, hFj, hp, hpj, hlim⟩ := density_family_properties ν r a b ε hrm hbm hrp
    (hνK.mono fun z hz => hbp z hz) hε hεlim
  obtain ⟨g, hg, hgb⟩ := local_majorant s κ u a b ε R q hR hq hu hup hb hbp hε hεanti
  apply densityConclusions_of_domination ν r a b ε q hq.1 hνpos hνfin hEν hF hFj hp hpj
    g (hg.of_measure_le_smul ENNReal.ofReal_ne_top hνle)
  · filter_upwards [hνK, hregular] with z hz he
    exact (hgb z hz he).1
  · intro j
    filter_upwards [hνK, hregular] with z hz he
    exact (hgb z hz he).2 j
  · exact hlim

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1LocalDensity

section PortC1SmoothParameter
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof


/-- Joint smoothness gives smooth dependence of every spatial derivative on both variables. -/
theorem contDiffAt_parametric_iteratedFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (H : E → F → G) {x : E} {y : F}
    (hH : ContDiffAt ℝ ∞ (Function.uncurry H) (x, y)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : E × F => iteratedFDeriv ℝ k (H p.1) p.2) (x, y) := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    convert
      hH.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ F G).symm : _ →L[ℝ] F [×0]→L[ℝ] G) using 1
    rfl
  | succ k ih =>
    have hc : ContDiffAt ℝ ∞
        (fun p : (E × F) × F => iteratedFDeriv ℝ k (H p.1.1) p.2) ((x, y), y) :=
      ih.comp ((x, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := hc.fderiv
      (f := fun (p : E × F) (z : F) => iteratedFDeriv ℝ k (H p.1) z)
      (g := fun p : E × F => p.2) (m := ∞) contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left]
    convert
      hd.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => F) G).symm :
          _ →L[ℝ] F [×(k + 1)]→L[ℝ] G) using 1
    rfl


/-- Continuous dependence on a parameter gives uniform convergence on a compact spatial set,
also when the parameter approaches zero from the nonnegative side. -/
theorem tendstoUniformlyOn_of_parameter {A G : Type*} [TopologicalSpace A] [UniformSpace G]
    {H : ℝ → A → G} {K : Set A} (hK : IsCompact K)
    (hH : ContinuousOn (Function.uncurry H) (Ici 0 ×ˢ K))
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hεlim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun j => H (ε j)) (H 0) atTop K := by
  have ht : Tendsto ε atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
  intro U hU
  obtain ⟨V, hV, hVU⟩ := hK.mem_uniformity_of_prod (f := H) hH (q := (0 : ℝ)) (by simp)
    (symmetrize_mem_uniformity hU)
  filter_upwards [ht hV] with j hj z hz
  exact (hVU (ε j) hj z hz).2


/-- On any open set where the original squared norms are positive, all spatial derivatives
of the regularizations converge uniformly on every compact subset. -/
theorem smoothAway_of_positive_norms {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Set (Model n)) (hU : IsOpen U) (r : ι → Model n → ℝ) (a : ι → ℝ)
    (b : Model n → ℝ) (ε : ℕ → ℝ)
    (hr : ∀ i, ContDiffOn ℝ ∞ (r i) U) (hp : ∀ i z, z ∈ U → 0 < r i z)
    (hb : ContDiffOn ℝ ∞ b U) (hε : ∀ j, 0 ≤ ε j) (hεlim : Tendsto ε atTop (𝓝 0)) :
    SmoothAway n U (density r a b) (regularized r a b ε) := by
  let H : ℝ → Model n → ℝ := fun t z => b z * ∏ i, (r i z + t) ^ a i
  have hjoint (t : ℝ) (z : Model n) (ht : 0 ≤ t) (hz : z ∈ U) :
      ContDiffAt ℝ ∞ (Function.uncurry H) (t, z) := by
    apply ((hb.contDiffAt (hU.mem_nhds hz)).comp (t, z) contDiffAt_snd).mul
    apply contDiffAt_prod
    intro i _
    exact (((hr i).contDiffAt (hU.mem_nhds hz)).comp (t, z) contDiffAt_snd |>.add
      contDiffAt_fst).rpow_const_of_ne (add_pos_of_pos_of_nonneg (hp i z hz) ht).ne'
  have hs (t : ℝ) (ht : 0 ≤ t) : ContDiffOn ℝ ∞ (H t) U := by
    intro z hz
    exact ((hjoint t z ht hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have heq : EqOn (H 0) (density r a b) U := by
    intro z hz
    have he : z ∉ exceptional r := fun ⟨i, hi⟩ => (hp i z hz).ne' hi
    simp only [H, density, ite_eq_right he, add_zero]
  refine ⟨(hs 0 le_rfl).congr (fun z hz => (heq hz).symm), fun j => hs (ε j) (hε j), ?_⟩
  intro k K hK hKU
  have hc : ContinuousOn (fun p : ℝ × Model n => iteratedFDeriv ℝ k (H p.1) p.2)
      (Ici 0 ×ˢ K) := by
    intro p hp
    have hd := contDiffAt_parametric_iteratedFDeriv H (hjoint p.1 p.2 hp.1 (hKU hp.2)) k
    exact hd.continuousAt.continuousWithinAt
  apply (tendstoUniformlyOn_of_parameter
    (H := fun t z => iteratedFDeriv ℝ k (H t) z) hK hc hε hεlim).congr_right
  intro z hz
  have he : H 0 =ᶠ[𝓝 z] density r a b :=
    Filter.Eventually.mono (hU.mem_nhds (hKU hz)) fun _ hy => heq hy
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1SmoothParameter

section PortC1GlobalAnalysis
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof

/-- Local Lp control on neighborhoods gives global Lp control on a compact space. -/
theorem memLp_of_compact_local {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] (μ : Measure A) (f : A → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f μ) (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hloc : ∀ x, ∃ S ∈ 𝓝 x, MemLp f p (μ.restrict S)) : MemLp f p μ := by
  have hi : LocallyIntegrable (fun x => ‖f x‖ ^ p.toReal) μ := by
    intro x
    obtain ⟨S, hS, hLp⟩ := hloc x
    exact ⟨S, hS, (integrable_norm_rpow_iff hLp.aestronglyMeasurable hp0 hpt).mpr hLp⟩
  apply (integrable_norm_rpow_iff hf hp0 hpt).mp
  simpa only [IntegrableOn, Measure.restrict_univ] using hi.integrableOn_isCompact isCompact_univ

/-- A measurable exceptional set which is null in a neighborhood of each point is null globally. -/
theorem measure_zero_of_compact_local {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] (μ : Measure A) (E : Set A) (hE : MeasurableSet E)
    (hloc : ∀ x, ∃ S ∈ 𝓝 x, (μ.restrict S) E = 0) : μ E = 0 := by
  classical
  choose S hS hz using hloc
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover S (fun x _ => hS x)
  have hsub : E ⊆ ⋃ x ∈ t, E ∩ S x := by
    intro y hy
    obtain ⟨x, hx, hs⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hx, hy, hs⟩
  apply measure_mono_null hsub
  apply (measure_biUnion_null_iff t.countable_toSet).mpr
  intro x _
  simpa only [Measure.restrict_apply hE] using hz x

/-- The exceptional set of finitely many continuous original norms is closed. -/
theorem isClosed_exceptional {A ι : Type*} [TopologicalSpace A] [Finite ι]
    (r : ι → A → ℝ) (hr : ∀ i, Continuous (r i)) : IsClosed (exceptional r) := by
  have he : exceptional r = ⋃ i, (r i) ⁻¹' {0} := by
    ext x
    simp only [exceptional, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff]
  rw [he]
  exact isClosed_iUnion_of_finite fun i => isClosed_singleton.preimage (hr i)

/-- The literal zero-extended density is measurable for continuous original coefficients. -/
theorem measurable_density {A ι : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [Fintype ι] (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ)
    (hr : ∀ i, Continuous (r i)) (hb : Continuous b) : Measurable (density r a b) := by
  classical
  have hm : Measurable (fun x => b x * ∏ i, r i x ^ a i) := by
    convert hb.measurable.mul (Finset.measurable_prod Finset.univ
      (fun i _ => (hr i).measurable.pow_const (a i))) using 1
  exact Measurable.ite (isClosed_exceptional r hr).measurableSet measurable_const hm

/-- Taking the negative part preserves every admissible exponent and threshold. -/
theorem admissibleExponent_min_zero {ι : Type*} (a : ι → ℝ) (q : ℝ)
    (hq : admissibleExponent a q) : admissibleExponent (fun i => min (a i) 0) q := by
  refine ⟨hq.1, ?_⟩
  intro i hi
  have ha : a i < 0 := by simpa only [min_lt_iff, lt_self_iff_false, or_false] using hi
  simpa only [min_eq_left ha.le] using hq.2 i ha

/-- Compactness bounds all positive powers uniformly; only the negative-power density
remains in the common majorant for the original indexed regularizations. -/
theorem compact_density_majorant {A ι : Type*} [TopologicalSpace A] [CompactSpace A]
    [Fintype ι] (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ)
    (hr : ∀ i, Continuous (r i)) (hrn : ∀ i x, 0 ≤ r i x)
    (hb : ∀ x, 0 ≤ b x) (hε : ∀ j, 0 < ε j) (hεanti : Antitone ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, x ∉ exceptional r →
      ‖density r a b x‖ ≤ ‖C * density r (fun i => min (a i) 0) b x‖ ∧
      ∀ j, ‖regularized r a b ε j x‖ ≤
        ‖C * density r (fun i => min (a i) 0) b x‖ := by
  classical
  choose d U _hd hU hbound using fun i => compact_positive_bounds isCompact_univ
    ((hr i).add continuous_const).continuousOn (fun x _ => add_pos_of_nonneg_of_pos (hrn i x)
      (show (0 : ℝ) < 1 from zero_lt_one))
  let C : ℝ := ∏ i, powerBound 1 1 (U i) (ε 0) (a i)
  have hC : 0 < C := Finset.prod_pos fun i _ =>
    powerBound_pos zero_lt_one zero_le_one (hU i).le (hε 0)
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hp (i : ι) : 0 < r i x := lt_of_le_of_ne (hrn i x) (fun h => hx ⟨i, h.symm⟩)
  have hG : 0 ≤ density r (fun i => min (a i) 0) b x := by
    rw [density_eq_product_of_pos _ _ _ _ hp]
    exact mul_nonneg (hb x) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hrn i x) _)
  have hprod (δ : ℝ) (hδ : 0 ≤ δ) (hδE : δ ≤ ε 0) :
      b x * ∏ i, (r i x + δ) ^ a i ≤ C * density r (fun i => min (a i) 0) b x := by
    rw [density_eq_product_of_pos _ _ _ _ hp]
    calc
      b x * ∏ i, (r i x + δ) ^ a i ≤
          b x * ∏ i, powerBound 1 1 (U i) (ε 0) (a i) * r i x ^ min (a i) 0 := by
        apply mul_le_mul_of_nonneg_left _ (hb x)
        apply Finset.prod_le_prod₀
        · intro i _
          exact Real.rpow_nonneg (add_nonneg (hrn i x) hδ) _
        · intro i _
          have hri : r i x ≤ U i := by
            have hh : r i x + 1 ≤ U i := (hbound i x (mem_univ x)).2
            linarith
          simpa only [one_mul] using regularized_power_le
            (d := 1) (U := 1) (u := 1) (T := U i) (a := a i)
            zero_lt_one le_rfl le_rfl (hp i) hri hδ hδE
      _ = C * (b x * ∏ i, r i x ^ min (a i) 0) := by
        rw [Finset.prod_mul_distrib]
        exact mul_left_comm _ _ _
  constructor
  · rw [density_eq_product_of_pos _ _ _ _ hp,
      Real.norm_of_nonneg (mul_nonneg (hb x) (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (hrn i x) _)), Real.norm_of_nonneg (mul_nonneg hC.le hG)]
    simpa only [add_zero] using hprod 0 le_rfl (hε 0).le
  · intro j
    rw [regularized, Real.norm_of_nonneg (mul_nonneg (hb x)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hrn i x) (hε j).le) _)),
      Real.norm_of_nonneg (mul_nonneg hC.le hG)]
    exact hprod (ε j) (hε j).le (hεanti (Nat.zero_le j))

/-- Once chart patching supplies nullity and negative-part Lq integrability, the original
compact density family has all the literal measure and convergence conclusions. -/
theorem densityConclusions_of_compact_negative_part {A ι : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Fintype ι]
    (μ : Measure A) (r : ι → A → ℝ) (a : ι → ℝ) (b : A → ℝ) (ε : ℕ → ℝ) (q : ℝ)
    (hr : ∀ i, Continuous (r i)) (hrn : ∀ i x, 0 ≤ r i x)
    (hb : Continuous b) (hbp : ∀ x, 0 < b x)
    (hμpos : 0 < μ univ) (hμfin : μ univ < ⊤) (hE : μ (exceptional r) = 0)
    (hq : 1 < q) (hε : ∀ j, 0 < ε j) (hεanti : Antitone ε)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hneg : MemLp (density r (fun i => min (a i) 0) b) (ENNReal.ofReal q) μ) :
    DensityConclusions μ r a b ε q := by
  have hreg : ∀ᵐ x ∂μ, x ∉ exceptional r := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hE
  have hrp : ∀ᵐ x ∂μ, ∀ i, 0 < r i x := hreg.mono fun x hx i =>
    lt_of_le_of_ne (hrn i x) (fun h => hx ⟨i, h.symm⟩)
  obtain ⟨hF, hFj, hp, hpj, hlim⟩ := density_family_properties μ r a b ε
    (fun i => (hr i).measurable.aemeasurable) hb.measurable.aemeasurable hrp
    (Eventually.of_forall hbp) hε hεlim
  obtain ⟨C, _, hC⟩ := compact_density_majorant r a b ε hr hrn (fun x => (hbp x).le)
    hε hεanti
  exact densityConclusions_of_domination μ r a b ε q hq hμpos hμfin hE hF hFj hp hpj
    (fun x => C * density r (fun i => min (a i) 0) b x) (hneg.const_mul C)
    (hreg.mono fun x hx => (hC x hx).1) (fun j => hreg.mono fun x hx => (hC x hx).2 j) hlim

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1GlobalAnalysis

section PortC1LocalContract
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof

/-- The native open polydisc is open in every dimension, including zero. -/
theorem isOpen_openPolydisc (n : ℕ) (R : ℝ) : IsOpen (openPolydisc n R) := by
  have he : openPolydisc n R = ⋂ k : Fin n, {z : Model n | ‖z k‖ < R} := by
    ext z
    simp only [openPolydisc, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_apply k : Continuous (fun z : Model n => z k)).norm continuous_const

/-- The actual squared coordinate norms are real smooth. -/
theorem contDiff_coordinate_normSq {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Model n => Complex.normSq (z k)) := by
  have hr : ContDiff ℝ ∞ (fun z : Model n => (z k).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have hi : ContDiff ℝ ∞ (fun z : Model n => (z k).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply] using (hr.mul hr).add (hi.mul hi)

/-- Smooth unit multipliers give smooth actual local squared norms. -/
theorem localNorms_contDiffOn {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (u : ι → Model n → ℝ)
    (O : Set (Model n)) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) O) (i : ι) :
    ContDiffOn ℝ ∞ (localNorms n s κ u i) O := by
  by_cases hi : i ∈ s
  · have heq : localNorms n s κ u i =
        fun z => u i z * Complex.normSq (z (κ ⟨i, hi⟩)) := by
      funext z
      simp only [localNorms, dite_eq_left hi]
    rw [heq]
    exact (hu i).mul (contDiff_coordinate_normSq (κ ⟨i, hi⟩)).contDiffOn
  · have heq : localNorms n s κ u i = u i := by
      funext z
      simp only [localNorms, dite_eq_right hi]
    rw [heq]
    exact hu i

/-- The simultaneous regular locus of finitely many continuous functions is open. -/
theorem isOpen_regular_locus {A ι : Type*} [TopologicalSpace A] [Finite ι]
    (O : Set A) (hO : IsOpen O) (r : ι → A → ℝ)
    (hr : ∀ i, ContinuousOn (r i) O) : IsOpen (O \ exceptional r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi : ∀ i, ∀ᶠ y in 𝓝 z, r i y ≠ 0 := fun i =>
    ((hr i).continuousAt (hO.mem_nhds hz.1)).eventually_ne
      (fun he => hz.2 ⟨i, he⟩)
  filter_upwards [hO.mem_nhds hz.1, Filter.eventually_all.mpr hi] with y hy hn
  exact ⟨hy, fun ⟨i, he⟩ => hn i he⟩

/-- The complete local density contract follows from the actual distinct-coordinate
majorant and smooth dependence on the regularization parameter. -/
theorem localDensity : LocalDensityContract := by
  intro n ι _ _ s κ a u b v ε R q hR _ha hq hu hup hb hv hbp hε hεanti hεlim
  let O := openPolydisc n (2 * R)
  let r := localNorms n s κ u
  have hsub := closedPolydisc_subset_openPolydisc_double n hR
  have hr : ∀ i, ContDiffOn ℝ ∞ (r i) O := localNorms_contDiffOn s κ u O hu
  have hU : IsOpen (O \ exceptional r) :=
    isOpen_regular_locus O (isOpen_openPolydisc n (2 * R)) r fun i => (hr i).continuousOn
  refine ⟨localDensityConclusions s κ a u b v ε R q hR hq
    (fun i => (hu i).continuousOn.mono hsub) (fun i z hz => hup i z (hsub hz))
    (hb.continuousOn.mono hsub) (hv.continuousOn.mono hsub)
    (fun z hz => (hbp z (hsub hz)).1) (fun z hz => (hbp z (hsub hz)).2)
    hε hεanti hεlim, ?_⟩
  apply smoothAway_of_positive_norms (O \ exceptional r) hU r a b ε
    (fun i => (hr i).mono sdiff_subset) ?_ (hb.mono sdiff_subset)
    (fun j => (hε j).le) hεlim
  intro i z hz
  have hn : 0 ≤ r i z := by
    rw [show r i z = u i z * localBase n s κ i z from
      localNorms_eq_mul_base n s κ u i z]
    exact mul_nonneg (hup i z hz.1).le (localBase_nonneg n s κ i z)
  exact lt_of_le_of_ne hn (fun he => hz.2 ⟨i, he.symm⟩)

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1LocalContract

section PortC1MeasureTransport
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof

/-- Transporting a measure along equality of measurable spaces preserves its set values. -/
theorem measureCast_apply {A : Type*} {m m' : MeasurableSpace A} (h : m = m')
    (μ : @Measure A m) (S : Set A) : ((congrArg (@Measure A) h).mp μ) S = μ S := by
  cases h
  rfl

/-- Restriction commutes with the explicit measurable-space transport. -/
theorem measureCast_restrict {A : Type*} {m m' : MeasurableSpace A} (h : m = m')
    (μ : @Measure A m) (S : Set A) :
    (congrArg (@Measure A) h).mp (μ.restrict S) =
      ((congrArg (@Measure A) h).mp μ).restrict S := by
  cases h
  rfl

/-- The same density weighting commutes with explicit measurable-space transport. -/
theorem measureCast_withDensity {A : Type*} {m m' : MeasurableSpace A} (h : m = m')
    (μ : @Measure A m) (v : A → ℝ≥0∞) :
    (congrArg (@Measure A) h).mp (μ.withDensity v) =
      ((congrArg (@Measure A) h).mp μ).withDensity v := by
  cases h
  rfl

/-- Lp membership is preserved by equality transport of the measure's measurable space. -/
theorem memLp_measureCast {A : Type*} [m : MeasurableSpace A] {m' : MeasurableSpace A}
    (h : m = m') (μ : @Measure A m) (f : A → ℝ) (p : ℝ≥0∞) (hf : MemLp f p μ) :
    letI : MeasurableSpace A := m'
    MemLp f p ((congrArg (@Measure A) h).mp μ) := by
  cases h
  exact hf

/-- The native Haar measure preserves local Lp membership after the proved positive
finite scalar conversion, with the same weighting and restriction. -/
theorem memLp_nativeHaar_of_coordinate {n : ℕ} (K : Set (Model n))
    (v : Model n → ℝ≥0∞) (f : Model n → ℝ) (p : ℝ≥0∞)
    (hf : MemLp f p (((volume : Measure (Model n)).restrict K).withDensity v)) :
    letI : MeasurableSpace (Model n) := borel (Model n)
    MemLp f p (((modelHaar (E := Model n)).restrict K).withDensity v) := by
  have hm := BorelSpace.measurable_eq (α := Model n)
  have hc := memLp_measureCast hm _ f p hf
  rw [measureCast_withDensity hm, measureCast_restrict hm] at hc
  obtain ⟨c, _, he⟩ := nativeHaarConversion n
  let : MeasurableSpace (Model n) := borel (Model n)
  rw [he, Measure.restrict_smul, withDensity_smul_measure]
  exact hc.smul_measure ENNReal.ofReal_ne_top

/-- Coordinate null sets stay null under the exact native Haar conversion and weighting. -/
theorem nativeHaar_null_of_coordinate {n : ℕ} (K E : Set (Model n))
    (v : Model n → ℝ≥0∞)
    (hE : (((volume : Measure (Model n)).restrict K).withDensity v) E = 0) :
    letI : MeasurableSpace (Model n) := borel (Model n)
    (((modelHaar (E := Model n)).restrict K).withDensity v) E = 0 := by
  have hm := BorelSpace.measurable_eq (α := Model n)
  have hc := (measureCast_apply hm
    (((volume : Measure (Model n)).restrict K).withDensity v) E).trans hE
  rw [measureCast_withDensity hm, measureCast_restrict hm] at hc
  obtain ⟨c, _, he⟩ := nativeHaarConversion n
  let : MeasurableSpace (Model n) := borel (Model n)
  rw [he, Measure.restrict_smul, withDensity_smul_measure, Measure.smul_apply, hc, smul_zero]

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1MeasureTransport

section PortC1NormExtraction
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Proof
universe uM uV uI
variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {V : ι → M → Type uV}
  [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
  [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
  [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i x, IsScalarTower ℝ ℂ (V i x)]
  [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
  [∀ i, FiberBundle ℂ (V i)]
  [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
  [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)]


omit [Fintype ι] [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)] in
/-- The actual frame and holomorphic unit give a positive smooth norm multiplier,
with the literal norm equality for each original indexed section. -/
theorem reducedNormExtraction : ReducedNormExtractionContract (n := n) (M := M) (V := V) := by
  intro σ H hH x c
  dsimp only
  have hc := contMDiffOn_restrict_scalars c.chart.contMDiffOn_toFun
  have hframe (i : ι) (z : Model n) (hz : z ∈ c.chart.source) :
      0 < (H i).inner (c.chart z) (c.frameSection i (c.chart z))
        (c.frameSection i (c.chart z)) :=
    (H i).pos _ _ (frame_ne_zero (c.frame i) (c.chart.mapsTo hz))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hf := ((contMDiffOn_frame_norm (H i) (c.frame i)).comp hc
      c.chart.mapsTo).contDiffOn
    have hu := (c.unit_smooth i).restrict_scalars ℝ
    have hr := Complex.reCLM.contDiff.comp_contDiffOn hu
    have hi := Complex.imCLM.contDiff.comp_contDiffOn hu
    apply hf.mul
    simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply] using (hr.mul hr).add (hi.mul hi)
  · intro i z hz
    exact mul_pos (hframe i z hz) (Complex.normSq_pos.mpr (c.unit_nonzero i z hz))
  · intro i z hz
    rw [normSquare_frame (H i) (hH i) (c.frame i) (σ i) (c.chart.mapsTo hz),
      c.coefficient i z hz]
    unfold frameWeight
    rw [neg_neg, Real.exp_log (hframe i z hz)]
    dsimp only [localNorms]
    split
    · rw [Complex.normSq_mul, mul_assoc]
    · rfl

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1NormExtraction

section PortC1PhysicalChart
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Proof
universe uM uV uI

/-- The complex chart retains its original maps and domains under real scalar restriction. -/
def realChart {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (c : PartialDiffeomorph 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) (Model n) M ∞) :
    PartialDiffeomorph 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (Model n) M 1 where
  __ := c.toOpenPartialHomeomorph
  contMDiffOn_toFun :=
    (contMDiffOn_restrict_scalars c.contMDiffOn_toFun).of_le (by simp)
  contMDiffOn_invFun :=
    (contMDiffOn_restrict_scalars c.contMDiffOn_invFun).of_le (by simp)

/-- The literal physical chart normalization and the pushforward of its native Haar density. -/
theorem physicalChart : PhysicalChartContract.{uM} := by
  intro n M _ _ _ _ _ _ g hg
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro c
  let cr := realChart c
  constructor
  · intro z hz
    have h := ComplexManifold.canonicalHermitianChartVolume n Unit M
      (fun _ => g) (fun _ => hg) c z
      (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hz)) ()
    refine ⟨h.1, h.2.2 ?_⟩
    exact (paramDerivEquiv cr hz).injective
  · intro K hK hKs
    let : MeasurableSpace (Model n) := borel (Model n)
    let : BorelSpace (Model n) := ⟨rfl⟩
    have hcont : ContinuousOn c K := c.contMDiffOn_toFun.continuousOn.mono hKs
    have hKm : MeasurableSet K := hK.measurableSet
    have hmeas := (hcont.aemeasurable (μ := modelHaar (E := Model n)) hKm).mono_ac
      (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (paramDensity g c z)))
    ext A hA
    rw [Measure.map_apply_of_aemeasurable hmeas hA, Measure.restrict_apply hA,
      withDensity_apply', Measure.restrict_restrict' hKm]
    have hB : MeasurableSet (K ∩ c ⁻¹' A) := by
      have hsub : Measurable (fun z : K => c z) := hcont.domRestrict.measurable
      have hs := hKm.subtype_image (hsub hA)
      change MeasurableSet (((↑) : K → Model n) '' ((↑) : K → Model n) ⁻¹' (c ⁻¹' A)) at hs
      simpa only [Subtype.image_preimage_coe] using hs
    have heq : c '' (K ∩ c ⁻¹' A) = A ∩ c '' K := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
        exact ⟨hza, z, hz, rfl⟩
      · rintro ⟨hya, z, hz, rfl⟩
        exact ⟨z, ⟨hz, hya⟩, rfl⟩
    rw [Set.inter_comm (c ⁻¹' A) K]
    exact (riemannianVolumeMeasure_image_param_eq g cr hB
      (fun z hz => hKs hz.1)).symm.trans (congrArg _ heq)

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1PhysicalChart

section PortC1ResolutionCharts
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Proof

/-- A positive closed polydisc is a neighborhood of its coordinate origin. -/
theorem closedPolydisc_mem_nhds (n : ℕ) {R : ℝ} (hR : 0 < R) :
    closedPolydisc n R ∈ 𝓝 (0 : Model n) := by
  apply mem_of_superset (Metric.ball_mem_nhds (0 : Model n) hR)
  intro z hz k
  have hh : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (norm_le_pi_norm z k).trans hh.le

/-- Every open chart source containing the origin contains a positive closed polydisc. -/
theorem exists_closedPolydisc_subset {n : ℕ} {O : Set (Model n)}
    (hO : IsOpen O) (h0 : (0 : Model n) ∈ O) :
    ∃ R : ℝ, 0 < R ∧ closedPolydisc n R ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro z hz
  apply hsub
  have hh : ‖z‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hz
  simpa only [Metric.mem_ball, dist_zero_right] using hh.trans_lt (by linarith : δ / 2 < δ)

/-- Equal original factors and coefficients give the same literal density at a point. -/
theorem density_congr_at {A B ι : Type*} [Fintype ι]
    (r : ι → A → ℝ) (s : ι → B → ℝ) (a : ι → ℝ) (b : A → ℝ) (c : B → ℝ)
    (x : A) (y : B) (hr : ∀ i, r i x = s i y) (hb : b x = c y) :
    density r a b x = density s a c y := by
  have he : x ∈ exceptional r ↔ y ∈ exceptional s := by
    simp only [exceptional, mem_ofPred_eq, hr]
  by_cases hs : y ∈ exceptional s
  · simp only [density, ite_eq_left (he.mpr hs), ite_eq_left hs]
  · have hx : x ∉ exceptional r := fun h => hs (he.mp h)
    simp only [density, ite_eq_right hx, ite_eq_right hs, hb]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => congrArg (fun t : ℝ => t ^ a i) (hr i))

universe uM uV uI
variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {V : ι → M → Type uV}
  [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
  [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
  [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i x, IsScalarTower ℝ ℂ (V i x)]
  [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
  [∀ i, FiberBundle ℂ (V i)]
  [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
  [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)]

variable [T2Space M] [CompactSpace M]

omit [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)] in
/-- Local integrability and nullity are transferred through the actual original chart
using its physical volume identity and the proved native Haar conversion. -/
theorem chart_density_memLp_and_null
    (σ : ∀ i, HolSection (E := Model n) (V := V i))
    (H : ∀ i, LineMetric (E := Model n) (V := V i))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) M)
    (hH : ∀ i, IsHermitian (H i))
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x),
      g.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w)
    (x : M) (c : ReducedPrimeChart σ x) (R : ℝ) (hR : 0 < R)
    (hKsrc : closedPolydisc n R ⊆ c.chart.source)
    (a : ι → ℝ) (b : M → ℝ) (ε : ℕ → ℝ) (q : ℝ)
    (hb : Continuous b) (hbp : ∀ y, 0 < b y) (hq : admissibleExponent a q)
    (hε : ∀ j, 0 < ε j) (hεanti : Antitone ε) (hεlim : Tendsto ε atTop (𝓝 0)) :
    letI : MeasurableSpace M := borel M
    let μ := riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
    let r := fun i y => normSquare (H i) (σ i) y
    (μ.restrict (c.chart '' closedPolydisc n R)) (exceptional r) = 0 ∧
      MemLp (density r a b) (ENNReal.ofReal q) (μ.restrict (c.chart '' closedPolydisc n R)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let K := closedPolydisc n R
  let r := fun i y => normSquare (H i) (σ i) y
  let u := fun i z => (H i).inner (c.chart z)
    (c.frameSection i (c.chart z)) (c.frameSection i (c.chart z)) * Complex.normSq (c.unit i z)
  let rl := localNorms n c.present c.coordinate u
  let bl := fun z => b (c.chart z)
  let v := fun z => paramDensity g c.chart z
  have hK := isCompact_closedPolydisc n R
  have hcont := c.chart.contMDiffOn_toFun.continuousOn.mono hKsrc
  obtain ⟨hu, hup, hnorm⟩ := reducedNormExtraction σ H hH x c
  have hv : ContinuousOn v K := (paramDensity_contOn g (realChart c.chart)).mono hKsrc
  have hvp : ∀ z ∈ K, 0 < v z := fun z hz => paramDensity_pos g (realChart c.chart) (hKsrc hz)
  have hd := localDensityConclusions c.present c.coordinate a u bl v ε R q hR hq
    (fun i => (hu i).continuousOn.mono hKsrc) (fun i z hz => hup i z (hKsrc hz))
    (hb.comp_continuousOn hcont) hv (fun z _ => hbp (c.chart z)) hvp hε hεanti hεlim
  obtain ⟨hElocal, _, _, _, _, hLplocal, _⟩ := hd
  have hLpH := memLp_nativeHaar_of_coordinate K (fun z => ENNReal.ofReal (v z))
    (density rl a bl) (ENNReal.ofReal q) hLplocal
  have hEH := nativeHaar_null_of_coordinate K (exceptional rl)
    (fun z => ENNReal.ofReal (v z)) hElocal
  have hmap := (physicalChart n M g hg c.chart).2 K hK hKsrc
  have hr (i : ι) : Continuous (r i) := (contMDiff_normSquare (H i) (σ i)).continuous
  have hEg : MeasurableSet (exceptional r) := (isClosed_exceptional r hr).measurableSet
  have hFg := measurable_density r a b hr hb
  let : MeasurableSpace (Model n) := borel (Model n)
  let : BorelSpace (Model n) := ⟨rfl⟩
  let νH := ((modelHaar (E := Model n)).restrict K).withDensity
    (fun z => ENNReal.ofReal (v z))
  have hKae : ∀ᵐ z ∂νH, z ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hK.measurableSet)
  have hmc : AEMeasurable c.chart νH := (hcont.aemeasurable hK.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)
  have hEq : ∀ᵐ z ∂νH, ∀ i, r i (c.chart z) = rl i z :=
    hKae.mono fun z hz i => hnorm i z (hKsrc hz)
  constructor
  · rw [← hmap, Measure.map_apply_of_aemeasurable hmc hEg]
    have he : c.chart ⁻¹' exceptional r =ᵐ[νH] exceptional rl := by
      filter_upwards [hEq] with z hz
      simp only [mem_preimage, exceptional, mem_ofPred_eq, hz]
    exact (measure_congr he).trans hEH
  · rw [← hmap]
    apply (memLp_map_measure_iff (hFg.aestronglyMeasurable
      (μ := Measure.map c.chart νH)) hmc).mpr
    refine MemLp.ae_eq ?_ hLpH
    filter_upwards [hEq] with z hz
    exact (density_congr_at r rl a b bl (c.chart z) z hz rfl).symm

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1ResolutionCharts

section PortC1ManifoldSmooth
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff Manifold
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Proof
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  {ι : Type*} [Fintype ι]

/-- Every regularization is smooth on the entire original manifold, including the divisor. -/
theorem contMDiff_regularized (r : ι → M → ℝ) (a : ι → ℝ) (b : M → ℝ) (ε : ℕ → ℝ)
    (hr : ∀ i, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (r i))
    (hb : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ b)
    (hrn : ∀ i x, 0 ≤ r i x) (hε : ∀ j, 0 < ε j) (j : ℕ) :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (regularized r a b ε j) := by
  apply hb.mul
  apply ContMDiff.prod
  intro i _ x
  have hp : r i x + ε j ≠ 0 := (add_pos_of_nonneg_of_pos (hrn i x) (hε j)).ne'
  have hout : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ a i) (r i x + ε j) :=
    Real.contDiffAt_rpow_const_of_ne hp
  exact hout.contMDiffAt.comp x ((hr i x).add contMDiffAt_const)

/-- The actual chart pullbacks have all-order smooth convergence on their original regular locus. -/
theorem smoothAway_original_chart
    (c : PartialDiffeomorph 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) (Model n) M ∞)
    (r : ι → M → ℝ) (a : ι → ℝ) (b : M → ℝ) (ε : ℕ → ℝ)
    (hr : ∀ i, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (r i))
    (hb : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ b)
    (hrn : ∀ i x, 0 ≤ r i x) (hε : ∀ j, 0 < ε j)
    (hεlim : Tendsto ε atTop (𝓝 0)) :
    SmoothAway n {z | z ∈ c.source ∧ c z ∉ exceptional r}
      (fun z => density r a b (c z)) (fun j z => regularized r a b ε j (c z)) := by
  let rl := fun i z => r i (c z)
  let bl := fun z => b (c z)
  have hc := contMDiffOn_restrict_scalars c.contMDiffOn_toFun
  have hrs (i : ι) : ContDiffOn ℝ ∞ (rl i) c.source :=
    ((hr i).comp_contMDiffOn hc).contDiffOn
  have hbs : ContDiffOn ℝ ∞ bl c.source := (hb.comp_contMDiffOn hc).contDiffOn
  have hU := isOpen_regular_locus c.source c.open_source rl (fun i => (hrs i).continuousOn)
  apply smoothAway_of_positive_norms (c.source \ exceptional rl) hU rl a bl ε
    (fun i => (hrs i).mono sdiff_subset) ?_ (hbs.mono sdiff_subset)
    (fun j => (hε j).le) hεlim
  intro i z hz
  exact lt_of_le_of_ne (hrn i (c z)) (fun he => hz.2 ⟨i, he.symm⟩)

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1ManifoldSmooth

section PortC1ExponentProof
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Filter
open scoped Topology
namespace FCapacityDistinctPrimeDensity.Proof
universe u

/-- Strict discrepancy inequalities persist for one common exponent greater than one. -/
theorem exists_admissibleExponent {ι : Type u} [Finite ι]
    (a : ι → ℝ) (ha : ∀ i, -1 < a i) : ∃ q : ℝ, admissibleExponent a q := by
  have hi (i : ι) : ∀ᶠ q : ℝ in 𝓝 1, -1 < q * a i :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_gt_nhds (by simpa using ha i))
  have h : ∀ᶠ q : ℝ in 𝓝[>] 1, ∀ i, -1 < q * a i :=
    (Filter.eventually_all.mpr hi).filter_mono nhdsWithin_le_nhds
  obtain ⟨q, hqa, hq⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨q, hq, fun i _ => hqa i⟩

/-- The full approved finite-family exponent producer. -/
theorem exponentChoice : ExponentChoiceContract.{u} := by
  intro ι _ a ha
  exact exists_admissibleExponent a ha

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1ExponentProof

section PortC1ResolvedProof
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Proof
universe uM uV uI
variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {V : ι → M → Type uV}
  [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
  [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
  [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i x, IsScalarTower ℝ ℂ (V i x)]
  [∀ i, FiberBundle ℂ (V i)]
  [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
  [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)]

variable [T2Space M] [CompactSpace M]


variable [Nonempty M]

/-- The complete resolved density contract is proved on the original sections, metric,
measure, regularizations and chart maps, with every admissible exponent retained. -/
theorem resolvedDensity : ResolvedDensityContract (n := n) (M := M) (V := V) := by
  intro σ H g hH hg _hclosed hcharts a b ε ha hb hbp hε hεanti hεlim
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
  let ν := ENNReal.ofReal (Nat.factorial n : ℝ) • μ
  let r := fun i y => normSquare (H i) (σ i) y
  have hr (i : ι) : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (r i) :=
    contMDiff_normSquare (H i) (σ i)
  have hrn (i : ι) (y : M) : 0 ≤ r i y := normSquare_nonneg (H i) (σ i) y
  refine ⟨exponentChoice ι a ha, ?_, ?_, ?_⟩
  · intro q hq
    have hqn := admissibleExponent_min_zero a q hq
    have hloc (y : M) : ∃ S ∈ 𝓝 y,
        (μ.restrict S) (exceptional r) = 0 ∧
        MemLp (density r (fun i => min (a i) 0) b) (ENNReal.ofReal q) (μ.restrict S) := by
      obtain ⟨c⟩ := hcharts y
      obtain ⟨R, hR, hK⟩ := exists_closedPolydisc_subset c.chart.open_source c.zero_mem
      refine ⟨c.chart '' closedPolydisc n R, ?_, ?_⟩
      · have hh := c.chart.toOpenPartialHomeomorph.image_mem_nhds c.zero_mem
          (closedPolydisc_mem_nhds n hR)
        change c.chart '' closedPolydisc n R ∈ 𝓝 (c.chart 0) at hh
        rwa [c.center] at hh
      · exact chart_density_memLp_and_null σ H g hH hg y c R hR hK
          (fun i => min (a i) 0) b ε q hb.continuous hbp hqn hε hεanti hεlim
    have hEg := (isClosed_exceptional r (fun i => (hr i).continuous)).measurableSet
    have hEμ : μ (exceptional r) = 0 := measure_zero_of_compact_local μ (exceptional r) hEg
      (fun y => by obtain ⟨S, hS, hE, _⟩ := hloc y; exact ⟨S, hS, hE⟩)
    have hneg : MemLp (density r (fun i => min (a i) 0) b) (ENNReal.ofReal q) μ := by
      apply memLp_of_compact_local μ _ _
        (measurable_density r _ b (fun i => (hr i).continuous) hb.continuous).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq.1)).ne' ENNReal.ofReal_ne_top
      intro y
      obtain ⟨S, hS, _, hLp⟩ := hloc y
      exact ⟨S, hS, hLp⟩
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    have hμpos : 0 < μ univ := isOpen_univ.measure_pos μ univ_nonempty
    have hf : 0 < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hνpos : 0 < ν univ := by
      change 0 < ENNReal.ofReal (Nat.factorial n : ℝ) * μ univ
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hf).ne' hμpos.ne'
    have hνfin : ν univ < ⊤ := by
      change ENNReal.ofReal (Nat.factorial n : ℝ) * μ univ < ⊤
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    have hEν : ν (exceptional r) = 0 := by
      change ENNReal.ofReal (Nat.factorial n : ℝ) * μ (exceptional r) = 0
      rw [hEμ, mul_zero]
    exact densityConclusions_of_compact_negative_part ν r a b ε q
      (fun i => (hr i).continuous) hrn hb.continuous hbp hνpos hνfin
      hEν hq.1 hε hεanti hεlim (hneg.smul_measure ENNReal.ofReal_ne_top)
  · exact contMDiff_regularized r a b ε hr hb hrn hε
  · intro x c
    exact smoothAway_original_chart c.chart r a b ε hr hb hrn hε hεlim

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1ResolvedProof

section PortPengC1DensityNative
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal BigOperators Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
namespace FCapacityDistinctPrimeDensity.Native
universe uM uV uI
/-- Complete native ExponentChoiceContract proposition,
using the original geometric objects. -/
def ExponentChoiceContract : Prop :=
  ∀ (ι : Type uI) [Fintype ι] (a : ι → ℝ), (∀ i, -1 < a i) →
    ∃ q : ℝ, admissibleExponent a q


/-- Complete native NativeHaarConversionContract proposition,
using the original geometric objects. -/
def NativeHaarConversionContract : Prop :=
  ∀ n : ℕ,
    let coordinateVolume : @Measure (Model n) (borel (Model n)) :=
      (congrArg (@Measure (Model n)) (BorelSpace.measurable_eq (α := Model n))).mp
        (volume : Measure (Model n))
    ∃ cHaar : ℝ, 0 < cHaar ∧
      modelHaar (E := Model n) = ENNReal.ofReal cHaar • coordinateVolume


/-- Complete native LocalDensityContract proposition,
using the original geometric objects. -/
def LocalDensityContract : Prop :=
  ∀ (n : ℕ) (ι : Type uI) [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n)
    (a : ι → ℝ) (u : ι → Model n → ℝ) (b v : Model n → ℝ)
    (ε : ℕ → ℝ) (R q : ℝ),
    0 < R → (∀ i, -1 < a i) → admissibleExponent a q →
    (∀ i, ContDiffOn ℝ ∞ (u i) (openPolydisc n (2 * R))) →
    (∀ i z, z ∈ openPolydisc n (2 * R) → 0 < u i z) →
    ContDiffOn ℝ ∞ b (openPolydisc n (2 * R)) →
    ContDiffOn ℝ ∞ v (openPolydisc n (2 * R)) →
    (∀ z ∈ openPolydisc n (2 * R), 0 < b z ∧ 0 < v z) →
    (∀ j, 0 < ε j) → Antitone ε → Tendsto ε atTop (𝓝 0) →
    let r := localNorms n s κ u
    let ν := (volume.restrict (closedPolydisc n R)).withDensity
      (fun z => ENNReal.ofReal (v z))
    DensityConclusions ν r a b ε q ∧
    SmoothAway n (openPolydisc n (2 * R) \ exceptional r)
      (density r a b) (regularized r a b ε)


section OriginalBundles

variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {V : ι → M → Type uV}
  [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
  [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
  [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
  [∀ i x, IsScalarTower ℝ ℂ (V i x)]
  [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
  [∀ i, FiberBundle ℂ (V i)]
  [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
  [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)]


/-- Complete native ReducedNormExtractionContract proposition,
using the original geometric objects. -/
def ReducedNormExtractionContract : Prop :=
  ∀ (σ : ∀ i, HolSection (E := Model n) (V := V i))
    (H : ∀ i, LineMetric (E := Model n) (V := V i)),
    (∀ i, IsHermitian (H i)) → ∀ (x : M) (c : ReducedPrimeChart σ x),
    let u := fun i z => (H i).inner (c.chart z)
      (c.frameSection i (c.chart z)) (c.frameSection i (c.chart z)) *
        Complex.normSq (c.unit i z)
    (∀ i, ContDiffOn ℝ ∞ (u i) c.chart.source) ∧
    (∀ i z, z ∈ c.chart.source → 0 < u i z) ∧
    ∀ i z, z ∈ c.chart.source →
      normSquare (H i) (σ i) (c.chart z) = localNorms n c.present c.coordinate u i z


variable [T2Space M] [CompactSpace M] [SecondCountableTopology M] [Nonempty M]


/-- Complete native ResolvedDensityContract proposition,
using the original geometric objects. -/
def ResolvedDensityContract : Prop :=
  ∀ (σ : ∀ i, HolSection (E := Model n) (V := V i))
    (H : ∀ i, LineMetric (E := Model n) (V := V i))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) M),
    (∀ i, IsHermitian (H i)) →
    (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x),
      g.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
    (ComplexManifold.canonicalFundamentalForm g).exteriorDerivative = 0 →
    (∀ x, Nonempty (ReducedPrimeChart σ x)) →
    ∀ (a : ι → ℝ) (b : M → ℝ) (ε : ℕ → ℝ),
      (∀ i, -1 < a i) → ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ b →
      (∀ x, 0 < b x) → (∀ j, 0 < ε j) → Antitone ε → Tendsto ε atTop (𝓝 0) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let ν := ENNReal.ofReal (Nat.factorial n : ℝ) •
        riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
      let r := fun i x => normSquare (H i) (σ i) x
      (∃ q : ℝ, admissibleExponent a q) ∧
      (∀ q : ℝ, admissibleExponent a q → DensityConclusions ν r a b ε q) ∧
      (∀ j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (regularized r a b ε j)) ∧
      (∀ (x : M) (c : ReducedPrimeChart σ x),
        SmoothAway n {z | z ∈ c.chart.source ∧ c.chart z ∉ exceptional r}
          (fun z => density r a b (c.chart z))
          (fun j z => regularized r a b ε j (c.chart z)))

end OriginalBundles

/-- Complete native PhysicalChartContract proposition,
using the original geometric objects. -/
def PhysicalChartContract : Prop :=
  ∀ (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model n) M),
    (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x),
      g.inner x (ComplexManifold.canonicalRealTangentJ x v)
        (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, Model n) M g
    ∀ c : PartialDiffeomorph 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) (Model n) M ∞,
      (∀ z ∈ c.source,
        let D := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c z
        let «ω» := ComplexManifold.canonicalFundamentalForm g
        paramDensity g c z =
          |ContinuousAlternatingMap.twoFormWedgePower («ω» (c z)) n
            (fun k => D (DifferentialGeometry.AnalyticMMP.nativeComplexFrame n k))| /
              (Nat.factorial n : ℝ) ∧
        0 < ContinuousAlternatingMap.twoFormWedgePower («ω» (c z)) n
          (fun k => D (DifferentialGeometry.AnalyticMMP.ordinaryComplexFrame n k)) /
            (Nat.factorial n : ℝ)) ∧
      (∀ K : Set (Model n), IsCompact K → K ⊆ c.source →
        @Measure.map (Model n) M (borel (Model n)) (borel M) c
          (((modelHaar (E := Model n)).restrict K).withDensity
          (fun z => ENNReal.ofReal (paramDensity g c z))) = μ.restrict (c '' K))


/-- Complete native WholeAnalyticContract proposition,
using the original geometric objects. -/
def WholeAnalyticContract : Prop :=
  ExponentChoiceContract.{uI} ∧ NativeHaarConversionContract ∧
  LocalDensityContract.{uI} ∧ PhysicalChartContract.{uM} ∧
  ∀ (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ∞ M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M] [Nonempty M]
    (ι : Type uI) [Fintype ι] [DecidableEq ι] (V : ι → M → Type uV)
    [∀ i, TopologicalSpace (TotalSpace ℂ (V i))]
    [∀ i x, TopologicalSpace (V i x)] [∀ i x, AddCommGroup (V i x)]
    [∀ i x, Module ℂ (V i x)] [∀ i x, Module ℝ (V i x)]
    [∀ i x, IsScalarTower ℝ ℂ (V i x)]
    [∀ i x, IsTopologicalAddGroup (V i x)] [∀ i x, ContinuousConstSMul ℝ (V i x)]
    [∀ i, FiberBundle ℂ (V i)]
    [∀ i, VectorBundle ℂ ℂ (V i)] [∀ i, VectorBundle ℝ ℂ (V i)]
    [∀ i, ContMDiffVectorBundle ∞ ℂ (V i) 𝓘(ℂ, Model n)],
      ReducedNormExtractionContract (n := n) (M := M) (V := V) ∧
      ResolvedDensityContract (n := n) (M := M) (V := V)


end FCapacityDistinctPrimeDensity.Native

end

end PortPengC1DensityNative

section PortPengC1DensityConsumers
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace FCapacityDistinctPrimeDensity.Consumers

/-- Common positive approximation sequence used by every concrete consumer. -/
def ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
/-- Actual coordinate volume restricted to the closed unit polydisc. -/
def ν (n : ℕ) : Measure (Model n) := volume.restrict (closedPolydisc n 1)

/-- A genuine pole |z|^(-1), square-integrability threshold q<2. -/
def poleNorm : Fin 1 → Model 1 → ℝ := fun _ z => Complex.normSq (z 0)
/-- The full pole density and smooth-away conclusions at a genuine admissible exponent. -/
def PoleConsumer : Prop :=
  admissibleExponent (fun _ : Fin 1 => (-1 / 2 : ℝ)) (3 / 2) ∧
  DensityConclusions (ν 1) poleNorm (fun _ => -1 / 2) (fun _ => 1) ε (3 / 2) ∧
  SmoothAway 1 {z | z 0 ≠ 0}
    (density poleNorm (fun _ => -1 / 2) (fun _ => 1))
    (regularized poleNorm (fun _ => -1 / 2) (fun _ => 1) ε)

/-- Two distinct coordinate divisors, a genuine negative and positive exponent,
    and a THIRD component absent from this chart. Every unit varies in space;
    the absent component's regularization stays in the literal product. -/
def mixedNorm : Fin 3 → Model 2 → ℝ := fun i z =>
  ![(2 + Complex.normSq (z 1)) * Complex.normSq (z 0),
    (3 + Complex.normSq (z 0)) * Complex.normSq (z 1),
    4 + Complex.normSq (z 0 + z 1)] i
/-- The same three discrepancy exponents, including the absent third component. -/
def mixedExponent : Fin 3 → ℝ := ![-3 / 4, 1 / 2, -1 / 3]
/-- A varying positive smooth density coefficient. -/
def mixedB (z : Model 2) : ℝ := 2 + Complex.normSq (z 0 - z 1)
/-- A varying positive smooth reference-volume coefficient. -/
def mixedV (z : Model 2) : ℝ := 1 + Complex.normSq (z 0 + z 1)
/-- The actual weighted reference measure in the two-dimensional consumer. -/
def mixedν : Measure (Model 2) := (ν 2).withDensity (fun z => ENNReal.ofReal (mixedV z))
/-- The full mixed-sign density and smooth-away conclusions, retaining the absent factor. -/
def MixedSignConsumer : Prop :=
  admissibleExponent mixedExponent (6 / 5) ∧
  DensityConclusions mixedν mixedNorm mixedExponent mixedB ε (6 / 5) ∧
  SmoothAway 2 {z | z 0 ≠ 0 ∧ z 1 ≠ 0}
    (density mixedNorm mixedExponent mixedB) (regularized mixedNorm mixedExponent mixedB ε)

/-- Swapping the two actual coordinates must preserve product Lebesgue measure
    and give the same density under the literal swap, including the third factor. -/
def swap (z : Model 2) : Model 2 := ![z 1, z 0]
/-- The literal coordinate-swap volume and density identities. -/
def CoordinateConsumer : Prop :=
  Measure.map swap (ν 2) = ν 2 ∧
  ∀ z : Model 2,
    density (fun i w => mixedNorm i (swap w)) mixedExponent (fun w => mixedB (swap w)) z =
      density mixedNorm mixedExponent mixedB (swap z)

/-- A zero-discrepancy divisor is retained in E but contributes exactly one to
    every regularized product. Zero extension differs only on a null hyperplane. -/
def ZeroExponentConsumer : Prop :=
  DensityConclusions (ν 1) poleNorm (fun _ => 0) (fun _ => 1) ε 2 ∧
  (∀ j z, regularized poleNorm (fun _ => 0) (fun _ => 1) ε j z = 1) ∧
  (density poleNorm (fun _ => 0) (fun _ => 1) =ᵐ[ν 1] fun _ => 1)

/-- The unique squared-norm family indexed by the empty divisor set. -/
def emptyNorm (n : ℕ) : Fin 0 → Model n → ℝ := fun i => Fin.elim0 i
/-- The unique discrepancy family on the empty index set. -/
def emptyExponent : Fin 0 → ℝ := Fin.elim0
/-- Empty divisor in positive dimension: no exceptional set or singularity. -/
def EmptyDivisorConsumer : Prop :=
  DensityConclusions (ν 1) (emptyNorm 1) emptyExponent (fun z => 2 + Complex.normSq (z 0)) ε 2 ∧
  ∀ j z, regularized (emptyNorm 1) emptyExponent (fun w => 2 + Complex.normSq (w 0)) ε j z =
    density (emptyNorm 1) emptyExponent (fun w => 2 + Complex.normSq (w 0)) z

/-- Dimension zero has unit coordinate volume, not zero volume. No divisor can
    be present; the density theorem still has positive mass. -/
def DimensionZeroConsumer : Prop :=
  (ν 0) univ = 1 ∧
  DensityConclusions (ν 0) (emptyNorm 0) emptyExponent (fun _ => 2) ε 2 ∧
  (∫ z, density (emptyNorm 0) emptyExponent (fun _ => 2) z ∂ν 0) = 2

/-- Regression boundaries: replacing a reduced component by multiplicity two,
    or counting one coordinate twice, destroys even L1 integrability. -/
def repeatedNorm : Fin 1 → Model 1 → ℝ := fun _ z => (Complex.normSq (z 0)) ^ 2
/-- Two labels on the same coordinate divisor for the distinctness regression. -/
def duplicateNorm : Fin 2 → Model 1 → ℝ := fun _ z => Complex.normSq (z 0)
/-- Failure of local integrability when multiplicity is incorrectly counted twice. -/
def MultiplicityBoundary : Prop :=
  ¬ Integrable (density repeatedNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)
/-- Failure of local integrability when two components are incorrectly identified. -/
def DistinctnessBoundary : Prop :=
  ¬ Integrable (density duplicateNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)

/-- The complete conjunction of all eight genuine consumer targets. -/
def AllConsumers : Prop :=
  PoleConsumer ∧
  MixedSignConsumer ∧
  CoordinateConsumer ∧
  ZeroExponentConsumer ∧
  EmptyDivisorConsumer ∧
  DimensionZeroConsumer ∧
  MultiplicityBoundary ∧
  DistinctnessBoundary

end FCapacityDistinctPrimeDensity.Consumers

namespace FCapacityDistinctPrimeDensity.NativeConsumers
open FCapacityDistinctPrimeDensity.Consumers

/-- The complete native PoleConsumer proposition,
on the same original concrete data. -/
def PoleConsumer : Prop :=
  admissibleExponent (fun _ : Fin 1 => (-1 / 2 : ℝ)) (3 / 2) ∧
  DensityConclusions (ν 1) poleNorm (fun _ => -1 / 2) (fun _ => 1) ε (3 / 2) ∧
  SmoothAway 1 {z | z 0 ≠ 0}
    (density poleNorm (fun _ => -1 / 2) (fun _ => 1))
    (regularized poleNorm (fun _ => -1 / 2) (fun _ => 1) ε)


/-- The complete native MixedSignConsumer proposition,
on the same original concrete data. -/
def MixedSignConsumer : Prop :=
  admissibleExponent mixedExponent (6 / 5) ∧
  DensityConclusions mixedν mixedNorm mixedExponent mixedB ε (6 / 5) ∧
  SmoothAway 2 {z | z 0 ≠ 0 ∧ z 1 ≠ 0}
    (density mixedNorm mixedExponent mixedB) (regularized mixedNorm mixedExponent mixedB ε)


/-- The complete native CoordinateConsumer proposition,
on the same original concrete data. -/
def CoordinateConsumer : Prop :=
  Measure.map swap (ν 2) = ν 2 ∧
  ∀ z : Model 2,
    density (fun i w => mixedNorm i (swap w)) mixedExponent (fun w => mixedB (swap w)) z =
      density mixedNorm mixedExponent mixedB (swap z)


/-- The complete native ZeroExponentConsumer proposition,
on the same original concrete data. -/
def ZeroExponentConsumer : Prop :=
  DensityConclusions (ν 1) poleNorm (fun _ => 0) (fun _ => 1) ε 2 ∧
  (∀ j z, regularized poleNorm (fun _ => 0) (fun _ => 1) ε j z = 1) ∧
  (density poleNorm (fun _ => 0) (fun _ => 1) =ᵐ[ν 1] fun _ => 1)


/-- The complete native EmptyDivisorConsumer proposition,
on the same original concrete data. -/
def EmptyDivisorConsumer : Prop :=
  DensityConclusions (ν 1) (emptyNorm 1) emptyExponent (fun z => 2 + Complex.normSq (z 0)) ε 2 ∧
  ∀ j z, regularized (emptyNorm 1) emptyExponent (fun w => 2 + Complex.normSq (w 0)) ε j z =
    density (emptyNorm 1) emptyExponent (fun w => 2 + Complex.normSq (w 0)) z


/-- The complete native DimensionZeroConsumer proposition,
on the same original concrete data. -/
def DimensionZeroConsumer : Prop :=
  (ν 0) univ = 1 ∧
  DensityConclusions (ν 0) (emptyNorm 0) emptyExponent (fun _ => 2) ε 2 ∧
  (∫ z, density (emptyNorm 0) emptyExponent (fun _ => 2) z ∂ν 0) = 2


/-- The complete native MultiplicityBoundary proposition,
on the same original concrete data. -/
def MultiplicityBoundary : Prop :=
  ¬ Integrable (density repeatedNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)

/-- The complete native DistinctnessBoundary proposition,
on the same original concrete data. -/
def DistinctnessBoundary : Prop :=
  ¬ Integrable (density duplicateNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)


/-- The complete conjunction of all eight genuine consumer targets. -/
def AllConsumers : Prop :=
  PoleConsumer ∧
  MixedSignConsumer ∧
  CoordinateConsumer ∧
  ZeroExponentConsumer ∧
  EmptyDivisorConsumer ∧
  DimensionZeroConsumer ∧
  MultiplicityBoundary ∧
  DistinctnessBoundary

end FCapacityDistinctPrimeDensity.NativeConsumers

end

end PortPengC1DensityConsumers

section PortC1BasicConsumers
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof
open Consumers

/-- The prescribed common regularization sequence is strictly positive. -/
theorem consumer_epsilon_pos (j : ℕ) : 0 < ε j := by
  unfold ε
  positivity

/-- The prescribed common regularization sequence decreases. -/
theorem consumer_epsilon_antitone : Antitone ε := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

/-- The prescribed common regularization sequence converges to zero. -/
theorem consumer_epsilon_tendsto : Tendsto ε atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Apply the proved local producer on the actual unweighted unit polydisc. -/
theorem unit_polydisc_density {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (κ : {i // i ∈ s} ↪ Fin n) (a : ι → ℝ)
    (u : ι → Model n → ℝ) (b : Model n → ℝ) (q : ℝ)
    (ha : ∀ i, -1 < a i) (hq : admissibleExponent a q)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (openPolydisc n 2))
    (hup : ∀ i z, z ∈ openPolydisc n 2 → 0 < u i z)
    (hb : ContDiffOn ℝ ∞ b (openPolydisc n 2))
    (hbp : ∀ z ∈ openPolydisc n 2, 0 < b z) :
    DensityConclusions (ν n) (localNorms n s κ u) a b ε q := by
  have hd := localDensity n ι s κ a u b (fun _ => 1) ε 1 q (by norm_num) ha hq
    (by simpa only [mul_one] using hu) (by simpa only [mul_one] using hup)
    (by simpa only [mul_one] using hb) contDiffOn_const
    (fun z hz => ⟨hbp z (by simpa only [mul_one] using hz), by norm_num⟩)
    consumer_epsilon_pos consumer_epsilon_antitone consumer_epsilon_tendsto
  simpa only [ν, ENNReal.ofReal_one, withDensity_const, one_smul] using hd.1

/-- The genuine pole norm is the local producer's single reduced coordinate. -/
theorem pole_localNorms :
    localNorms 1 Finset.univ
      (⟨Subtype.val, Subtype.val_injective⟩ : {i : Fin 1 // i ∈ Finset.univ} ↪ Fin 1)
      (fun _ _ => 1) = poleNorm := by
  funext i z
  simp [localNorms, poleNorm, Fin.eq_zero i]

/-- The pole consumer includes genuine Lq convergence and all-order smooth convergence. -/
theorem poleConsumer : PoleConsumer := by
  have hq : admissibleExponent (fun _ : Fin 1 => (-1 / 2 : ℝ)) (3 / 2) := by
    constructor <;> norm_num
  refine ⟨hq, ?_, ?_⟩
  · rw [← pole_localNorms]
    exact unit_polydisc_density _ _ _ _ _ _ (by intro i; norm_num) hq
      (fun _ => contDiffOn_const) (by intros; norm_num) contDiffOn_const (by intros; norm_num)
  · apply smoothAway_of_positive_norms {z : Model 1 | z 0 ≠ 0}
      (isOpen_ne.preimage (continuous_apply 0)) poleNorm _ (fun _ => 1) ε
    · intro i
      exact (contDiff_coordinate_normSq 0).contDiffOn
    · intro i z hz
      exact Complex.normSq_pos.mpr hz
    · exact contDiffOn_const
    · exact fun j => (consumer_epsilon_pos j).le
    · exact consumer_epsilon_tendsto

/-- A retained zero-discrepancy divisor contributes one to each regularized product. -/
theorem zeroExponentConsumer : ZeroExponentConsumer := by
  have hd : DensityConclusions (ν 1) poleNorm (fun _ => 0) (fun _ => 1) ε 2 := by
    rw [← pole_localNorms]
    exact unit_polydisc_density _ _ _ _ _ _ (by intro i; norm_num)
      (by constructor <;> norm_num) (fun _ => contDiffOn_const)
      (by intros; norm_num) contDiffOn_const (by intros; norm_num)
  refine ⟨hd, ?_, ?_⟩
  · intro j z
    simp only [regularized, Real.rpow_zero, Finset.prod_const_one, mul_one]
  · have he : ∀ᵐ z ∂ν 1, z ∉ exceptional poleNorm := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hd.1
    filter_upwards [he] with z hz
    simp only [density, ite_eq_right hz, Real.rpow_zero, Finset.prod_const_one, mul_one]

/-- Empty indexed divisors are a genuine application of the local density producer. -/
theorem empty_density (n : ℕ) (b : Model n → ℝ)
    (hb : ContDiffOn ℝ ∞ b (openPolydisc n 2))
    (hbp : ∀ z ∈ openPolydisc n 2, 0 < b z) :
    DensityConclusions (ν n) (emptyNorm n) emptyExponent b ε 2 := by
  let κ : {i : Fin 0 // i ∈ (∅ : Finset (Fin 0))} ↪ Fin n :=
    ⟨fun i => Fin.elim0 i.val, fun i => Fin.elim0 i.val⟩
  have he : localNorms n ∅ κ (fun _ _ => 1) = emptyNorm n := by
    funext i
    exact Fin.elim0 i
  rw [← he]
  exact unit_polydisc_density ∅ κ emptyExponent (fun _ _ => 1) b 2
    (fun i => Fin.elim0 i) ⟨by norm_num, fun i => Fin.elim0 i⟩
    (fun _ => contDiffOn_const) (by intros; norm_num) hb hbp

/-- With an empty divisor the limiting and regularized densities are the same coefficient. -/
theorem emptyDivisorConsumer : EmptyDivisorConsumer := by
  refine ⟨empty_density 1 (fun z => 2 + Complex.normSq (z 0))
    (contDiffOn_const.add (contDiff_coordinate_normSq 0).contDiffOn)
    (fun z _ => by have := Complex.normSq_nonneg (z 0); linarith), ?_⟩
  intro j z
  simp [regularized, density, exceptional, emptyNorm]

/-- The actual zero-dimensional coordinate volume has unit total mass. -/
theorem dimensionZero_volume : (ν 0) univ = 1 := by
  have hK : closedPolydisc 0 1 = univ := by
    ext z
    simp [closedPolydisc]
  simp only [ν, hK, Measure.restrict_univ]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure ℂ)) univ = 1
  rw [Measure.pi_univ]
  simp

/-- In dimension zero the empty-divisor density still has its positive mass two. -/
theorem dimensionZeroConsumer : DimensionZeroConsumer := by
  refine ⟨dimensionZero_volume, empty_density 0 (fun _ => 2)
    contDiffOn_const (by intros; norm_num), ?_⟩
  have he : density (emptyNorm 0) emptyExponent (fun _ => 2) = fun _ => 2 := by
    funext z
    simp [density, exceptional]
  rw [he, integral_const]
  simp [measureReal_def, dimensionZero_volume]

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1BasicConsumers

section PortC1MixedConsumers
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace FCapacityDistinctPrimeDensity.Proof
open Consumers

/-- The complex squared norm is real smooth. -/
theorem contDiff_complex_normSq : ContDiff ℝ ∞ Complex.normSq := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  convert (hr.mul hr).add (hi.mul hi) using 1
  rfl

/-- The two present primes in the three-component mixed consumer. -/
def mixedPresent : Finset (Fin 3) := Finset.univ.filter (fun i => i.val < 2)

/-- The actual distinct labels of the two present coordinate divisors. -/
def mixedCoordinate : {i // i ∈ mixedPresent} ↪ Fin 2 where
  toFun i := ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  inj' := by
    intro i j h
    exact Subtype.ext (Fin.ext (congrArg (fun k : Fin 2 => k.val) h))

/-- All three positive unit factors, including the varying absent factor. -/
def mixedUnits (i : Fin 3) (z : Model 2) : ℝ :=
  ![2 + Complex.normSq (z 1), 3 + Complex.normSq (z 0),
    4 + Complex.normSq (z 0 + z 1)] i

/-- The mixed consumer uses the literal local norms, with no factor omitted. -/
theorem mixed_localNorms : localNorms 2 mixedPresent mixedCoordinate mixedUnits = mixedNorm := by
  funext i z
  fin_cases i <;> rfl

/-- The mixed units are smooth on the entire original coordinate space. -/
theorem mixedUnits_smooth (i : Fin 3) : ContDiff ℝ ∞ (mixedUnits i) := by
  fin_cases i
  · exact contDiff_const.add (contDiff_coordinate_normSq 1)
  · exact contDiff_const.add (contDiff_coordinate_normSq 0)
  · exact contDiff_const.add (contDiff_complex_normSq.comp
      ((contDiff_apply ℝ ℂ 0).add (contDiff_apply ℝ ℂ 1)))

/-- The mixed units are everywhere strictly positive. -/
theorem mixedUnits_pos (i : Fin 3) (z : Model 2) : 0 < mixedUnits i z := by
  fin_cases i <;> exact add_pos_of_pos_of_nonneg (by norm_num) (Complex.normSq_nonneg _)

/-- The actual nonconstant density coefficient is smooth. -/
theorem mixedB_smooth : ContDiff ℝ ∞ mixedB :=
  contDiff_const.add (contDiff_complex_normSq.comp
    ((contDiff_apply ℝ ℂ 0).sub (contDiff_apply ℝ ℂ 1)))

/-- The actual nonconstant reference coefficient is smooth. -/
theorem mixedV_smooth : ContDiff ℝ ∞ mixedV :=
  contDiff_const.add (contDiff_complex_normSq.comp
    ((contDiff_apply ℝ ℂ 0).add (contDiff_apply ℝ ℂ 1)))

/-- The mixed consumer applies the complete local producer with its varying original data. -/
theorem mixedSignConsumer : MixedSignConsumer := by
  have ha : ∀ i, -1 < mixedExponent i := by intro i; fin_cases i <;> norm_num [mixedExponent]
  have hq : admissibleExponent mixedExponent (6 / 5) := by
    refine ⟨by norm_num, ?_⟩
    intro i hi
    fin_cases i <;> norm_num [mixedExponent] at *
  refine ⟨hq, ?_, ?_⟩
  · have hd := localDensity 2 (Fin 3) mixedPresent mixedCoordinate mixedExponent mixedUnits
      mixedB mixedV ε 1 (6 / 5) (by norm_num) ha hq
      (fun i => (mixedUnits_smooth i).contDiffOn) (fun i z _ => mixedUnits_pos i z)
      mixedB_smooth.contDiffOn mixedV_smooth.contDiffOn
      (fun z _ => by
        constructor <;> exact add_pos_of_pos_of_nonneg (by norm_num) (Complex.normSq_nonneg _))
      consumer_epsilon_pos consumer_epsilon_antitone consumer_epsilon_tendsto
    simpa only [mixed_localNorms, mixedν, ν] using hd.1
  · have hr (i : Fin 3) : ContDiff ℝ ∞ (mixedNorm i) := by
      fin_cases i
      · exact (mixedUnits_smooth 0).mul (contDiff_coordinate_normSq 0)
      · exact (mixedUnits_smooth 1).mul (contDiff_coordinate_normSq 1)
      · exact mixedUnits_smooth 2
    apply smoothAway_of_positive_norms {z : Model 2 | z 0 ≠ 0 ∧ z 1 ≠ 0}
      ((isOpen_ne.preimage (continuous_apply 0)).inter
        (isOpen_ne.preimage (continuous_apply 1))) mixedNorm mixedExponent mixedB ε
      (fun i => (hr i).contDiffOn) ?_ mixedB_smooth.contDiffOn
      (fun j => (consumer_epsilon_pos j).le) consumer_epsilon_tendsto
    intro i z hz
    have h0 := Complex.normSq_pos.mpr hz.1
    have h1 := Complex.normSq_pos.mpr hz.2
    fin_cases i
    · exact mul_pos (mixedUnits_pos 0 z) h0
    · exact mul_pos (mixedUnits_pos 1 z) h1
    · exact mixedUnits_pos 2 z

/-- The literal coordinate swap is a permutation of the original Pi measure coordinates. -/
theorem coordinateConsumer : CoordinateConsumer := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℂ) (Equiv.swap 0 1)
  have he : swap = e := by
    funext z i
    fin_cases i <;> simp [swap, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hp : MeasurePreserving swap (volume : Measure (Model 2)) volume := by
    rw [he]
    exact volume_measurePreserving_piCongrLeft _ _
  have hK : swap ⁻¹' closedPolydisc 2 1 = closedPolydisc 2 1 := by
    ext z
    simp [closedPolydisc, swap, Fin.forall_fin_two, and_comm]
  refine ⟨?_, ?_⟩
  · have hm := (hp.restrict_preimage (isCompact_closedPolydisc 2 1).measurableSet).map_eq
    simpa only [hK, ν] using hm
  · intro z
    rfl

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1MixedConsumers

section PortC1BoundaryProof
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace FCapacityDistinctPrimeDensity.Proof
open Consumers

/-- Integration on the actual one-coordinate model agrees with integration on the complex disc. -/
theorem integrableOn_model_one_iff (f : ℂ → ℝ) (R : ℝ) :
    IntegrableOn (fun z : Model 1 => f (z 0)) (closedPolydisc 1 R) ↔
      IntegrableOn f (Metric.closedBall 0 R) := by
  have h := (volume_preserving_piUnique (fun _ : Fin 1 => ℂ)).integrableOn_comp_preimage
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)).measurableEmbedding
    (f := f) (s := Metric.closedBall 0 R)
  have hs : (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)) ⁻¹'
      Metric.closedBall 0 R = closedPolydisc 1 R := by
    ext z
    simp [closedPolydisc, Metric.mem_closedBall, dist_zero_right]
  rw [hs] at h
  have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
  simpa only [Function.comp_def, MeasurableEquiv.piUnique_apply, hd] using h

/-- The inverse cube is nonintegrable in the actual one-coordinate model. -/
theorem not_integrable_coordinate_inverse_cube :
    ¬ Integrable (fun z : Model 1 => ‖z 0‖ ^ (-3 : ℝ)) (ν 1) := by
  intro h
  change IntegrableOn (fun z : Model 1 => ‖z 0‖ ^ (-3 : ℝ)) (closedPolydisc 1 1) at h
  have hc := (integrableOn_model_one_iff (fun z : ℂ => ‖z‖ ^ (-3 : ℝ)) 1).mp h
  have hb := hc.mono_set Metric.ball_subset_closedBall
  have ht := (integrableOn_complex_norm_rpow_iff (-3) 1 zero_lt_one).mp hb
  norm_num at ht

/-- Multiplicity two produces the inverse cube, including its chosen zero representative. -/
theorem density_repeated_eq_inverse_cube (z : Model 1) :
    density repeatedNorm (fun _ => -3 / 4) (fun _ => 1) z = ‖z 0‖ ^ (-3 : ℝ) := by
  by_cases hz : z 0 = 0
  · simp [density, exceptional, repeatedNorm, hz]
  have he : z ∉ exceptional repeatedNorm := by
    simpa [exceptional, repeatedNorm] using hz
  simp only [density, ite_eq_right he, repeatedNorm, Fin.prod_univ_one, one_mul]
  rw [Complex.normSq_eq_norm_sq, ← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [← Real.rpow_natCast_mul (norm_nonneg (z 0)) 4 (-(3 / 4))]
  norm_num

/-- Two labels on one coordinate also produce the same inverse cube. -/
theorem density_duplicate_eq_inverse_cube (z : Model 1) :
    density duplicateNorm (fun _ => -3 / 4) (fun _ => 1) z = ‖z 0‖ ^ (-3 : ℝ) := by
  by_cases hz : z 0 = 0
  · simp [density, exceptional, duplicateNorm, hz]
  have he : z ∉ exceptional duplicateNorm := by
    simpa [exceptional, duplicateNorm] using hz
  have hp : 0 < Complex.normSq (z 0) := Complex.normSq_pos.mpr hz
  simp only [density, ite_eq_right he, duplicateNorm, Fin.prod_univ_succ, Fin.prod_univ_zero,
    one_mul, mul_one]
  rw [← Real.rpow_add hp, Complex.normSq_eq_norm_sq]
  rw [← Real.rpow_natCast_mul (norm_nonneg (z 0)) 2 (-3 / 4 + -3 / 4)]
  norm_num

/-- The exact approved multiplicity boundary is nonintegrable. -/
theorem multiplicityBoundary : MultiplicityBoundary := by
  change ¬ Integrable (density repeatedNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)
  simpa only [show density repeatedNorm (fun _ => -3 / 4) (fun _ => 1) =
    (fun z => ‖z 0‖ ^ (-3 : ℝ)) from funext density_repeated_eq_inverse_cube] using
      not_integrable_coordinate_inverse_cube

/-- The exact approved distinctness boundary is nonintegrable. -/
theorem distinctnessBoundary : DistinctnessBoundary := by
  change ¬ Integrable (density duplicateNorm (fun _ => -3 / 4) (fun _ => 1)) (ν 1)
  simpa only [show density duplicateNorm (fun _ => -3 / 4) (fun _ => 1) =
    (fun z => ‖z 0‖ ^ (-3 : ℝ)) from funext density_duplicate_eq_inverse_cube] using
      not_integrable_coordinate_inverse_cube

end FCapacityDistinctPrimeDensity.Proof

end

end PortC1BoundaryProof

section PortC1AllConsumers
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
namespace FCapacityDistinctPrimeDensity.Proof

/-- All eight exact original consumer conclusions follow from the actual producers and models. -/
theorem allConsumers : Consumers.AllConsumers :=
  ⟨poleConsumer, mixedSignConsumer, coordinateConsumer, zeroExponentConsumer,
    emptyDivisorConsumer, dimensionZeroConsumer, multiplicityBoundary, distinctnessBoundary⟩

/-- The complete native consumer conjunction has the same literal eight proved conclusions. -/
theorem allNativeConsumers : NativeConsumers.AllConsumers := allConsumers

end FCapacityDistinctPrimeDensity.Proof

end PortC1AllConsumers

section PortC1WholeProof
set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
namespace FCapacityDistinctPrimeDensity.Proof
universe uI uM uV

/-- All six unchanged original analytic producers, with arbitrary original carrier universes. -/
theorem wholeAnalytic : WholeAnalyticContract.{uI, uM, uV} := by
  refine ⟨exponentChoice, nativeHaarConversion, localDensity, physicalChart, ?_⟩
  intro n M _ _ _ _ _ _ _ _ ι _ _ V
  intros
  exact ⟨reducedNormExtraction, resolvedDensity⟩

/-- The complete native six-producer contract follows with its literal original objects. -/
theorem wholeNativeAnalytic : Native.WholeAnalyticContract.{uI, uM, uV} := wholeAnalytic

/-- The full native analytic density and genuine-consumer package.
This does not supply a normal-projective-klt X, its resolution, or an adapted measure. -/
theorem wholeNativePackage :
    Native.WholeAnalyticContract.{uI, uM, uV} ∧ NativeConsumers.AllConsumers :=
  ⟨wholeNativeAnalytic, allNativeConsumers⟩

end FCapacityDistinctPrimeDensity.Proof

end PortC1WholeProof
