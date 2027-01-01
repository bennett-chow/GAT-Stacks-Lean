module

public import GenericTypeI.Section07.EntropyRadius
public import GenericTypeI.Section08.CubicTaylor
public import DifferentialGeometry.Geometry.Metric.Comparison.BallCapture
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 7 closure: hypothesis-decoupled proofs for the entropy-radius section

This file targets the repaired `s19-7dbfce7` statement layer of
`GenericTypeI/Statements/Section07.lean`.  It proves, from explicitly named geometric or
analytic bridges, the following `..._of` reductions:

* `LemGaussianInnerChartStatement` from the polynomial-loss estimate
  `GaussianInnerChartPolynomialBridge` (the Colding--Minicozzi/ Sobolev interpolation step of
  `paper/generic-type-i.tex:3099--3187` is not formalized);
* the repaired single-chart `LemExtensionL2DefectStatement` from the pointwise
  chart-coordinate bridge `ExtensionL2PointwiseChartBridge`; the weighted-`L²` passage
  itself is proved, and the repaired statement is shown definitionally equal to
  `LemExtensionL2DefectStatementFixed` of `GenericTypeI/Section07/EntropyRadius.lean`;
* `Sec07EntropyDropShorterWindowStatement` and `ThmProperEntropyRadiusStatement` from
  Perelman's identity, the one-sided dissipation lower bound and `chartRadius → ∞`;
* the repaired absolute-value form `LemAmbientCollarPhiStatement` of
  `lem:ambient-collar-phi` from `AmbientCollarPointwiseBridge`, and the same statement from
  `AmbientCollarSignedPointwiseBridge`; the manuscript uses `X=|x|`, so the old signed form is
  retained only through `collarDefectBound`/`collarDefectBound_neg_lt_pos` as a historical
  regression certificate;
* `LemBufferedCollarJetsStatement` from `BufferedCollarAnalyticBounds`, after proving
  unconditionally that a material collar satisfying `CollarContains` exists
  (`exists_collarContains`);
* `PropInstantRadiusStatement` from the target-strength lower bound
  `Sec07DissipationLowerBound`; this last theorem is explicitly recorded as a non-result, not
  as a proof of `prop:instant-radius`.

No `sorry`, `axiom`, `native_decide`, heartbeat override or linter suppression occurs.  The
unproved bridges are ordinary `Prop`s; see `the project notes` for the hypothesis inventory and the
compile/axiom evidence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u7 uA uB uC

variable {E : Type uA} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uB} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uC} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance sec07CloseInst1 : MeasurableSpace M := borel M
local instance sec07CloseInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec07CloseCylMeasurable : MeasurableSpace Sec07CylModel :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
local instance sec07CloseCylBorel : BorelSpace Sec07CylModel := ⟨rfl⟩

/-- `cylMeasure` is a probability measure (total mass one); this is the measure normalisation
used by `lem:extension-L2-defect`.  The Gaussian total-mass computation is reused from
`GenericTypeI.Section08.CubicTaylor`. -/
local instance sec07CloseCylMeasure_prob : IsProbabilityMeasure cylMeasure := by
  constructor
  have hreal : cylMeasure.real Set.univ = 1 := by
    have h := GenericTypeI.integral_cylMeasure_one
    rw [integral_const] at h
    simpa using h
  have hne : cylMeasure Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [Measure.real_def] at hreal
  calc cylMeasure Set.univ = ENNReal.ofReal ((cylMeasure Set.univ).toReal) :=
        (ENNReal.ofReal_toReal hne).symm
    _ = ENNReal.ofReal 1 := by rw [hreal]
    _ = 1 := by simp

/-- The polynomial-loss pointwise estimate that the proof of `lem:gaussian-inner-chart`
(`paper/generic-type-i.tex:3099--3187`) establishes before the final absorption of the
polynomial factor.  For perturbations satisfying the hypotheses of
`LemGaussianInnerChartStatement`, the `C^j` error on `D_T` is at most
`C L^N exp(-(R^2-b^2)/16)` with `R=L+D`, `T=L+d` and `b^2=x^2+4c`.  The target statement
has coefficient one; the passage from this polynomial loss to coefficient one is proved in
`lemGaussianInnerChartStatement_of_polynomialBridge`. -/
def GaussianInnerChartPolynomialBridge : Prop :=
  ∀ (j k : ℕ) (D d c : ℝ) (G : CylDeckGroup.{u7}),
    0 ≤ j → max 1 (2 * j) ≤ k → 0 < d → d < D → c = G.c →
  ∀ (Gm : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F),
    CompactSupportMetricPerturbation Gm →
    CompactSupportPotentialPerturbation F c →
    (∀ (γ : G.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation Gm (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation Gm p (fun i : Fin 2 => if i = 0 then v else w)) →
    (∀ (γ : G.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p) →
    ∀ (δ0 Cjet Ajet CE AE CV AV L0 : ℝ),
      0 < δ0 → 0 ≤ Cjet → 0 ≤ Ajet → 0 ≤ CE → 0 ≤ AE → 0 ≤ CV → 0 ≤ AV →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ L0' : ℝ, ∀ L : ℝ, max L0 L0' ≤ L →
        (∀ p : Sec07CylModel,
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) 2 p ≤ δ0 ∧
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) 2 p ≤ δ0) →
        (∀ p : Sec07CylModel, p.2 ^ 2 + 4 * c ≤ ((L + d) + 1 / L) ^ 2 →
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) k p +
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) k p ≤
            Cjet * L ^ Ajet) →
        (gaussianInnerChartE Gm F c ≤
          CE * L ^ AE * Real.exp (-(L + D) ^ 2 / 8)) →
        (|modelMassQuot G Gm F - 1| ≤
          CV * L ^ AV * Real.exp (-(L + D) ^ 2 / 16)) →
        ∀ p : Sec07CylModel, p.2 ^ 2 + 4 * c ≤ (L + d) ^ 2 →
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) j p +
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) j p ≤
            C * (L : ℝ) ^ N *
              Real.exp (-(((L + D) ^ 2 - (p.2 ^ 2 + 4 * c)) / 16))

/-- Polynomial domination of an exponential with positive linear rate: for every `C : ℝ`,
`N : ℕ` and `c > 0` there is `L0` such that `C L^N ≤ exp(c L)` for `L ≥ L0`. -/
lemma exists_mul_pow_le_exp {C c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → C * L ^ N ≤ Real.exp (c * L) := by
  have hlittle : (fun L : ℝ => L ^ N) =o[atTop] (fun L : ℝ => Real.exp (c * L)) :=
    isLittleO_pow_exp_pos_mul_atTop N hc
  have htend : Tendsto (fun L : ℝ => C * (L ^ N / Real.exp (c * L))) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (hlittle.tendsto_div_nhds_zero.const_mul C)
  have hev : ∀ᶠ L : ℝ in atTop, C * (L ^ N / Real.exp (c * L)) < 1 :=
    htend.eventually (isOpen_Iio.mem_nhds zero_lt_one)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  refine ⟨max L0 0, ?_⟩
  intro L hL
  have hlt : C * (L ^ N / Real.exp (c * L)) < 1 :=
    hL0 L (le_trans (le_max_left _ _) hL)
  have hexp : 0 < Real.exp (c * L) := Real.exp_pos _
  have hmul : C * (L ^ N / Real.exp (c * L)) * Real.exp (c * L) <
      1 * Real.exp (c * L) :=
    mul_lt_mul_of_pos_right hlt hexp
  have heq : C * (L ^ N / Real.exp (c * L)) * Real.exp (c * L) = C * L ^ N := by
    field_simp
  rw [heq, one_mul] at hmul
  exact le_of_lt hmul

/-- `lem:gaussian-inner-chart` from its polynomial-loss pointwise estimate: the polynomial
factor is absorbed by the exponential gap
`(R^2-T^2)/16 = (D-d)(2L+D+d)/16`, which grows linearly in `L` because `D > d`. -/
theorem lemGaussianInnerChartStatement_of_polynomialBridge
    (hBridge : GaussianInnerChartPolynomialBridge.{u7}) :
    LemGaussianInnerChartStatement.{u7} := by
  intro j k D d c G hj hk hd hdD hc Gm F hF hcompM hcompF hinv hpot
  obtain ⟨C, hC, N, L0', hbr⟩ :=
    hBridge j k D d c G hj hk hd hdD hc Gm F hF hcompM hcompF hinv hpot
      1 1 0 1 0 1 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L1, hL1⟩ := exists_mul_pow_le_exp (C := C) (c := (D - d) / 8) (by linarith) N
  refine ⟨1, 1, 0, 1, 0, 1, 0, max (max L0' L1) 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro L hL hLpos hsmall hjet hE hmass p hp
  have hL0' : L0' ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hL1' : L1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hLone : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hbrL := hbr L (max_le hLone hL0') hsmall hjet hE hmass p hp
  have hpoly : C * L ^ N ≤ Real.exp (((L + D) ^ 2 - (L + d) ^ 2) / 16) := by
    have hbase : C * L ^ N ≤ Real.exp ((D - d) / 8 * L) := hL1 L hL1'
    have hgap : (D - d) / 8 * L ≤ ((L + D) ^ 2 - (L + d) ^ 2) / 16 := by
      have hDd : 0 < D - d := by linarith
      have hDsum : 0 < D + d := by linarith
      have hDsq : 0 < D ^ 2 - d ^ 2 := by nlinarith [mul_pos hDd hDsum]
      have hrewrite : ((L + D) ^ 2 - (L + d) ^ 2) / 16 =
          (D - d) / 8 * L + (D ^ 2 - d ^ 2) / 16 := by ring
      rw [hrewrite]
      nlinarith
    exact le_trans hbase (Real.exp_le_exp.mpr hgap)
  calc
    tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation Gm p) j p +
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F c)
        (modelPotentialError_contMDiff F c hF) j p
        ≤ C * L ^ N *
            Real.exp (-(((L + D) ^ 2 - (p.2 ^ 2 + 4 * c)) / 16)) := hbrL
    _ ≤ Real.exp (((L + D) ^ 2 - (L + d) ^ 2) / 16) *
          Real.exp (-(((L + D) ^ 2 - (p.2 ^ 2 + 4 * c)) / 16)) := by
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (((p.2 ^ 2 + 4 * c) - (L + d) ^ 2) / 16) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ## The ambient-collar pointwise bound -/

/-- The scalar exponential comparison at the end of `lem:ambient-collar-phi`: if
`L ≤ (1-2σ)E`, `X ≤ L` and `L` is large, then the Gaussian bound is at most
`exp(-σ L²/4)`. -/
lemma eventually_collarDefectBound_le_exp (C A σ : ℝ)
    (hC : 0 < C) (hA : 0 ≤ A) (hσ0 : 0 < σ) (hσ : σ < 1 / 10) :
    ∃ L0 : ℝ, ∀ (E L X : ℝ), L0 ≤ L → L ≤ (1 - 2 * σ) * E →
      0 ≤ X → X ≤ L →
      collarDefectBound C A σ E L X ≤ Real.exp (-(σ * L ^ 2) / 4) := by
  let η : ℝ := σ / 100
  let K : ℝ := max (Real.log C) 0
  let B : ℝ := (1 - η) / (8 * (1 - 2 * σ) ^ 2) - 1 / 8
  have hB : (3 * σ / 8) ≤ B := by
    have hcoef0 : 0 < 1 - 2 * σ := by linarith
    have hdenpos : 0 < 8 * (1 - 2 * σ) ^ 2 := by positivity
    have hsqle : (1 - 2 * σ) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - 2 * σ := by linarith
      have h1 : 1 - 2 * σ ≤ 1 := by linarith
      exact pow_le_one₀ (n := 2) h0 h1
    have hdenle : 8 * (1 - 2 * σ) ^ 2 ≤ 8 := by nlinarith
    have hnum : 3 * σ ≤ (1 - η) - (1 - 2 * σ) ^ 2 := by
      dsimp [η]
      nlinarith [hσ0, hσ, sq_nonneg σ]
    have hcalc : B = ((1 - η) - (1 - 2 * σ) ^ 2) / (8 * (1 - 2 * σ) ^ 2) := by
      dsimp [B]
      field_simp
    rw [hcalc]
    have hstep1 : (3 * σ) / (8 * (1 - 2 * σ) ^ 2) ≤
        ((1 - η) - (1 - 2 * σ) ^ 2) / (8 * (1 - 2 * σ) ^ 2) :=
      div_le_div_of_nonneg_right hnum hdenpos.le
    have hstep2 : (3 * σ) / 8 ≤ (3 * σ) / (8 * (1 - 2 * σ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hdenpos hdenle
    linarith
  refine ⟨max 1 (8 * (K + A + 2 * C) / σ + 1), ?_⟩
  intro E L X hL hE hX0 hXL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hσpos : 0 < σ := hσ0
  have hcoef : 0 < 1 - 2 * σ := by linarith
  have hEpos : 0 < E := by
    have hmul : 0 < (1 - 2 * σ) * E := lt_of_lt_of_le (by linarith : (0:ℝ) < L) hE
    exact pos_of_mul_pos_left (by simpa [mul_comm] using hmul) hcoef.le
  have hEge : L / (1 - 2 * σ) ≤ E := by
    rw [div_le_iff₀ hcoef]
    linarith
  have hEsq : (L / (1 - 2 * σ)) ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEge 2
  have hXsq : X ^ 2 ≤ L ^ 2 := by nlinarith [hX0, hXL]
  have hK : Real.log C ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hlogL : Real.log (1 + L) ≤ L := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + L)
    linarith
  have hCL : C * (1 + L) ≤ 2 * C * L := by nlinarith [hC, hL1]
  have hpoly : Real.log C + A * Real.log (1 + L) + C * (1 + L) ≤ (σ / 8) * L ^ 2 := by
    have hA' : A * Real.log (1 + L) ≤ A * L := mul_le_mul_of_nonneg_left hlogL hA
    have hsum : Real.log C + A * Real.log (1 + L) + C * (1 + L) ≤
        K + (A + 2 * C) * L := by linarith
    have hKLin : K + (A + 2 * C) * L ≤ (K + A + 2 * C) * L := by nlinarith [hK0, hL1]
    have hconst : K + A + 2 * C ≤ (σ / 8) * L := by
      have hbig : 8 * (K + A + 2 * C) / σ + 1 ≤ L := le_trans (le_max_right _ _) hL
      have hbig' : 8 * (K + A + 2 * C) / σ ≤ L - 1 := by linarith
      rw [div_le_iff₀ hσpos] at hbig'
      nlinarith
    have hmain : (K + A + 2 * C) * L ≤ (σ / 8) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hconst (le_trans (by norm_num : (0:ℝ) ≤ 1) hL1)
      nlinarith [this]
    linarith
  have hEterm : -(1 - η) * E ^ 2 / 8 ≤ -(1 - η) * (L / (1 - 2 * σ)) ^ 2 / 8 := by
    have hcoef' : 0 ≤ (1 - η) / 8 := by
      have hη1 : η < 1 := by dsimp [η]; linarith
      have hpos : 0 < 1 - η := by linarith
      positivity
    nlinarith [hEsq]
  have hXterm : X ^ 2 / 8 ≤ L ^ 2 / 8 := by nlinarith
  have hCXterm : C * (1 + X) ≤ C * (1 + L) := by nlinarith [hC, hXL]
  have hkey : -(1 - η) * (L / (1 - 2 * σ)) ^ 2 / 8 + L ^ 2 / 8 = -B * L ^ 2 := by
    dsimp [B]
    field_simp
    ring
  have hB' : (3 * σ / 8) * L ^ 2 ≤ B * L ^ 2 :=
    mul_le_mul_of_nonneg_right hB (sq_nonneg L)
  have hlog_eq : Real.log (collarDefectBound C A σ E L X) =
      Real.log C + A * Real.log (1 + L) +
        (-(1 - η) * E ^ 2 / 8 + X ^ 2 / 8 + C * (1 + X)) := by
    unfold collarDefectBound
    rw [Real.log_mul (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (by linarith) A).ne')
      (Real.exp_pos _).ne']
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) A).ne']
    rw [Real.log_rpow (by linarith) A, Real.log_exp]
  have hlog_le : Real.log (collarDefectBound C A σ E L X) ≤ -(σ * L ^ 2) / 4 := by
    rw [hlog_eq]
    have hstep1 : Real.log C + A * Real.log (1 + L) +
        (-(1 - η) * E ^ 2 / 8 + X ^ 2 / 8 + C * (1 + X)) ≤
        Real.log C + A * Real.log (1 + L) +
          (-(1 - η) * (L / (1 - 2 * σ)) ^ 2 / 8 + L ^ 2 / 8 + C * (1 + L)) := by
      linarith
    have hstep2 : Real.log C + A * Real.log (1 + L) +
          (-(1 - η) * (L / (1 - 2 * σ)) ^ 2 / 8 + L ^ 2 / 8 + C * (1 + L)) =
        Real.log C + A * Real.log (1 + L) + (-B * L ^ 2 + C * (1 + L)) := by
      rw [hkey]
    have hstep3 : Real.log C + A * Real.log (1 + L) + (-B * L ^ 2 + C * (1 + L)) ≤
        (σ / 8) * L ^ 2 - B * L ^ 2 := by linarith
    have hstep4 : (σ / 8) * L ^ 2 - B * L ^ 2 ≤ -(σ * L ^ 2) / 4 := by
      nlinarith [hB']
    linarith
  have hcb_pos : 0 < collarDefectBound C A σ E L X := by
    unfold collarDefectBound
    positivity
  rw [← Real.log_le_log_iff hcb_pos (Real.exp_pos _), Real.log_exp]
  exact hlog_le

/-- Historical regression certificate: the old signed `collarDefectBound` is strictly smaller
at `X = -L` than at `X = L` (for `C,L > 0`), because its linear term is `C(1+X)`.  The
manuscript uses `X=|x|`; this is why the repaired `LemAmbientCollarPhiStatement` uses
`collarDefectBoundAbs`. -/
lemma collarDefectBound_neg_lt_pos (C A σ E L : ℝ) (hC : 0 < C) (hL : 0 < L) :
    collarDefectBound C A σ E L (-L) < collarDefectBound C A σ E L L := by
  unfold collarDefectBound
  have hbase : 0 < C * (1 + L) ^ A := by
    have h1L : 0 < 1 + L := by linarith
    positivity
  apply mul_lt_mul_of_pos_left _ hbase
  apply Real.exp_lt_exp.mpr
  have hlin : C * (1 + (-L)) < C * (1 + L) := by nlinarith
  have hsq : (-L) ^ 2 = L ^ 2 := by ring
  rw [hsq]
  nlinarith

/-- The historical signed collar bound is at most the manuscript's absolute-value bound at the
same point. -/
lemma collarDefectBound_le_collarDefectBoundAbs (C A σ E L X : ℝ)
    (hC : 0 < C) (hL : 0 < 1 + L) :
    collarDefectBound C A σ E L X ≤ collarDefectBoundAbs C A σ E L X := by
  unfold collarDefectBound collarDefectBoundAbs
  have hbase : 0 ≤ C * (1 + L) ^ A := by
    exact mul_nonneg hC.le (Real.rpow_pos_of_pos hL A).le
  apply mul_le_mul_of_nonneg_left _ hbase
  apply Real.exp_le_exp.mpr
  have hx : X ≤ |X| := le_abs_self X
  nlinarith

/-- Absolute-value form of `eventually_collarDefectBound_le_exp`, matching the manuscript's
`X=|x|`. -/
lemma eventually_collarDefectBoundAbs_le_exp (C A σ : ℝ)
    (hC : 0 < C) (hA : 0 ≤ A) (hσ0 : 0 < σ) (hσ : σ < 1 / 10) :
    ∃ L0 : ℝ, ∀ (E L X : ℝ), L0 ≤ L → L ≤ (1 - 2 * σ) * E →
      0 ≤ X → X ≤ L →
      collarDefectBoundAbs C A σ E L X ≤ Real.exp (-(σ * L ^ 2) / 4) := by
  obtain ⟨L0, hL0⟩ := eventually_collarDefectBound_le_exp C A σ hC hA hσ0 hσ
  refine ⟨L0, ?_⟩
  intro E L X hL hE hX0 hXL
  simpa [collarDefectBound, collarDefectBoundAbs, abs_of_nonneg hX0] using hL0 E L X hL hE hX0 hXL

/-- The first (pointwise) inequality of `lem:ambient-collar-phi`, with the axial variable
entering through `|x|` as in the manuscript (`paper/generic-type-i.tex:2689--2701`).  It is the
geometric input produced by canonical-neighborhood compactness, the Hamilton--Ivey estimate,
Bamler's heat-kernel bound and the Souplet--Zhang log-gradient estimate; those arguments are
not formalized here.  The scalar passage from this bound to `exp(-σ L²/4)` is proved below. -/
def AmbientCollarPointwiseBridge : Prop :=
  ∀ (d W σ : ℝ) (k j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 →
  5 ≤ j → k + 2 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    ∃ (C A : ℝ), 0 < C ∧ 0 ≤ A ∧
    ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k
            ((F i).F p) ≤
          collarDefectBoundAbs C A σ E (L i) (((p : Sec07CylModel).2))) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k y ≤
          collarDefectBoundAbs C A σ E (L i) (L i))

/-- The absolute-value form of `lem:ambient-collar-phi`: `X=|x|` on the inner chart and `X=L`
on the ambient collar, exactly as in `paper/generic-type-i.tex:2689--2701`.  After the statement
repair this is definitionally the same proposition as `LemAmbientCollarPhiStatement`; the name
is kept for downstream compatibility. -/
def LemAmbientCollarPhiStatementFixed : Prop :=
  ∀ (d W σ : ℝ) (k j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 →
  5 ≤ j → k + 2 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    ∃ (C A : ℝ), 0 < C ∧ 0 ≤ A ∧
    ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k
            ((F i).F p) ≤
          collarDefectBoundAbs C A σ E (L i) (((p : Sec07CylModel).2)) ∧
        collarDefectBoundAbs C A σ E (L i) (((p : Sec07CylModel).2)) ≤
          Real.exp (-(σ * (L i) ^ 2) / 4)) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k y ≤
          collarDefectBoundAbs C A σ E (L i) (L i) ∧
        collarDefectBoundAbs C A σ E (L i) (L i) ≤
          Real.exp (-(σ * (L i) ^ 2) / 4))

/-- The faithful absolute-value form of `lem:ambient-collar-phi` from its pointwise defect
input.  Only the scalar exponential comparison `collarDefectBoundAbs ≤ exp(-σL²/4)` is proved
here; the compactness/heat-jet input is the explicit bridge `AmbientCollarPointwiseBridge`. -/
theorem lemAmbientCollarPhiStatementFixed_of_pointwiseBridge
    (hBridge : AmbientCollarPointwiseBridge (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K)) :
    LemAmbientCollarPhiStatementFixed (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K) := by
  intro d W σ k j hd hW hσ hσ10 hj hkj z G lam hker hdens hlam hlam0 htan hfs
  obtain ⟨C, A, hC, hA, hbridge⟩ :=
    hBridge d W σ k j hd hW hσ hσ10 hj hkj z G lam hker hdens hlam hlam0 htan hfs
  obtain ⟨L0exp, hLexp⟩ := eventually_collarDefectBoundAbs_le_exp C A σ hC hA hσ hσ10
  refine ⟨C, A, hC, hA, ?_⟩
  intro L hLtend hLE F
  obtain ⟨i0, hi0⟩ := hbridge L hLtend hLE F
  have hevL : ∀ᶠ i : ℕ in atTop, L0exp ≤ L i :=
    hLtend.eventually (eventually_ge_atTop L0exp)
  obtain ⟨i1, hi1⟩ := eventually_atTop.1 hevL
  have hevpos : ∀ᶠ i : ℕ in atTop, 0 < L i :=
    hLtend.eventually (eventually_gt_atTop 0)
  obtain ⟨i2, hi2⟩ := eventually_atTop.1 hevpos
  refine ⟨max (max i0 i1) i2, ?_⟩
  intro i hi
  have hi0' : i0 ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi)
  have hi1' : i1 ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi)
  have hi2' : i2 ≤ i := le_trans (le_max_right _ _) hi
  have hLi : L0exp ≤ L i := hi1 i hi1'
  have hLpos : 0 < L i := hi2 i hi2'
  have hb := hi0 i hi0'
  dsimp only at hb ⊢
  constructor
  · intro p hp
    have hbound := hb.1 p hp
    have hXle : |((p : Sec07CylModel).2)| ≤ L i := by
      linarith
    have hexpAbs := hLexp (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) |((p : Sec07CylModel).2)| hLi (hLE i) (abs_nonneg _) hXle
    have hEq : collarDefectBoundAbs C A σ
          (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
          (L i) (((p : Sec07CylModel).2)) =
        collarDefectBoundAbs C A σ
          (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
          (L i) |((p : Sec07CylModel).2)| := by
      unfold collarDefectBoundAbs
      rw [← sq_abs (((p : Sec07CylModel).2)), abs_abs]
    exact ⟨hbound, by rw [hEq]; exact hexpAbs⟩
  · intro y hy
    have hbound := hb.2 y hy
    have hexp := hLexp (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) (L i) hLi (hLE i) hLpos.le le_rfl
    exact ⟨hbound, hexp⟩


/-- The signed pointwise form of `lem:ambient-collar-phi`: the first displayed inequality
with `collarDefectBound` (signed `X`), exactly as in the statement layer.  This bridge is the
same geometric input as `AmbientCollarPointwiseBridge`, but keeps the signed bound; the scalar
passage to `exp(-σL²/4)` is proved below for both signs. -/
def AmbientCollarSignedPointwiseBridge : Prop :=
  ∀ (d W σ : ℝ) (k j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 →
  5 ≤ j → k + 2 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    ∃ (C A : ℝ), 0 < C ∧ 0 ≤ A ∧
    ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k
            ((F i).F p) ≤
          collarDefectBound C A σ E (L i) (((p : Sec07CylModel).2))) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k y ≤
          collarDefectBound C A σ E (L i) (L i))

/-- The scalar comparison for the signed bound at either sign of `X`, using
`collarDefectBound ≤ collarDefectBoundAbs` and the absolute-value comparison. -/
lemma eventually_collarDefectBound_le_exp_abs (C A σ : ℝ)
    (hC : 0 < C) (hA : 0 ≤ A) (hσ0 : 0 < σ) (hσ : σ < 1 / 10) :
    ∃ L0 : ℝ, ∀ (E L X : ℝ), L0 ≤ L → 0 < L → L ≤ (1 - 2 * σ) * E →
      |X| ≤ L → collarDefectBound C A σ E L X ≤ Real.exp (-(σ * L ^ 2) / 4) := by
  obtain ⟨L0, hL0⟩ := eventually_collarDefectBoundAbs_le_exp C A σ hC hA hσ0 hσ
  refine ⟨L0, ?_⟩
  intro E L X hL hLpos hE hX
  have hbase : 0 ≤ C * (1 + L) ^ A := by
    have h1L : 0 < 1 + L := by linarith
    exact mul_nonneg hC.le (Real.rpow_pos_of_pos h1L A).le
  have hcmp : collarDefectBound C A σ E L X ≤ collarDefectBoundAbs C A σ E L X := by
    unfold collarDefectBound collarDefectBoundAbs
    apply mul_le_mul_of_nonneg_left _ hbase
    apply Real.exp_le_exp.mpr
    have hx : X ≤ |X| := le_abs_self X
    nlinarith
  have hEq : collarDefectBoundAbs C A σ E L X = collarDefectBoundAbs C A σ E L |X| := by
    unfold collarDefectBoundAbs
    rw [← sq_abs X, abs_abs]
  have hexp := hL0 E L |X| hL hE (abs_nonneg X) hX
  exact le_trans hcmp (by rwa [hEq])

/-- The repaired absolute-value `LemAmbientCollarPhiStatement` from the signed pointwise
bridge.  At a point with signed coordinate `X`, the signed bridge bounds the defect by
`collarDefectBound C A σ E L X`, which is at most `collarDefectBoundAbs C A σ E L X`
(`collarDefectBound_le_collarDefectBoundAbs`); the scalar absolute-value comparison then gives
`exp(-σ L²/4)`. -/
theorem lemAmbientCollarPhiStatement_of_signedPointwiseBridge
    (hBridge : AmbientCollarSignedPointwiseBridge (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K)) :
    LemAmbientCollarPhiStatement (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K) := by
  intro d W σ k j hd hW hσ hσ10 hj hkj z G lam hker hdens hlam hlam0 htan hfs
  obtain ⟨C, A, hC, hA, hbridge⟩ :=
    hBridge d W σ k j hd hW hσ hσ10 hj hkj z G lam hker hdens hlam hlam0 htan hfs
  obtain ⟨L0exp, hLexp⟩ := eventually_collarDefectBoundAbs_le_exp C A σ hC hA hσ hσ10
  refine ⟨C, A, hC, hA, ?_⟩
  intro L hLtend hLE F
  obtain ⟨i0, hi0⟩ := hbridge L hLtend hLE F
  have hevL : ∀ᶠ i : ℕ in atTop, L0exp ≤ L i :=
    hLtend.eventually (eventually_ge_atTop L0exp)
  obtain ⟨i1, hi1⟩ := eventually_atTop.1 hevL
  have hevpos : ∀ᶠ i : ℕ in atTop, 0 < L i :=
    hLtend.eventually (eventually_gt_atTop 0)
  obtain ⟨i2, hi2⟩ := eventually_atTop.1 hevpos
  refine ⟨max (max i0 i1) i2, ?_⟩
  intro i hi
  have hi0' : i0 ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi)
  have hi1' : i1 ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi)
  have hi2' : i2 ≤ i := le_trans (le_max_right _ _) hi
  have hLi : L0exp ≤ L i := hi1 i hi1'
  have hLpos : 0 < L i := hi2 i hi2'
  have hL1 : 0 < 1 + L i := by linarith
  have hb := hi0 i hi0'
  dsimp only at hb ⊢
  constructor
  · intro p hp
    have hXle : |((p : Sec07CylModel).2)| ≤ L i := by linarith
    have hcmp := collarDefectBound_le_collarDefectBoundAbs C A σ
      (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) (((p : Sec07CylModel).2)) hC hL1
    have hexp := hLexp (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) |((p : Sec07CylModel).2)| hLi (hLE i) (abs_nonneg _) hXle
    have hEq : collarDefectBoundAbs C A σ
          (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
          (L i) (((p : Sec07CylModel).2)) =
        collarDefectBoundAbs C A σ
          (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
          (L i) |((p : Sec07CylModel).2)| := by
      unfold collarDefectBoundAbs
      rw [← sq_abs (((p : Sec07CylModel).2)), abs_abs]
    exact ⟨le_trans (hb.1 p hp) hcmp, by rw [hEq]; exact hexp⟩
  · intro y hy
    have hbound := hb.2 y hy
    have hcmp := collarDefectBound_le_collarDefectBoundAbs C A σ
      (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) (L i) hC hL1
    have hexp := hLexp (entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)))
      (L i) (L i) hLi (hLE i) hLpos.le le_rfl
    exact ⟨le_trans hbound hcmp, hexp⟩

/-! ## The shorter-window theorem from the one-sided local radius estimate -/

/-- The one-sided local radius (dissipation) estimate isolated from
`paper/generic-type-i.tex:3320--3393`: on the shorter window
`[e^{-b}λ_i, e^{b}λ_i]`, the integral of Perelman's dissipation density is at least
`c exp(-(1+η) A_i²/4)` for every `η > 0`, uniformly for large `i`.  This is the geometric
input supplied by the almost-maximal-chart argument; it is not the desired shorter-window
conclusion. -/
def Sec07DissipationIntegralLowerBound (z : TerminalKernel S K) (G : CylDeckGroup.{uC})
    (lam : ℕ → ℝ) (j : ℕ) (b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    c * Real.exp (-(1 + η) *
        (chartRadius (S := S) (K := K) (T := T) G z (lam i) j) ^ 2 / 4) ≤
      ∫ τ in (Real.exp (-b) * lam i)..(Real.exp b * lam i),
        (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ))

/-- `Entropy drop on a shorter window` (`paper/generic-type-i.tex:3394`) from Perelman's
identity, the one-sided local radius estimate and the per-sequence
divergence `A_i → ∞`.  The real-analysis core is `sec07_entropy_radius_lower_bound`. -/
theorem sec07EntropyDropShorterWindowStatement_of_integralLowerBound
    (hId : ∀ z : TerminalKernel S K, Sec07PerelmanIdentity (S := S) (K := K) z)
    (hLow : ∀ (b : ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ)
      (j : ℕ),
      0 < b → b ≤ Real.log 2 → 5 ≤ j →
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Sec07DissipationIntegralLowerBound (S := S) (K := K) z G lam j b)
    (hA : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Tendsto (fun i =>
        chartRadius (S := S) (K := K) (T := T) G z (lam i) j) atTop atTop) :
    Sec07EntropyDropShorterWindowStatement (S := S) (K := K) := by
  intro ε b j hε0 hε1 hb0 hb1 hj z G lam hker hdens hlam hlam0 htan
  obtain ⟨η, hηpos, hηε⟩ := sec07_exists_eta_small hε0 hε1
  obtain ⟨c, hc, hlow⟩ := hLow b z G lam j hb0 hb1 hj hker hdens hlam hlam0 htan η hηpos
  let A : ℕ → ℝ := fun i =>
    chartRadius (S := S) (K := K) (T := T) G z (lam i) j
  let d : ℕ → ℝ := fun i =>
    terminalWEntropy (S := S) (K := K) z (Real.exp (-b) * lam i) -
      terminalWEntropy (S := S) (K := K) z (Real.exp b * lam i)
  have hT : ∀ᶠ i in atTop, Real.exp b * lam i ≤ T := by
    have hlim : Tendsto (fun i => Real.exp b * lam i) atTop (𝓝 0) := by
      simpa using hlam0.const_mul (Real.exp b)
    filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hT)] with i hi
    exact le_of_lt hi
  have hlow' : ∀ᶠ i in atTop, c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) ≤ d i := by
    filter_upwards [hT, hlow] with i hTi hlowi
    have ha : 0 < Real.exp (-b) * lam i :=
      mul_pos (Real.exp_pos _) (hlam i).1
    have hle : Real.exp (-b) * lam i ≤ Real.exp b * lam i := by
      have hsub : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right hsub (hlam i).1.le
    have hdrop := sec07_shorterWindow_drop_eq_integral_of_perelman (S := S) (K := K)
      (z := z) (hId z) hb0 (hlam i).1 hTi
    have hdi : d i =
        ∫ τ in (Real.exp (-b) * lam i)..(Real.exp b * lam i),
          (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)) := by
      simpa [d] using hdrop
    rw [hdi]
    simpa [A] using hlowi
  have hdpos : ∀ᶠ i in atTop, 0 < d i := by
    filter_upwards [hlow'] with i hi
    exact lt_of_lt_of_le (by positivity) hi
  have hmain : ∀ᶠ i in atTop,
      (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) ≤ A i :=
    sec07_entropy_radius_lower_bound hc hε1 hηε hdpos hlow'
      (hA j z G lam hker hdens hlam hlam0 htan)
  have hboth : ∀ᶠ i in atTop,
      0 < d i ∧ (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) ≤ A i :=
    hdpos.and hmain
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 hboth
  exact ⟨i0, fun i hi => by simpa [d, A] using hi0 i hi⟩

/-- `thm:proper-entropy-radius` from the shorter-window theorem (the `b = log 2` case).
This is a named wrapper around the existing reduction in
`GenericTypeI/Section07/EntropyRadius.lean`. -/
theorem thmProperEntropyRadiusStatement_of_shorterWindow
    (hShort : Sec07EntropyDropShorterWindowStatement (S := S) (K := K)) :
    ThmProperEntropyRadiusStatement (S := S) (K := K) :=
  thmProperEntropyRadius_of_shorterWindow (S := S) (K := K) hShort

/-- `thm:proper-entropy-radius` directly from Perelman's identity, the one-sided local radius
estimate and the per-sequence divergence `A_i → ∞`, by composing the shorter-window theorem
with its `b = log 2` case. -/
theorem thmProperEntropyRadiusStatement_of_integralLowerBound
    (hId : ∀ z : TerminalKernel S K, Sec07PerelmanIdentity (S := S) (K := K) z)
    (hLow : ∀ (b : ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ)
      (j : ℕ),
      0 < b → b ≤ Real.log 2 → 5 ≤ j →
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Sec07DissipationIntegralLowerBound (S := S) (K := K) z G lam j b)
    (hA : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Tendsto (fun i =>
        chartRadius (S := S) (K := K) (T := T) G z (lam i) j) atTop atTop) :
    ThmProperEntropyRadiusStatement (S := S) (K := K) :=
  thmProperEntropyRadiusStatement_of_shorterWindow
    (sec07EntropyDropShorterWindowStatement_of_integralLowerBound hId hLow hA)

/-! ## Weighted `L²` defect on the extended chart -/

/-- The pointwise chart-coordinate defect bound behind the repaired
`lem:extension-L2-defect` (`paper/generic-type-i.tex:3067--3095`).  The statement layer now has
a single extension chart family `F`; its hypothesis is the intrinsic bound on
`defectJetNorm`.  This bridge supplies the remaining geometric comparison: on the extended
axial domain `|x| ≤ L+D` the coordinate jet norm of the pulled-back defect is pointwise at most
the same exponential, and it is measurable.  The intrinsic-to-coordinate comparison is not
formalized here; the `L²` passage from this pointwise input is proved below. -/
def ExtensionL2PointwiseChartBridge : Prop :=
  ∀ (σ D a d c : ℝ) (j : ℕ),
    0 < σ → σ < 1 / 10 → 0 < D → 0 < a → 0 < d → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ) (L : ℕ → ℝ),
    c = G.c →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    (F : ∀ i, ApproxCylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i) D a d) →
    (∀ i : ℕ, ∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i + D →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) 0
        ((F i).F p) ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      Measurable (fun p : Sec07CylModel =>
        tensorSectionJetAt (I := CylModelI) (N := Sec07CylModel) 2
          (fun q => chartDefectAt (I := I) (H := H) (F i).F
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) q) 0 p) ∧
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i + D →
        tensorSectionJetAt (I := CylModelI) (N := Sec07CylModel) 2
          (fun q => chartDefectAt (I := I) (H := H) (F i).F
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) q) 0
          (p : Sec07CylModel) ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8))

/-- The repaired single-chart form of `lem:extension-L2-defect` from its pointwise
chart-coordinate bridge.  The weighted `L²` passage is proved, using that `cylMeasure` is a
probability measure and `sec07_sqrt_integral_indicator_sq_le_of_pointwise`; the only remaining
input is the pointwise chart-coordinate bound encoded in
`ExtensionL2PointwiseChartBridge`. -/
theorem lemExtensionL2DefectStatement_of_pointwiseChartBridge
    (hBridge : ExtensionL2PointwiseChartBridge (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K)) :
    LemExtensionL2DefectStatement (E := E) (H := H) (I := I) (M := M)
      (S := S) (K := K) := by
  intro σ D a d c j hσ hσ10 hD ha hd hj z G lam L hc hker hdens hlam hlam0 htan
    hfs hL hLE F hpoint
  obtain ⟨i0, hi0⟩ :=
    hBridge σ D a d c j hσ hσ10 hD ha hd hj z G lam L hc hker hdens hlam hlam0 htan
      hL hLE hfs F hpoint
  refine ⟨i0, fun i hi => ?_⟩
  obtain ⟨hmeas, hpt⟩ := hi0 i hi
  let B : ℝ := Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hΩ : MeasurableSet (axialClosed (L i + D)) := by
    unfold axialClosed
    measurability
  have hle := sec07_sqrt_integral_indicator_sq_le_of_pointwise (μ := cylMeasure)
    (Φ := fun p : Sec07CylModel =>
      tensorSectionJetAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun q => chartDefectAt (I := I) (H := H) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) q) 0 p)
    hB hΩ hmeas ?_
  · simpa [weightedChartDefectL2, Set.indicator, B] using hle
  · intro p hp
    have hp' : |((p : Sec07CylModel).2)| ≤ L i + D := by
      simpa [axialClosed] using hp
    have hnonneg : 0 ≤ tensorSectionJetAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun q => chartDefectAt (I := I) (H := H) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) q) 0 p := by
      unfold tensorSectionJetAt
      positivity
    rw [abs_of_nonneg hnonneg]
    exact hpt ⟨p, (F i).contains p hp'⟩ hp'

/-- The repaired `s19` statement is definitionally the single-chart fixed form already present
in `GenericTypeI/Section07/EntropyRadius.lean`; this records the repair explicitly. -/
theorem lemExtensionL2DefectStatement_iff_fixed :
    LemExtensionL2DefectStatement (E := E) (H := H) (I := I) (M := M)
        (S := S) (K := K) ↔
      LemExtensionL2DefectStatementFixed (E := E) (H := H) (I := I) (M := M)
        (S := S) (K := K) :=
  Iff.rfl


/-! ## The material collar: existence of a set satisfying `CollarContains` -/

/-- The candidate material collar used in `lem:buffered-collar-jets`: the union of the open
`5`-neighbourhoods of the inner chart images and the open `(W+5)`-neighbourhoods of the level
`|x| = L-d`.  The manuscript's material collar is a thickening of exactly these two pieces
(`paper/generic-type-i.tex:2935--2952`); the analytic heat-jet bounds on the resulting set are
a separate input. -/
noncomputable def bufferedCollarCandidate {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (d W : ℝ) : Set M :=
  {y : M | ∃ (i : ℕ) (p : (F i).U),
      |((p : Sec07CylModel).2)| ≤ L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
          ENNReal.ofReal 5} ∪
    {y : M | ∃ (i : ℕ) (p : (F i).U),
      |((p : Sec07CylModel).2)| = L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
          ENNReal.ofReal (W + 5)}

omit [CompleteSpace E] [IsManifold I 1 M] in
private lemma continuous_collarDist {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (i : ℕ) (p : (F i).U) :
    Continuous (fun y : M =>
      riemannianEDistOf (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p)) := by
  simpa only [riemannianEDistOf_comm] using
    (DifferentialGeometry.Geometry.Metric.Comparison.continuous_riemannianEDistOf
      (I := I) (M := M) (rescaledSliceMetric (S := S) (T := T) (lam i)) ((F i).F p))

omit [CompleteSpace E] [IsManifold I 1 M] in
private lemma isOpen_innerCollar {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (d : ℝ) :
    IsOpen {y : M | ∃ (i : ℕ) (p : (F i).U),
      |((p : Sec07CylModel).2)| ≤ L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
          ENNReal.ofReal 5} := by
  rw [show {y : M | ∃ (i : ℕ) (p : (F i).U),
        |((p : Sec07CylModel).2)| ≤ L i - d ∧
          riemannianEDistOf (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
            ENNReal.ofReal 5} =
      ⋃ (i : ℕ), ⋃ (p : (F i).U),
        {y : M | |((p : Sec07CylModel).2)| ≤ L i - d ∧
          riemannianEDistOf (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
            ENNReal.ofReal 5} by
    ext y
    simp only [Set.mem_iUnion]
    rfl]
  refine isOpen_iUnion fun i => isOpen_iUnion fun p => ?_
  by_cases hp : |((p : Sec07CylModel).2)| ≤ L i - d
  · simpa [hp] using
      (isOpen_lt (continuous_collarDist (S := S) (K := K) z G lam L F i p) continuous_const)
  · simp [hp]

omit [CompleteSpace E] [IsManifold I 1 M] in
private lemma isOpen_ambientCollar {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (d W : ℝ) :
    IsOpen {y : M | ∃ (i : ℕ) (p : (F i).U),
      |((p : Sec07CylModel).2)| = L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
          ENNReal.ofReal (W + 5)} := by
  rw [show {y : M | ∃ (i : ℕ) (p : (F i).U),
        |((p : Sec07CylModel).2)| = L i - d ∧
          riemannianEDistOf (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
            ENNReal.ofReal (W + 5)} =
      ⋃ (i : ℕ), ⋃ (p : (F i).U),
        {y : M | |((p : Sec07CylModel).2)| = L i - d ∧
          riemannianEDistOf (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) <
            ENNReal.ofReal (W + 5)} by
    ext y
    simp only [Set.mem_iUnion]
    rfl]
  refine isOpen_iUnion fun i => isOpen_iUnion fun p => ?_
  by_cases hp : |((p : Sec07CylModel).2)| = L i - d
  · simpa [hp] using
      (isOpen_lt (continuous_collarDist (S := S) (K := K) z G lam L F i p) continuous_const)
  · simp [hp]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- A material collar satisfying `CollarContains` exists for every admissible chart family:
take the union of the open `5`-neighbourhoods of the inner images and the open
`(W+5)`-neighbourhoods of the level `|x| = L-d`.  This discharges the purely topological
existence part of `lem:buffered-collar-jets`; only its analytic heat-jet bounds remain. -/
theorem exists_collarContains {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (d W : ℝ) (hW : 0 < W) :
    ∃ Ω : Set M, CollarContains (S := S) (K := K) z G lam L F Ω d W := by
  refine ⟨bufferedCollarCandidate (S := S) (K := K) z G lam L F d W, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_innerCollar (S := S) (K := K) z G lam L F d).union
      (isOpen_ambientCollar (S := S) (K := K) z G lam L F d W)
  · intro i p hp
    exact Or.inl ⟨i, p, hp, by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by norm_num)⟩
  · intro i y hy
    obtain ⟨p, hp, hdist⟩ := hy
    refine Or.inr ⟨i, p, hp, lt_of_le_of_lt hdist ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < W + 5)).mpr (by linarith)
  · intro y hy
    rcases hy with hy | hy
    · obtain ⟨i, p, hp, hdist⟩ := hy
      exact Or.inl ⟨i, p, hp, le_of_lt hdist⟩
    · obtain ⟨i, p, hp, hdist⟩ := hy
      exact Or.inr ⟨i, p, hp, le_of_lt hdist⟩


/-- The analytic content of `lem:buffered-collar-jets` on a fixed material collar `Ω`: the
uniform bounded-geometry, metric-comparison, heat-jet, polynomial-potential and weighted-defect
bounds of `paper/generic-type-i.tex:2935--3019`.  The collar itself is constructed in
`exists_collarContains`; this predicate is the remaining quantitative input. -/
def BufferedCollarAnalyticBounds
    (z : TerminalKernel S K) (lam L : ℕ → ℝ)
    (hfs : ∀ (i : ℕ) (τ : ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞
      (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ)))
    (hfs0 : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i)))
    (σ : ℝ) (Ω : Set M) : Prop :=
  ∃ (h0 C A : ℝ) (Cmix : ℕ → ℕ → ℝ)
    (Ccurv Cmet Cw Aw Cpot Apot : ℕ → ℝ),
    0 < h0 ∧ 1 ≤ C ∧ 0 ≤ A ∧
    (∀ m : ℕ, 0 ≤ Ccurv m ∧ 0 ≤ Cmet m ∧ 0 ≤ Cw m ∧ 0 ≤ Aw m ∧
      0 ≤ Cpot m ∧ 0 ≤ Apot m) ∧
    (∀ a b : ℕ, 0 ≤ Cmix a b) ∧
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
    let g₁ := rescaledSliceMetric (S := S) (T := T) (lam i)
    let f₁ := rescaledSlicePotential (S := S) (K := K) z (lam i)
    let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
    BoundedGeometryOnWith (I := I) (M := M) Ccurv g₁ g₁ Ω (1 / C) C ∧
    (∀ τ : ℝ, |τ - 1| ≤ 2 * h0 →
      MetricUniformEquivalentOn (I := I) (M := M) Ω g₁
        (rescaledMetricAt (S := S) (T := T) (lam i) τ) C ∧
      MetricDerivBoundsOnWith (I := I) (M := M) Cmet g₁
        (rescaledMetricAt (S := S) (T := T) (lam i) τ) Ω) ∧
    HeatJetsBoundedFull (I := I) (N := M)
      (fun τ : ℝ => rescaledMetricAt (S := S) (T := T) (lam i) τ)
      (fun τ y => rescaledKernelDensity (S := S) (K := K) z (lam i) τ y)
      (fun τ y => defectTensor (I := I) (M := M)
        (rescaledMetricAt (S := S) (T := T) (lam i) τ)
        (rescaledSlicePotential (S := S) (K := K) z (lam i * τ)) y) Ω Cmix C h0 ∧
    (∀ τ : ℝ, |τ - 1| ≤ h0 → ∀ m : ℕ, ∀ y ∈ Ω,
        scalarJetNormAt (I := I) (N := M)
          (rescaledMetricAt (S := S) (T := T) (lam i) τ)
          (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))
          (hfs i τ) m y ≤
          Cpot m * (1 + L i) ^ Apot m ∧
        defectJetNorm (I := I) (M := M)
          (rescaledMetricAt (S := S) (T := T) (lam i) τ)
          (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))
          (hfs i τ) m y ≤
          Cpot m * (1 + L i) ^ Apot m) ∧
    (∀ y ∈ Ω,
      |f₁ y| + Real.sqrt (normGradSqFun (I := I) (M := M) g₁ f₁ y) ≤
        C * (1 + L i) ^ 2) ∧
    ((∀ i : ℕ, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
      (∀ k : ℕ,
        weightedDefectL2OnSet (I := I) (M := M) g₁ f₁ (hfs0 i) Ω k
          (z.measureVal (T - lam i) : Measure M) ≤
        Cw k * (1 + L i) ^ Aw k *
          Real.exp (-(1 - σ / 100) * E ^ 2 / 8)))

/-- `lem:buffered-collar-jets` from the analytic bounds on an arbitrary material collar.
The collar's existence is proved in `exists_collarContains`; this theorem isolates the
remaining quantitative input `BufferedCollarAnalyticBounds`, uniformly over the collar. -/
theorem lemBufferedCollarJetsStatement_of_analyticBounds
    (h : ∀ (d W σ : ℝ) (j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 → 5 ≤ j →
      ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ) (L : ℕ → ℝ),
        IsClosedRicciFlowHeatKernel (S := S) (K := K) →
        HasSmoothDensity (S := S) (K := K) z →
        (∀ i, 0 < lam i ∧ lam i < T) →
        Tendsto lam atTop (𝓝 0) →
        HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
        (hfs : ∀ (i : ℕ) (τ : ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞
          (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))) →
        (hfs0 : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
          (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
        Tendsto L atTop atTop →
        (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
        ∀ (Ω : Set M), CollarContains (S := S) (K := K) z G lam L F Ω d W →
          BufferedCollarAnalyticBounds (S := S) (K := K) z lam L hfs hfs0 σ Ω) :
    LemBufferedCollarJetsStatement (S := S) (K := K) := by
  intro d W σ j hd hW hσ hσ10 hj z G lam L hker hdens hlam hlam0 htan hfs hfs0 hLtend F
  obtain ⟨Ω, hΩ⟩ := exists_collarContains (S := S) (K := K) z G lam L F d W hW
  exact ⟨Ω, hΩ,
    h d W σ j hd hW hσ hσ10 hj z G lam L hker hdens hlam hlam0 htan hfs hfs0 hLtend F Ω hΩ⟩


/-- The defect bound of `prop:fixed-collar-extension` in family form: one nonnegative
constant `Cm m` for every jet order, instead of a separate existential for each `m`.  This is
the form in which the Gaussian collar estimate is consumed. -/
def FixedCollarDefectFamily {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i)))
    (d W κ : ℝ) : Prop :=
  ∃ Cm : ℕ → ℝ, (∀ m : ℕ, 0 ≤ Cm m) ∧ ∀ i : ℕ, ∀ m : ℕ,
    (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m
        ((F i).F p) ≤
          Cm m * Real.exp (-κ * (L i) ^ 2)) ∧
    (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
        (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m y ≤
          Cm m * Real.exp (-κ * (L i) ^ 2))

omit [IsManifold I 1 M] in
/-- The per-order existential defect bound of `prop:fixed-collar-extension` is equivalent to
the single-family form `FixedCollarDefectFamily`. -/
theorem fixedCollarDefect_iff_family {j : ℕ}
    (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i)))
    (d W κ : ℝ) :
    (∀ (m : ℕ), ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ i : ℕ,
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m
          ((F i).F p) ≤
            Cm * Real.exp (-κ * (L i) ^ 2)) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m y ≤
            Cm * Real.exp (-κ * (L i) ^ 2))) ↔
      FixedCollarDefectFamily (S := S) (K := K) z G lam L F hfs d W κ := by
  constructor
  · intro h
    choose Cm hCm using h
    exact ⟨Cm, fun m => (hCm m).1, fun i m => (hCm m).2 i⟩
  · rintro ⟨Cm, hnonneg, hbound⟩ m
    exact ⟨Cm m, hnonneg m, fun i => hbound i m⟩

/-! ## Instant radius: explicit target-strength wrapper (non-result) -/

/-- **Explicit non-result.**  This is the existing conditional reduction
`propInstantRadiusStatement_of_dissipationLowerBound` (`EntropyRadius.lean:905`) under a new
name.  Its hypothesis `hLow` is `Sec07DissipationLowerBound`, whose bound contains
`chartRadius`; it is therefore target-strength and not an independent geometric lower bound.
The theorem is recorded only to make the reuse explicit and is not a proof of
`prop:instant-radius` from the Section 7 geometry. -/
theorem propInstantRadiusStatement_of_targetStrengthLowerBound
    (hLow : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Sec07DissipationLowerBound
        (fun i => solitonDefect (S := S) (K := K) z (Real.log (1 / lam i)))
        (fun i => chartRadius (S := S) (K := K) (T := T) G z (lam i) j))
    (hA : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{uC}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Tendsto (fun i =>
        chartRadius (S := S) (K := K) (T := T) G z (lam i) j) atTop atTop) :
    PropInstantRadiusStatement (S := S) (K := K) :=
  propInstantRadiusStatement_of_dissipationLowerBound (S := S) (K := K) hLow hA

end GenericTypeI
