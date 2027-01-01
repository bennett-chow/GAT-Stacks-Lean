/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenBand
import RicciFlow.Bamler.Entropy.KernelPotentialGreen
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

/-! # The slice bound and measurability of the tested radial integral in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`,
lines 5838–5856, with `eq_q_infty_idenitities` (line 5751) and the radial factor of dimension
`2(n - k)` (`Prop_construction_almost_radial`).

* `rowSliceRadialTestSliceBoundGen'` proves `RowSliceRadialTestSliceBoundStatementGen'`. The
  profile `ψ_a` is the primitive of the slope `ψ_a' = (a + σ_a)⁻¹`, with
  `ψ_a'' = -(σ_a / √(x² + a²)) / (a + σ_a)²`, so that
  `L_τ ψ_a(x) = 4x ψ_a''(x) + (m - x/τ) ψ_a'(x)` with `m = 2(n - k)`. The kernel Green identity
  `∫ Δ u dν = ∫ ⟨∇f, ∇u⟩ dν` for `u = ψ_a ∘ q`, the chain rule, and `0 < ψ_a' ≤ a⁻¹`,
  `|ψ_a''| ≤ a⁻²` give `∫ L_τ ψ_a(q) dν ≤ a⁻¹ D + a⁻² G` for every `m`.
* `rowSliceRadialTestMeasurableGen'` proves `RowSliceRadialTestMeasurableLevelTwoStatementGen'`:
  the tested integrand is jointly continuous on the age band, so the moving conjugate integral
  is continuous there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The real profile -/

/-- The slope `ψ_a' = (a + σ_a)⁻¹` of the radial test profile. -/
def radialTestSlopeGn (a x : ℝ) : ℝ := (a + radialTestShiftGen a x)⁻¹

/-- The curvature `ψ_a'' = -(σ_a / √(x² + a²)) / (a + σ_a)²` of the radial test profile. -/
def radialTestCurvGn (a x : ℝ) : ℝ :=
  -(radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2)) / (a + radialTestShiftGen a x) ^ 2

/-- The radial test profile `ψ_a x = ∫₀ˣ ψ_a'`. -/
def radialTestProfileGn (a x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, radialTestSlopeGn a s

section Real
variable {a : ℝ}

theorem radialTest_sqrt_factsGn (ha : 0 < a) (x : ℝ) :
    0 < Real.sqrt (x ^ 2 + a ^ 2) ∧ x < Real.sqrt (x ^ 2 + a ^ 2) ∧
      -x < Real.sqrt (x ^ 2 + a ^ 2) := by
  set w := Real.sqrt (x ^ 2 + a ^ 2)
  have hw2 : w ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwa : a ≤ w := by nlinarith [sq_nonneg x]
  refine ⟨ha.trans_le hwa, ?_, ?_⟩
  · nlinarith [sq_nonneg (w - x), sq_nonneg (w + x)]
  · nlinarith [sq_nonneg (w - x), sq_nonneg (w + x)]

theorem radialTestShiftGen_pos (ha : 0 < a) (x : ℝ) : 0 < radialTestShiftGen a x := by
  obtain ⟨-, -, h⟩ := radialTest_sqrt_factsGn ha x
  unfold radialTestShiftGen
  linarith

theorem radialTestShiftGen_le_sqrt (ha : 0 < a) (x : ℝ) :
    radialTestShiftGen a x ≤ Real.sqrt (x ^ 2 + a ^ 2) := by
  obtain ⟨-, h, -⟩ := radialTest_sqrt_factsGn ha x
  unfold radialTestShiftGen
  linarith

theorem radialTest_denom_posGn (ha : 0 < a) (x : ℝ) : 0 < a + radialTestShiftGen a x := by
  linarith [radialTestShiftGen_pos ha x]

theorem radialTestShiftGen_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestShiftGen a)
      (radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2)) x := by
  obtain ⟨hw, -, -⟩ := radialTest_sqrt_factsGn ha x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
  have h2 := h1.sqrt (Real.sqrt_pos.mp hw).ne'
  have h3 : HasDerivAt (fun y : ℝ => (y + Real.sqrt (y ^ 2 + a ^ 2)) / 2)
      ((1 + 2 * x / (2 * Real.sqrt (x ^ 2 + a ^ 2))) / 2) x :=
    ((hasDerivAt_id' x).add h2).div_const 2
  refine h3.congr_deriv ?_
  unfold radialTestShiftGen
  field_simp
  ring

theorem radialTestShiftGen_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestShiftGen a) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt (y ^ 2 + a ^ 2)) :=
    (contDiff_id.pow 2 |>.add contDiff_const).sqrt
      (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ha 2)).ne')
  exact (contDiff_id.add h).div_const 2

theorem radialTestSlopeGn_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestSlopeGn a) (radialTestCurvGn a x) x :=
  ((radialTestShiftGen_hasDerivAt ha x).const_add a).inv (radialTest_denom_posGn ha x).ne'

theorem radialTestSlopeGn_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestSlopeGn a) :=
  (contDiff_const.add (radialTestShiftGen_contDiff ha)).inv
    (fun y => (radialTest_denom_posGn ha y).ne')

theorem radialTestSlopeGn_continuous (ha : 0 < a) : Continuous (radialTestSlopeGn a) :=
  (radialTestSlopeGn_contDiff ha).continuous

theorem radialTestCurvGn_continuous (ha : 0 < a) : Continuous (radialTestCurvGn a) := by
  have hs := (radialTestShiftGen_contDiff ha).continuous
  have hw : Continuous (fun y : ℝ => Real.sqrt (y ^ 2 + a ^ 2)) := by fun_prop
  unfold radialTestCurvGn
  refine ((hs.div hw fun y => (radialTest_sqrt_factsGn ha y).1.ne').neg).div
    ((continuous_const.add hs).pow 2) fun y => ?_
  exact (pow_pos (radialTest_denom_posGn ha y) 2).ne'

theorem radialTestProfileGn_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestProfileGn a) (radialTestSlopeGn a x) x :=
  ((radialTestSlopeGn_continuous ha).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem radialTestProfileGn_deriv (ha : 0 < a) :
    deriv (radialTestProfileGn a) = radialTestSlopeGn a :=
  funext fun x => (radialTestProfileGn_hasDerivAt ha x).deriv

theorem radialTestProfileGn_differentiable (ha : 0 < a) :
    Differentiable ℝ (radialTestProfileGn a) :=
  fun x => (radialTestProfileGn_hasDerivAt ha x).differentiableAt

theorem radialTestProfileGn_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestProfileGn a) :=
  contDiff_infty_iff_deriv.2 ⟨radialTestProfileGn_differentiable ha, by
    rw [radialTestProfileGn_deriv ha]; exact radialTestSlopeGn_contDiff ha⟩

theorem radialTestSlopeGn_pos (ha : 0 < a) (x : ℝ) : 0 < radialTestSlopeGn a x :=
  inv_pos.mpr (radialTest_denom_posGn ha x)

theorem radialTestSlopeGn_le (ha : 0 < a) (x : ℝ) : radialTestSlopeGn a x ≤ a⁻¹ :=
  inv_anti₀ ha (by linarith [radialTestShiftGen_pos ha x])

theorem abs_radialTestCurvGn_le (ha : 0 < a) (x : ℝ) : |radialTestCurvGn a x| ≤ a⁻¹ ^ 2 := by
  have hD := radialTest_denom_posGn ha x
  obtain ⟨hw, -, -⟩ := radialTest_sqrt_factsGn ha x
  have hσ := radialTestShiftGen_pos ha x
  have hσw := radialTestShiftGen_le_sqrt ha x
  have hq : radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2) ≤ 1 := (div_le_one hw).mpr hσw
  have hq0 : 0 ≤ radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2) := by positivity
  unfold radialTestCurvGn
  rw [abs_div, abs_neg, abs_of_nonneg hq0, abs_of_pos (pow_pos hD 2), inv_pow,
    div_le_iff₀ (pow_pos hD 2)]
  have hsq : a ^ 2 ≤ (a + radialTestShiftGen a x) ^ 2 := by nlinarith
  calc radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2) ≤ 1 := hq
    _ ≤ (a ^ 2)⁻¹ * (a + radialTestShiftGen a x) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact hsq

theorem radialTestGeneratorGen_eq_slope (m a τ x : ℝ) :
    radialTestGeneratorGen m a τ x =
      4 * x * radialTestCurvGn a x + (m - x / τ) * radialTestSlopeGn a x := by
  unfold radialTestGeneratorGen radialTestCurvGn radialTestSlopeGn
  ring

/-- The radial generator `(τ, x) ↦ L_τ ψ_a(x)` is jointly continuous off `τ = 0`. -/
theorem radialTestGeneratorGen_continuousOn (m : ℝ) (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => radialTestGeneratorGen m a p.1 p.2) {p | p.1 ≠ 0} := by
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      4 * p.2 * radialTestCurvGn a p.2 + (m - p.2 / p.1) * radialTestSlopeGn a p.2)
      {p | p.1 ≠ 0} := by
    refine ContinuousOn.add (Continuous.continuousOn (by
      have := radialTestCurvGn_continuous ha
      fun_prop)) (ContinuousOn.mul ?_ (Continuous.continuousOn (by
      have := radialTestSlopeGn_continuous ha
      fun_prop)))
    exact continuousOn_const.sub (continuousOn_snd.div continuousOn_fst fun p hp => hp)
  refine hc.congr fun p _ => ?_
  exact radialTestGeneratorGen_eq_slope m a p.1 p.2

end Real

/-! ## The generic slice bound -/

section Generic
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- On a closed manifold with a finite measure satisfying the Green identity for `ψ_a ∘ q`
with drift `∇f`, the tested integral of radial dimension `m` is bounded by the two `L¹`
defects. -/
theorem integral_radialTestGeneratorGen_le (g : SmoothRiemannianMetric I M) (ν : Measure M)
    [IsFiniteMeasure ν] {q f : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (m : ℝ) {a : ℝ} (ha : 0 < a) (τ : ℝ)
    (hgreen : ∫ x, laplacian (LeviCivita g) g (fun y => radialTestProfileGn a (q y)) x ∂ν =
      ∫ x, g.inner x (gradientFun g f x)
        (gradientFun g (fun y => radialTestProfileGn a (q y)) x) ∂ν) :
    Integrable (fun x => radialTestGeneratorGen m a τ (q x)) ν ∧
    ∫ x, radialTestGeneratorGen m a τ (q x) ∂ν ≤
      a⁻¹ * ∫ x, |laplacian (LeviCivita g) g q x -
          g.inner x (gradientFun g f x) (gradientFun g q x) - m + q x / τ| ∂ν +
        a⁻¹ ^ 2 * ∫ x, |normGradSqFun g q x - 4 * q x| ∂ν := by
  set u : M → ℝ := fun y => radialTestProfileGn a (q y) with hudef
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := (radialTestProfileGn_contDiff ha).comp_contMDiff hq
  have hLq := (contMDiff_laplacian_leviCivita g hq).continuous
  have hLu := (contMDiff_laplacian_leviCivita g hu).continuous
  have hP : Continuous fun x => g.inner x (gradientFun g f x) (gradientFun g q x) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hf hq
  have hPu : Continuous fun x => g.inner x (gradientFun g f x) (gradientFun g u x) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hf hu
  have hN : Continuous fun x => normGradSqFun g q x :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hq hq
  have hs := (radialTestSlopeGn_continuous ha).comp hq.continuous
  have hc := (radialTestCurvGn_continuous ha).comp hq.continuous
  have hint {F : M → ℝ} (hF : Continuous F) : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgen : (fun x => radialTestGeneratorGen m a τ (q x)) = fun x =>
      4 * q x * radialTestCurvGn a (q x) + (m - q x / τ) * radialTestSlopeGn a (q x) :=
    funext fun x => radialTestGeneratorGen_eq_slope m a τ (q x)
  have hLcont : Continuous fun x => radialTestGeneratorGen m a τ (q x) := by
    rw [hgen]
    exact ((continuous_const.mul hq.continuous).mul hc).add
      ((continuous_const.sub (hq.continuous.div_const τ)).mul hs)
  refine ⟨hint hLcont, ?_⟩
  have hlap (x : M) : laplacian (LeviCivita g) g u x =
      radialTestSlopeGn a (q x) * laplacian (LeviCivita g) g q x +
        radialTestCurvGn a (q x) * normGradSqFun g q x := by
    have h := laplacian_comp (LeviCivita g) g (φ := radialTestProfileGn a) (f := q) (x := x)
      (radialTestProfileGn_differentiable ha)
      (by rw [radialTestProfileGn_deriv ha]
          exact (radialTestSlopeGn_hasDerivAt ha (q x)).differentiableAt)
      (fun y => hq.mdifferentiableAt (by simp))
      ((gradientFun_smooth g hq).mdifferentiable (by simp) x)
    rw [h, radialTestProfileGn_deriv ha, (radialTestSlopeGn_hasDerivAt ha (q x)).deriv]
    rfl
  have hgu (x : M) : g.inner x (gradientFun g f x) (gradientFun g u x) =
      radialTestSlopeGn a (q x) * g.inner x (gradientFun g f x) (gradientFun g q x) := by
    rw [hudef, gradientFun_comp g (radialTestProfileGn_differentiable ha (q x))
      (hq.mdifferentiableAt (by simp)), radialTestProfileGn_deriv ha]
    simp only [map_smul, smul_eq_mul]
  set Dint : M → ℝ := fun x => |laplacian (LeviCivita g) g q x -
      g.inner x (gradientFun g f x) (gradientFun g q x) - m + q x / τ| with hDint
  set Gint : M → ℝ := fun x => |normGradSqFun g q x - 4 * q x| with hGint
  have hpt (x : M) : radialTestGeneratorGen m a τ (q x) -
      (laplacian (LeviCivita g) g u x -
        g.inner x (gradientFun g f x) (gradientFun g u x)) ≤
      a⁻¹ * Dint x + a⁻¹ ^ 2 * Gint x := by
    rw [radialTestGeneratorGen_eq_slope, hlap, hgu]
    set Q := q x
    set Lq := laplacian (LeviCivita g) g q x
    set P := g.inner x (gradientFun g f x) (gradientFun g q x)
    set N := normGradSqFun g q x
    have he : 4 * Q * radialTestCurvGn a Q + (m - Q / τ) * radialTestSlopeGn a Q -
        (radialTestSlopeGn a Q * Lq + radialTestCurvGn a Q * N - radialTestSlopeGn a Q * P) =
        radialTestSlopeGn a Q * (-(Lq - P - m + Q / τ)) +
          radialTestCurvGn a Q * (-(N - 4 * Q)) := by ring
    rw [he]
    have h1 : radialTestSlopeGn a Q * (-(Lq - P - m + Q / τ)) ≤ a⁻¹ * Dint x := by
      calc _ ≤ |radialTestSlopeGn a Q * (-(Lq - P - m + Q / τ))| := le_abs_self _
        _ = |radialTestSlopeGn a Q| * |Lq - P - m + Q / τ| := by rw [abs_mul, abs_neg]
        _ ≤ a⁻¹ * Dint x := by
          rw [abs_of_pos (radialTestSlopeGn_pos ha Q)]
          exact mul_le_mul_of_nonneg_right (radialTestSlopeGn_le ha Q) (abs_nonneg _)
    have h2 : radialTestCurvGn a Q * (-(N - 4 * Q)) ≤ a⁻¹ ^ 2 * Gint x := by
      calc _ ≤ |radialTestCurvGn a Q * (-(N - 4 * Q))| := le_abs_self _
        _ = |radialTestCurvGn a Q| * |N - 4 * Q| := by rw [abs_mul, abs_neg]
        _ ≤ a⁻¹ ^ 2 * Gint x :=
          mul_le_mul_of_nonneg_right (abs_radialTestCurvGn_le ha Q) (abs_nonneg _)
    linarith
  have hDc : Continuous Dint :=
    (((hLq.sub hP).sub continuous_const).add (hq.continuous.div_const τ)).abs
  have hGc : Continuous Gint := (hN.sub (continuous_const.mul hq.continuous)).abs
  have hR : Integrable (fun x => radialTestGeneratorGen m a τ (q x) -
      (laplacian (LeviCivita g) g u x -
        g.inner x (gradientFun g f x) (gradientFun g u x))) ν := hint (hLcont.sub (hLu.sub hPu))
  have hS : Integrable (fun x => laplacian (LeviCivita g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x)) ν := hint (hLu.sub hPu)
  have hDi : Integrable (fun x => a⁻¹ * Dint x) ν := hint (continuous_const.mul hDc)
  have hGi : Integrable (fun x => a⁻¹ ^ 2 * Gint x) ν := hint (continuous_const.mul hGc)
  have hsplit : ∫ x, radialTestGeneratorGen m a τ (q x) ∂ν =
      (∫ x, (radialTestGeneratorGen m a τ (q x) -
        (laplacian (LeviCivita g) g u x -
          g.inner x (gradientFun g f x) (gradientFun g u x))) ∂ν) +
      ((∫ x, laplacian (LeviCivita g) g u x ∂ν) -
        ∫ x, g.inner x (gradientFun g f x) (gradientFun g u x) ∂ν) := by
    rw [← integral_sub (hint hLu) (hint hPu), ← integral_add hR hS]
    congr 1
    funext x
    ring
  rw [hsplit, hgreen, sub_self, add_zero]
  calc _ ≤ ∫ x, (a⁻¹ * Dint x + a⁻¹ ^ 2 * Gint x) ∂ν :=
        integral_mono hR (hDi.add hGi) hpt
    _ = a⁻¹ * ∫ x, Dint x ∂ν + a⁻¹ ^ 2 * ∫ x, Gint x ∂ν := by
        rw [integral_add hDi hGi, integral_const_mul, integral_const_mul]

end Generic

/-! ## The rows -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The slice bound of the tested radial integral in dimension `n`** (Bamler III,
`RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`, lines 5838–5856, with
`eq_q_infty_idenitities`, line 5751). -/
theorem rowSliceRadialTestSliceBoundGen' {n k : ℕ} :
    RowSliceRadialTestSliceBoundStatementGen'.{u} E n k := by
  intro _hdim A X δ y hrows t hage a ha i
  have hti : t i ∈ Icc ((X i).time - 2) ((X i).time - 1) := by
    obtain ⟨h1, h2⟩ := hage i
    constructor <;> linarith
  have hks : (X i).kernelStart ≤ t i := (hrows.ageBand_subset_kernelGn i hti).1
  have hsT : t i < (X i).time := (hrows.ageBand_subset_kernelGn i hti).2
  have hprob := hrows.ageBand_probGn i hti
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) (t i)) :=
    contMDiff_slice_of_contMDiffOnGn (hrows.ageBand_potentialGn i) hti
  have hf := kernelPotential_contMDiff (X i).isKernel hks hsT le_rfl (X i).data.basepoint
  have hu := (radialTestProfileGn_contDiff ha).comp_contMDiff hq
  have hgreen := integral_laplacian_eq_integral_gradient_kernelPotential (X i).isKernel hks hsT
    le_rfl (X i).data.basepoint hu
  unfold rowSliceDriftDefectGen rowSliceGradientDefectGen
  exact integral_radialTestGeneratorGen_le _ _ hq hf _ ha _ hgreen

/-- **`RowSliceRadialTestMeasurableLevelTwoStatementGen'`**: the tested integrand is jointly
continuous on the age band, so the tested integral is continuous, hence a.e. strongly
measurable, on the band. -/
theorem rowSliceRadialTestMeasurableGen' {n k : ℕ} :
    RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E n k := by
  intro _ A X δ y hrows a ha i
  have hq := (hrows.ageBand_potentialGn i).continuousOn
  have hmap : ContinuousOn (fun z : ℝ × (X i).data.M => ((X i).time - z.1,
      Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)) z))
      (Icc ((X i).time - 2) ((X i).time - 1) ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).prodMk hq
  have hF := (radialTestGeneratorGen_continuousOn (radialDimGen n k) ha).comp hmap
    fun z hz => by
      have h := hz.1.2
      change (X i).time - z.1 ≠ 0
      linarith
  exact (hrows.ageBand_integrableOnGn i (fun t x => radialTestGeneratorGen (radialDimGen n k) a
    ((X i).time - t) (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
      (X i).data.basepoint (y i) t x)) hF).aestronglyMeasurable

end RicciFlow.Bamler.Structure
