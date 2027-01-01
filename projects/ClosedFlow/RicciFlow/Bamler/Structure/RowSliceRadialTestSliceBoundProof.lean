/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadialTestLevelTwoProof
import RicciFlow.Bamler.Structure.RowSliceRadialDefectsAveragedProof
import RicciFlow.Bamler.Entropy.KernelPotentialGreen
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

/-! # The slice bound of the tested radial integral

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`,
lines 5838–5856, with `eq_q_infty_idenitities` (line 5751).

We prove `RowSliceRadialTestSliceBoundStatement`. The profile `ψ_a` is the primitive
`ψ_a x = ∫₀ˣ (a + σ_a)⁻¹` of the slope `ψ_a' = (a + σ_a)⁻¹`, with
`ψ_a'' = -(σ_a / √(x² + a²)) / (a + σ_a)²`. The kernel Green identity
`∫ Δ u dν = ∫ ⟨∇f, ∇u⟩ dν` (`integral_laplacian_eq_integral_gradient_kernelPotential`) for
`u = ψ_a ∘ q`, the chain rule, and `0 < ψ_a' ≤ a⁻¹`, `|ψ_a''| ≤ a⁻²` give the bound.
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
def radialTestSlope (a x : ℝ) : ℝ := (a + radialTestShift a x)⁻¹

/-- The curvature `ψ_a'' = -(σ_a / √(x² + a²)) / (a + σ_a)²` of the radial test profile. -/
def radialTestCurv (a x : ℝ) : ℝ :=
  -(radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2)) / (a + radialTestShift a x) ^ 2

/-- The radial test profile `ψ_a x = ∫₀ˣ ψ_a'`. -/
def radialTestProfile (a x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, radialTestSlope a s

section Real
variable {a : ℝ}

theorem radialTest_sqrt_facts (ha : 0 < a) (x : ℝ) :
    0 < Real.sqrt (x ^ 2 + a ^ 2) ∧ x < Real.sqrt (x ^ 2 + a ^ 2) ∧
      -x < Real.sqrt (x ^ 2 + a ^ 2) := by
  set w := Real.sqrt (x ^ 2 + a ^ 2)
  have hw2 : w ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwa : a ≤ w := by nlinarith [sq_nonneg x]
  refine ⟨ha.trans_le hwa, ?_, ?_⟩
  · nlinarith [sq_nonneg (w - x), sq_nonneg (w + x)]
  · nlinarith [sq_nonneg (w - x), sq_nonneg (w + x)]

theorem radialTestShift_pos (ha : 0 < a) (x : ℝ) : 0 < radialTestShift a x := by
  obtain ⟨-, -, h⟩ := radialTest_sqrt_facts ha x
  unfold radialTestShift
  linarith

theorem radialTestShift_le_sqrt (ha : 0 < a) (x : ℝ) :
    radialTestShift a x ≤ Real.sqrt (x ^ 2 + a ^ 2) := by
  obtain ⟨-, h, -⟩ := radialTest_sqrt_facts ha x
  unfold radialTestShift
  linarith

theorem radialTest_denom_pos (ha : 0 < a) (x : ℝ) : 0 < a + radialTestShift a x := by
  linarith [radialTestShift_pos ha x]

theorem radialTestShift_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestShift a)
      (radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2)) x := by
  obtain ⟨hw, -, -⟩ := radialTest_sqrt_facts ha x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
  have h2 := h1.sqrt (Real.sqrt_pos.mp hw).ne'
  have h3 : HasDerivAt (fun y : ℝ => (y + Real.sqrt (y ^ 2 + a ^ 2)) / 2)
      ((1 + 2 * x / (2 * Real.sqrt (x ^ 2 + a ^ 2))) / 2) x :=
    ((hasDerivAt_id' x).add h2).div_const 2
  refine h3.congr_deriv ?_
  unfold radialTestShift
  field_simp
  ring

theorem radialTestShift_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestShift a) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt (y ^ 2 + a ^ 2)) :=
    (contDiff_id.pow 2 |>.add contDiff_const).sqrt
      (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ha 2)).ne')
  exact (contDiff_id.add h).div_const 2

theorem radialTestSlope_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestSlope a) (radialTestCurv a x) x := by
  have h := ((radialTestShift_hasDerivAt ha x).const_add a).inv
    (radialTest_denom_pos ha x).ne'
  exact h

theorem radialTestSlope_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestSlope a) :=
  (contDiff_const.add (radialTestShift_contDiff ha)).inv (fun y => (radialTest_denom_pos ha y).ne')

theorem radialTestSlope_continuous (ha : 0 < a) : Continuous (radialTestSlope a) :=
  (radialTestSlope_contDiff ha).continuous

theorem radialTestCurv_continuous (ha : 0 < a) : Continuous (radialTestCurv a) := by
  have hs := (radialTestShift_contDiff ha).continuous
  have hw : Continuous (fun y : ℝ => Real.sqrt (y ^ 2 + a ^ 2)) := by fun_prop
  unfold radialTestCurv
  refine ((hs.div hw fun y => (radialTest_sqrt_facts ha y).1.ne').neg).div
    ((continuous_const.add hs).pow 2) fun y => ?_
  exact (pow_pos (radialTest_denom_pos ha y) 2).ne'

theorem radialTestProfile_hasDerivAt (ha : 0 < a) (x : ℝ) :
    HasDerivAt (radialTestProfile a) (radialTestSlope a x) x :=
  ((radialTestSlope_continuous ha).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem radialTestProfile_deriv (ha : 0 < a) : deriv (radialTestProfile a) = radialTestSlope a :=
  funext fun x => (radialTestProfile_hasDerivAt ha x).deriv

theorem radialTestProfile_differentiable (ha : 0 < a) : Differentiable ℝ (radialTestProfile a) :=
  fun x => (radialTestProfile_hasDerivAt ha x).differentiableAt

theorem radialTestProfile_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (radialTestProfile a) :=
  contDiff_infty_iff_deriv.2 ⟨radialTestProfile_differentiable ha, by
    rw [radialTestProfile_deriv ha]; exact radialTestSlope_contDiff ha⟩

theorem radialTestSlope_pos (ha : 0 < a) (x : ℝ) : 0 < radialTestSlope a x :=
  inv_pos.mpr (radialTest_denom_pos ha x)

theorem radialTestSlope_le (ha : 0 < a) (x : ℝ) : radialTestSlope a x ≤ a⁻¹ :=
  inv_anti₀ ha (by linarith [radialTestShift_pos ha x])

theorem abs_radialTestCurv_le (ha : 0 < a) (x : ℝ) : |radialTestCurv a x| ≤ a⁻¹ ^ 2 := by
  have hD := radialTest_denom_pos ha x
  obtain ⟨hw, -, -⟩ := radialTest_sqrt_facts ha x
  have hσ := radialTestShift_pos ha x
  have hσw := radialTestShift_le_sqrt ha x
  have hq : radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2) ≤ 1 := (div_le_one hw).mpr hσw
  have hq0 : 0 ≤ radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2) := by positivity
  unfold radialTestCurv
  rw [abs_div, abs_neg, abs_of_nonneg hq0, abs_of_pos (pow_pos hD 2), inv_pow,
    div_le_iff₀ (pow_pos hD 2)]
  have hsq : a ^ 2 ≤ (a + radialTestShift a x) ^ 2 := by nlinarith
  calc radialTestShift a x / Real.sqrt (x ^ 2 + a ^ 2) ≤ 1 := hq
    _ ≤ (a ^ 2)⁻¹ * (a + radialTestShift a x) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact hsq

theorem radialTestGenerator_eq (a τ x : ℝ) :
    radialTestGenerator a τ x =
      4 * x * radialTestCurv a x + (4 - x / τ) * radialTestSlope a x := by
  unfold radialTestGenerator radialTestCurv radialTestSlope
  ring

end Real

/-! ## The generic slice bound -/

section Generic
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- On a closed manifold with a finite measure satisfying the Green identity for `ψ_a ∘ q`
with drift `∇f`, the tested integral is bounded by the two `L¹` defects. -/
theorem integral_radialTestGenerator_le (g : SmoothRiemannianMetric I M) (ν : Measure M)
    [IsFiniteMeasure ν] {q f : M → ℝ} (hq : ContMDiff I 𝓘(ℝ) ∞ q)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : ℝ} (ha : 0 < a) (τ : ℝ)
    (hgreen : ∫ x, laplacian (LeviCivita g) g (fun y => radialTestProfile a (q y)) x ∂ν =
      ∫ x, g.inner x (gradientFun g f x)
        (gradientFun g (fun y => radialTestProfile a (q y)) x) ∂ν) :
    Integrable (fun x => radialTestGenerator a τ (q x)) ν ∧
    ∫ x, radialTestGenerator a τ (q x) ∂ν ≤
      a⁻¹ * ∫ x, |laplacian (LeviCivita g) g q x -
          g.inner x (gradientFun g f x) (gradientFun g q x) - 4 + q x / τ| ∂ν +
        a⁻¹ ^ 2 * ∫ x, |normGradSqFun g q x - 4 * q x| ∂ν := by
  set u : M → ℝ := fun y => radialTestProfile a (q y) with hudef
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := (radialTestProfile_contDiff ha).comp_contMDiff hq
  have hLq := (contMDiff_laplacian_leviCivita g hq).continuous
  have hLu := (contMDiff_laplacian_leviCivita g hu).continuous
  have hP : Continuous fun x => g.inner x (gradientFun g f x) (gradientFun g q x) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hf hq
  have hPu : Continuous fun x => g.inner x (gradientFun g f x) (gradientFun g u x) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hf hu
  have hN : Continuous fun x => normGradSqFun g q x :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hq hq
  have hs := (radialTestSlope_continuous ha).comp hq.continuous
  have hc := (radialTestCurv_continuous ha).comp hq.continuous
  have hint {F : M → ℝ} (hF : Continuous F) : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgen : (fun x => radialTestGenerator a τ (q x)) = fun x =>
      4 * q x * radialTestCurv a (q x) + (4 - q x / τ) * radialTestSlope a (q x) :=
    funext fun x => radialTestGenerator_eq a τ (q x)
  have hLcont : Continuous fun x => radialTestGenerator a τ (q x) := by
    rw [hgen]
    exact ((continuous_const.mul hq.continuous).mul hc).add
      ((continuous_const.sub (hq.continuous.div_const τ)).mul hs)
  refine ⟨hint hLcont, ?_⟩
  have hlap (x : M) : laplacian (LeviCivita g) g u x =
      radialTestSlope a (q x) * laplacian (LeviCivita g) g q x +
        radialTestCurv a (q x) * normGradSqFun g q x := by
    have h := laplacian_comp (LeviCivita g) g (φ := radialTestProfile a) (f := q) (x := x)
      (radialTestProfile_differentiable ha)
      (by rw [radialTestProfile_deriv ha]
          exact (radialTestSlope_hasDerivAt ha (q x)).differentiableAt)
      (fun y => hq.mdifferentiableAt (by simp))
      ((gradientFun_smooth g hq).mdifferentiable (by simp) x)
    rw [h, radialTestProfile_deriv ha, (radialTestSlope_hasDerivAt ha (q x)).deriv]
    rfl
  have hgu (x : M) : g.inner x (gradientFun g f x) (gradientFun g u x) =
      radialTestSlope a (q x) * g.inner x (gradientFun g f x) (gradientFun g q x) := by
    rw [hudef, gradientFun_comp g (radialTestProfile_differentiable ha (q x))
      (hq.mdifferentiableAt (by simp)), radialTestProfile_deriv ha]
    simp only [map_smul, smul_eq_mul]
  set Dint : M → ℝ := fun x => |laplacian (LeviCivita g) g q x -
      g.inner x (gradientFun g f x) (gradientFun g q x) - 4 + q x / τ| with hDint
  set Gint : M → ℝ := fun x => |normGradSqFun g q x - 4 * q x| with hGint
  have hpt (x : M) : radialTestGenerator a τ (q x) -
      (laplacian (LeviCivita g) g u x -
        g.inner x (gradientFun g f x) (gradientFun g u x)) ≤
      a⁻¹ * Dint x + a⁻¹ ^ 2 * Gint x := by
    rw [radialTestGenerator_eq, hlap, hgu]
    set Q := q x
    set Lq := laplacian (LeviCivita g) g q x
    set P := g.inner x (gradientFun g f x) (gradientFun g q x)
    set N := normGradSqFun g q x
    have he : 4 * Q * radialTestCurv a Q + (4 - Q / τ) * radialTestSlope a Q -
        (radialTestSlope a Q * Lq + radialTestCurv a Q * N - radialTestSlope a Q * P) =
        radialTestSlope a Q * (-(Lq - P - 4 + Q / τ)) +
          radialTestCurv a Q * (-(N - 4 * Q)) := by ring
    rw [he]
    have h1 : radialTestSlope a Q * (-(Lq - P - 4 + Q / τ)) ≤ a⁻¹ * Dint x := by
      calc _ ≤ |radialTestSlope a Q * (-(Lq - P - 4 + Q / τ))| := le_abs_self _
        _ = |radialTestSlope a Q| * |Lq - P - 4 + Q / τ| := by rw [abs_mul, abs_neg]
        _ ≤ a⁻¹ * Dint x := by
          rw [abs_of_pos (radialTestSlope_pos ha Q)]
          exact mul_le_mul_of_nonneg_right (radialTestSlope_le ha Q) (abs_nonneg _)
    have h2 : radialTestCurv a Q * (-(N - 4 * Q)) ≤ a⁻¹ ^ 2 * Gint x := by
      calc _ ≤ |radialTestCurv a Q * (-(N - 4 * Q))| := le_abs_self _
        _ = |radialTestCurv a Q| * |N - 4 * Q| := by rw [abs_mul, abs_neg]
        _ ≤ a⁻¹ ^ 2 * Gint x :=
          mul_le_mul_of_nonneg_right (abs_radialTestCurv_le ha Q) (abs_nonneg _)
    linarith
  have hDc : Continuous Dint :=
    (((hLq.sub hP).sub continuous_const).add (hq.continuous.div_const τ)).abs
  have hGc : Continuous Gint := (hN.sub (continuous_const.mul hq.continuous)).abs
  have hR : Integrable (fun x => radialTestGenerator a τ (q x) -
      (laplacian (LeviCivita g) g u x -
        g.inner x (gradientFun g f x) (gradientFun g u x))) ν := hint (hLcont.sub (hLu.sub hPu))
  have hS : Integrable (fun x => laplacian (LeviCivita g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x)) ν := hint (hLu.sub hPu)
  have hDi : Integrable (fun x => a⁻¹ * Dint x) ν := hint (continuous_const.mul hDc)
  have hGi : Integrable (fun x => a⁻¹ ^ 2 * Gint x) ν := hint (continuous_const.mul hGc)
  have hsplit : ∫ x, radialTestGenerator a τ (q x) ∂ν =
      (∫ x, (radialTestGenerator a τ (q x) -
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

/-- **The slice bound of the tested radial integral** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, lines 5838–5856, with `eq_q_infty_idenitities`, line 5751). -/
theorem rowSliceRadialTestSliceBound : RowSliceRadialTestSliceBoundStatement.{u} E := by
  intro _hdim A X δ y hrows t hage a ha i
  have hti : t i ∈ Icc ((X i).time - 2) ((X i).time - 1) := by
    obtain ⟨h1, h2⟩ := hage i
    constructor <;> linarith
  have hks : (X i).kernelStart ≤ t i := (hrows.ageBand_subset_kernel i hti).1
  have hsT : t i < (X i).time := (hrows.ageBand_subset_kernel i hti).2
  have hprob := hrows.ageBand_prob i hti
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) (t i)) :=
    contMDiffOn_univ.mp ((hrows.ageBand_potential i).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hti, mem_univ _⟩))
  have hf := kernelPotential_contMDiff (X i).isKernel hks hsT le_rfl (X i).data.basepoint
  have hu := (radialTestProfile_contDiff ha).comp_contMDiff hq
  have hgreen := integral_laplacian_eq_integral_gradient_kernelPotential (X i).isKernel hks hsT
    le_rfl (X i).data.basepoint hu
  unfold rowSliceDriftDefect rowSliceGradientDefect
  exact integral_radialTestGenerator_le _ _ hq hf ha _ hgreen

end RicciFlow.Bamler.Structure
