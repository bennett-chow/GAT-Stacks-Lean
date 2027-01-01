import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SmoothRealCovectorSharp4
import DifferentialGeometry.Geometry.Hodge.Codifferential
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Pro gauge adapter to the pinned DG minus-divergence codifferential.
This is on the original smooth real covector carrier and ordinary scalar L2;
it does not define the completed Hodge complex or a Coulomb kernel. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SmoothRealCodifferential4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MetricComplexCotangent SmoothRealCovectorSharp4 Spin4 Spin4.VariationWeitzenbock4
open Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

private theorem sharp_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    sharpSection Q (α + β) = sharpSection Q α + sharpSection Q β := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x ((α + β) x)) X =
    g.inner x (metricCovectorSharp g x (α x) + metricCovectorSharp g x (β x)) X
  rw [metricCovectorSharp_inner, map_add, add_apply,
    metricCovectorSharp_inner, metricCovectorSharp_inner]
  rfl

private theorem sharp_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    sharpSection Q (r • α) = r • sharpSection Q α := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x ((r • α) x)) X =
    g.inner x (r • metricCovectorSharp g x (α x)) X
  rw [metricCovectorSharp_inner, map_smul, smul_apply, metricCovectorSharp_inner]
  rfl

/-- The actual smooth codifferential: the pinned DG negative divergence of
its genuine metric sharp. -/
def delta0 (α : SmoothRealOneForm (I := I) (M := M)) : M → ℝ :=
  codifferentialOfVectorField g (sharpSection Q α)

theorem delta0_eq_neg_divergence (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    delta0 Q α x = -divergenceG g (sharpSection Q α) x := rfl

variable [I.Boundaryless]

theorem delta0_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    delta0 Q (α + β) = delta0 Q α + delta0 Q β := by
  funext x
  unfold delta0
  rw [sharp_add, codifferentialOfVectorField_add]
  rfl

theorem delta0_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    delta0 Q (r • α) = r • delta0 Q α := by
  have hs : smoothSmul (fun _ : M => r) contMDiff_const (sharpSection Q α) =
      r • sharpSection Q α := by
    ext x
    rfl
  funext x
  change -divergenceG g (sharpSection Q (r • α)) x = r * (-divergenceG g (sharpSection Q α) x)
  rw [sharp_smul, ← hs, divergence_g_smoothSmul]
  simp only [tangentSectionAction, mfderiv_const, zero_apply]
  change -(r * divergenceG g (sharpSection Q α) x + (0 : ℝ)) = r * (-divergenceG g (sharpSection Q α) x)
  ring

/-- Smoothness is proved by the pinned geometric divergence theorem. -/
theorem delta0_contMDiff [T2Space M] (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (delta0 Q α) :=
  codifferentialOfVectorField_contMDiff g (sharpSection Q α)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable [T2Space M] [CompactSpace M]

/-- Genuine L2 integrability, obtained from smoothness and compactness. -/
theorem delta0_memLp (α : SmoothRealOneForm (I := I) (M := M)) :
    MemLp (delta0 Q α) 2 (riemannianVolumeMeasure I M g) :=
  (delta0_contMDiff Q α).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The real-linear smooth codifferential into the SAME ordinary scalar L2. -/
def smoothDeltaL2 : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun α := (delta0_memLp Q α).toLp (delta0 Q α)
  map_add' α β := by
    apply Lp.ext
    filter_upwards [(delta0_memLp Q (α + β)).coeFn_toLp,
      Lp.coeFn_add ((delta0_memLp Q α).toLp _) ((delta0_memLp Q β).toLp _),
      (delta0_memLp Q α).coeFn_toLp, (delta0_memLp Q β).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2]
    change delta0 Q (α + β) x = _ + _
    rw [h3, h4]
    exact congrFun (delta0_add Q α β) x
  map_smul' r α := by
    change (delta0_memLp Q (r • α)).toLp _ = r • (delta0_memLp Q α).toLp _
    apply Lp.ext
    filter_upwards [(delta0_memLp Q (r • α)).coeFn_toLp,
      Lp.coeFn_smul r ((delta0_memLp Q α).toLp _), (delta0_memLp Q α).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2]
    change delta0 Q (r • α) x = r • _
    rw [h3]
    exact congrFun (delta0_smul Q r α) x

theorem smoothDeltaL2_ae (α : SmoothRealOneForm (I := I) (M := M)) :
    smoothDeltaL2 Q α =ᵐ[riemannianVolumeMeasure I M g] delta0 Q α :=
  (delta0_memLp Q α).coeFn_toLp

/-- Actual weak-adjoint identity against a genuine smooth real test function.
The derivative is the original manifold derivative evaluated on metric sharp. -/
theorem integral_delta0_mul [SigmaCompactSpace M]
    (α : SmoothRealOneForm (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (∫ x, delta0 Q α x * f x ∂riemannianVolumeMeasure I M g) =
      ∫ x, (mfderiv I 𝓘(ℝ) f x) (metricCovectorSharp g x (α x))
        ∂riemannianVolumeMeasure I M g := by
  have h := integral_tangentSectionAction_eq_neg_integral_smul_divergence g hf
    (sharpSection Q α) (HasCompactSupport.of_compactSpace _)
  calc
    _ = -∫ x, f x * divergenceG g (sharpSection Q α) x
        ∂riemannianVolumeMeasure I M g := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (-divergenceG g (sharpSection Q α) x) * f x = -(f x * _)
        ring
    _ = _ := h.symm

omit [T2Space M] [CompactSpace M] in
/-- The sign is calibrated on the original smooth scalar differential:
delta(df) is minus the pinned positive div-grad Laplacian. -/
theorem delta0_differential (f : C^∞⟮I, M; ℝ⟯) :
    delta0 Q (cutoffDifferential f.contMDiff) = fun x => -ΔG g f x := by
  funext x
  rw [delta0_eq_neg_divergence, divergence_sharp_cutoffDifferential]

end IndexTheory.Index.SmoothRealCodifferential4
