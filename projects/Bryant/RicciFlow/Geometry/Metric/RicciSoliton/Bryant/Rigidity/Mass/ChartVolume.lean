/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.MatchedChart
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.Instances.Matrix

/-! # Riemannian volume on a Euclidean end -/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
private local instance : MeasurableSpace (Euc 4) := borel (Euc 4)
private local instance : BorelSpace (Euc 4) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The parametric density stays bounded because its Gram matrix converges entrywise.
The pinned integration library uses a fixed Haar basis which need not be orthonormal. -/
theorem paramDensity_eventually_bounded (g : SmoothRiemannianMetric I₄ M)
    (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (h : ∀ v w, RapidJetDecay (fun y => chartForm g e y v w - inner ℝ v w)) :
    ∃ C > 0, ∀ᶠ y in L∞, paramDensity g e y ≤ C := by
  let b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis (Euc 4)
  let A := Matrix.of fun i j => inner ℝ (b i) (b j)
  have hmat : Tendsto (paramGramMatrix g e) L∞ (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_sub_nhds_zero_iff.mp
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [paramGramMatrix_apply, A, Matrix.of_apply]
    simpa only [chartForm, b, pow_zero, one_mul, norm_iteratedFDeriv_zero] using h (b i) (b j) 0 0
  have hden := (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.tendsto.comp hmat
  exact ⟨Real.sqrt A.det + 1, by positivity, (hden.eventually
    (gt_mem_nhds (show Real.sqrt A.det < _ + 1 by linarith))).mono fun _ hx => hx.le⟩

/-- A smooth partial chart can be fed directly to the C¹ change-of-variables theorem. -/
def massChartC1 (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) :
    PartialDiffeomorph I₄ I₄ (Euc 4) M 1 where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := e.contMDiffOn_toFun.of_le (by simp)
  contMDiffOn_invFun := e.contMDiffOn_invFun.of_le (by simp)

variable [T2Space M] [SigmaCompactSpace M]

/-- Volume on an open part of the end is bounded by the pushforward of coordinate Haar
measure under an upper bound on the genuine Riemannian density. -/
theorem volume_image_restrict_le (g : SmoothRiemannianMetric I₄ M)
    (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) {U : Set (Euc 4)}
    (hU : IsOpen U) (hsub : U ⊆ e.source) {C : ℝ} (hC : ∀ y ∈ U, paramDensity g e y ≤ C) :
    (riemannianVolumeMeasure (I := I₄) (M := M) g).restrict (e '' U) ≤ ENNReal.ofReal C •
      Measure.map e ((modelHaar (E := Euc 4)).restrict U) := by
  have hM := hU.measurableSet
  have he := (e.contMDiffOn_toFun.continuousOn.mono hsub).aemeasurable
    (μ := modelHaar (E := Euc 4)) hM
  apply Measure.le_iff.mpr
  intro S hS
  let B := U ∩ (e ⁻¹' S)
  have hB : MeasurableSet B := by
    have h := (hS.preimage (e.contMDiffOn_toFun.continuousOn.mono hsub).domRestrict.measurable)
    have hi := (MeasurableEmbedding.subtype_coe hM).measurableSet_image' h
    convert hi using 1
    ext x
    simp [B, and_comm]
  have hIm : S ∩ (e '' U) = e '' B := by
    ext p
    simp only [B, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    aesop
  have hvol := riemannianVolumeMeasure_image_param_eq g (massChartC1 e) hB (fun y hy => hsub hy.1)
  change (riemannianVolumeMeasure (I := I₄) (M := M) g) (e '' B) =
    ∫⁻ w in B, ENNReal.ofReal (paramDensity g e w) ∂modelHaar at hvol
  rw [Measure.restrict_apply hS, hIm, hvol,
    Measure.smul_apply, Measure.map_apply_of_aemeasurable he hS]
  have hb : (modelHaar (E := Euc 4)).restrict U (e ⁻¹' S) = modelHaar B := by
    rw [Measure.restrict_apply' hM, inter_comm]
  rw [hb]
  calc
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂(modelHaar (E := Euc 4)) := by
      apply setLIntegral_mono' hB
      exact fun y hy => ENNReal.ofReal_le_ofReal (hC y hy.1)
    _ = _ := by simp [smul_eq_mul]

end BryantBlueprint
