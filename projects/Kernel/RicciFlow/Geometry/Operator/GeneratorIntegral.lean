/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChart
import RicciFlow.Analysis.Integration.SecondOrderOperator
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing

/-!
# The canonical scalar generator commutes with a compact kernel integral

The Laplacian and the integral are actual geometric operations. The input
multiplier needs only continuity on the compact sample manifold. The proof
constructs the coordinate derivative/integral interchange and integrability.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Geometry.Operator
variable {E H M F G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

omit [I.Boundaryless] [T2Space M] in
/-- Constant scalar multiplication commutes with the canonical generator, already
for actual local C2 input. -/
theorem scalarGenerator_const_mul
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) (c : ℝ)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) {x : M} (hx : x ∈ U) :
    scalarGenerator g Q (fun y => c * f y) x = c * scalarGenerator g Q f x := by
  have he : (fun y => c * f y) = c • f := rfl
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by decide)
  have hg := (gradientFun_contMDiffAt_one g
    (hf.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt one_ne_zero
  simp only [scalarGenerator, he, laplacian_smul_at (LeviCivita g) g c hd hg]
  ring

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The actual canonical generator passes through a smooth compact kernel acting
on a continuous sample function. The measure and potential are held fixed; no
sample derivatives of the input function and no smoothness of Q are needed. -/
theorem scalarGenerator_integral_mul
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set M} (hU : IsOpen U)
    (k : M × X → ℝ)
    (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : X → ℝ) (hφ : Continuous φ) {x : M} (hx : x ∈ U) :
    Integrable (fun y => φ y * scalarGenerator g Q (fun z => k (z, y)) x) μ ∧
      scalarGenerator g Q (fun z => ∫ y, φ y * k (z, y) ∂μ) x =
        ∫ y, φ y * scalarGenerator g Q (fun z => k (z, y)) x ∂μ := by
  let W := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxW : extChartAt I x x ∈ W := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    simpa only [mem_preimage, (extChartAt I x).left_inv (mem_extChartAt_source x)] using hx
  let f : E × X → ℝ := fun z => k ((extChartAt I x).symm z.1, z.2)
  have hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (W ×ˢ univ) := by
    exact hk.comp (((contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hs (y : X) : ContDiffOn ℝ ∞ (fun z => f (z, y)) W :=
    (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz, mem_univ _⟩)).contDiffOn
  have hs2 (y : X) : ContDiffOn ℝ 2 (fun z => φ y * f (z, y)) W :=
    ((hs y).const_smul (φ y)).of_le (by simp)
  have hjets (q : ℕ) (_hq : q ≤ 2) : ContinuousOn
      (fun z : E × X => iteratedFDeriv ℝ q (fun w => φ z.2 * f (w, z.2)) z.1)
      (W ×ˢ univ) := by
    have hc := (hφ.comp continuous_snd).continuousOn.smul
      (ContMDiffOn.iteratedFDeriv_fst hW hf q).continuousOn
    apply hc.congr
    intro z hz
    exact iteratedFDeriv_const_smul_apply' (a := φ z.2) (i := q)
      (((hs z.2).of_le (by simp)).contDiffAt (hW.mem_nhds hz.1))
  let c : E → ℝ := fun z => -scalarOnE (I := I) x Q z
  obtain ⟨hi, he⟩ := coordinateSecondOrderOperator_integral μ hW
    (chartInvGramOnE g x) (chartLaplacianDrift g x) c
    (fun z y => φ y * f (z, y)) hs2 hjets hxW
  have hks (y : X) : ContMDiffOn I 𝓘(ℝ, ℝ) 2 (fun z => k (z, y)) U :=
    (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz, mem_univ _⟩)).of_le (by simp)
  have hcoord (y : X) :
      coordinateSecondOrderOperator (chartInvGramOnE g x) (chartLaplacianDrift g x)
        c (fun z => φ y * f (z, y)) (extChartAt I x x) =
          φ y * scalarGenerator g Q (fun z => k (z, y)) x := by
    have h := scalarOnE_generator_eq_coordinateSecondOrderOperator g Q x hU
      ((contMDiffOn_const (c := φ y)).mul (hks y)) hxW.1 hxW.2
    have hinv := (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
    change scalarGenerator g Q (fun z => φ y * k (z, y))
      ((extChartAt I x).symm (extChartAt I x x)) = _ at h
    rw [hinv, scalarGenerator_const_mul g Q (φ y) hU (hks y) hx] at h
    exact h.symm
  have hF : ContMDiffOn I 𝓘(ℝ, ℝ) 2
      (fun z => ∫ y, φ y * k (z, y) ∂μ) U := by
    exact (ContMDiffOn.integral_smul_continuous hU μ k hk φ hφ).of_le (by simp)
  have hcoordF := scalarOnE_generator_eq_coordinateSecondOrderOperator g Q x hU
    hF hxW.1 hxW.2
  have hinv := (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
  change scalarGenerator g Q (fun z => ∫ y, φ y * k (z, y) ∂μ)
    ((extChartAt I x).symm (extChartAt I x x)) = _ at hcoordF
  rw [hinv] at hcoordF
  refine ⟨hi.congr (Eventually.of_forall hcoord), ?_⟩
  rw [hcoordF]
  exact he.trans (integral_congr_ae (Eventually.of_forall hcoord))

end DifferentialGeometry.Geometry.Operator
