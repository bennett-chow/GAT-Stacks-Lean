/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives
import RicciFlow.Analysis.Integration.CompactSupportFDeriv
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual Hessians of compactly weighted smooth kernel integrals -/

set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Integration
variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem fderiv_fst_contMDiffOn {U : Set E} (hU : IsOpen U)
    {f : E × N → V}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E →L[ℝ] V) ∞
      (fun p : E × N => fderiv ℝ (fun x => f (x, p.2)) p.1) (U ×ˢ univ) := by
  intro p hp
  exact ((hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).fderiv_fst
    (m := ∞) (by simp)).contMDiffWithinAt

variable [FiniteDimensional ℝ E]
omit [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem partialDeriv_fst_contMDiffOn {U : Set E} (hU : IsOpen U)
    {f : E × N → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ))
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞
      (fun p : E × N => partialDeriv i (fun x => f (x, p.2)) p.1) (U ×ˢ univ) :=
  (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i)).contDiff.contMDiff.comp_contMDiffOn
    (fderiv_fst_contMDiffOn hU hf)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space N] [SecondCountableTopology N] in
private theorem integrable_weighted_slice {U : Set E} {f : E × N → ℝ}
    (μ : Measure N) [IsFiniteMeasureOnCompacts μ]
    (hf : ContinuousOn f (U ×ˢ univ)) (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {x : E} (hx : x ∈ U) : Integrable (fun y => φ y * f (x, y)) μ := by
  have hc : Continuous (fun y => φ y * f (x, y)) := by
    rw [← continuousOn_univ]
    exact ((hφ.comp continuous_snd).continuousOn.mul hf).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx, mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport hcφ.smul_right

variable {H' M : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators

omit [FiniteDimensional ℝ E] in
/-- The actual differential commutes with the same compactly weighted integral,
and its integrability is part of the conclusion. -/
theorem mvfderiv_integral_mul_compact_support {U : Set M} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasureOnCompacts μ]
    (k : M × N → ℝ) (hk : ContMDiffOn (I.prod J) 𝓘(ℝ) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    Integrable (fun y => φ y * mvfderiv I (fun z => k (z, y)) x v) μ ∧
    mvfderiv I (fun z => ∫ y, φ y * k (z, y) ∂μ) x v =
      ∫ y, φ y * mvfderiv I (fun z => k (z, y)) x v ∂μ := by
  let vE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x v
  let κ := extChartAt I x
  let W := κ.target ∩ κ.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxW : κ x ∈ W := ⟨mem_extChartAt_target x, by
    change κ.symm (κ x) ∈ U
    rwa [κ.left_inv (mem_extChartAt_source x)]⟩
  let f : E × N → ℝ := fun p => k (κ.symm p.1, p.2)
  have hf : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ) ∞ f (W ×ˢ univ) :=
    hk.comp (((contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hi : Integrable (fun y => φ y • fderiv ℝ (fun z => f (z, y)) (κ x)) μ := by
    have hc : Continuous (fun y => φ y • fderiv ℝ (fun z => f (z, y)) (κ x)) := by
      rw [← continuousOn_univ]
      exact ((hφ.comp continuous_snd).continuousOn.smul
        (fderiv_fst_contMDiffOn hW hf).continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hxW, mem_univ _⟩)
    exact hc.integrable_of_hasCompactSupport hcφ.smul_right
  have he (y : N) : mvfderiv I (fun z => k (z, y)) x v =
      fderiv ℝ (fun z => f (z, y)) (κ x) vE := by
    apply mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    · exact (((hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hz => ⟨hz, mem_univ _⟩)) x hx).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    · exact Filter.Eventually.of_forall (fun _ => rfl)
  constructor
  · have h := (ContinuousLinearMap.apply ℝ ℝ vE).integrable_comp hi
    exact h.congr (Filter.Eventually.of_forall (fun y => by
      change φ y * fderiv ℝ (fun z => f (z, y)) (κ x) vE =
        φ y * mvfderiv I (fun z => k (z, y)) x v
      exact congrArg (fun a : ℝ => φ y * a) (he y).symm))
  · have hI := hk.integral_smul_compact_support hU μ k φ hφ hcφ
    have heI : mvfderiv I (fun z => ∫ y, φ y * k (z, y) ∂μ) x v =
        fderiv ℝ (fun z => ∫ y, φ y * f (z, y) ∂μ) (κ x) vE := by
      apply mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
      · exact ((hI x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      · exact Filter.Eventually.of_forall (fun _ => rfl)
    rw [heI]
    have hD := (hasFDerivAt_integral_smul_compact_support hW μ f hf φ hφ hcφ hxW).fderiv
    change (fderiv ℝ (fun z => ∫ y, φ y • f (z, y) ∂μ) (κ x)) vE = _
    rw [hD]
    exact (ContinuousLinearMap.integral_apply hi vE).trans
      (integral_congr_ae (Filter.Eventually.of_forall (fun y => by
        change φ y * fderiv ℝ (fun z => f (z, y)) (κ x) vE =
          φ y * mvfderiv I (fun z => k (z, y)) x v
        exact congrArg (fun a : ℝ => φ y * a) (he y).symm)))

/-- The actual intrinsic Hessian commutes with a smooth kernel integral against
a continuous compactly supported weight. Integrability is proved at the same time. -/
theorem hessian_integral_mul_compact_support {U : Set M} (hU : IsOpen U)
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasureOnCompacts μ]
    (k : M × N → ℝ) (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {x : M} (hx : x ∈ U) (v w : TangentSpace I x) :
    Integrable (fun y => φ y * hessFun g (fun z => k (z, y)) x v w) μ ∧
    hessFun g (fun z => ∫ y, φ y * k (z, y) ∂μ) x v w =
      ∫ y, φ y * hessFun g (fun z => k (z, y)) x v w ∂μ := by
  classical
  let κ := extChartAt I x
  let W := κ.target ∩ κ.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxW : κ x ∈ W := ⟨mem_extChartAt_target x, by
    change κ.symm (κ x) ∈ U
    rwa [κ.left_inv (mem_extChartAt_source x)]⟩
  let f : E × N → ℝ := fun p => k (κ.symm p.1, p.2)
  have hf : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) ∞ f (W ×ˢ univ) :=
    hk.comp (((contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  let D (i : Fin (Module.finrank ℝ E)) (y : N) := partialDeriv i (fun z => f (z, y)) (κ x)
  let DD (i j : Fin (Module.finrank ℝ E)) (y : N) :=
    partialDeriv i (partialDeriv j (fun z => f (z, y))) (κ x)
  have hD (i : Fin (Module.finrank ℝ E)) : Integrable (fun y => φ y * D i y) μ :=
    integrable_weighted_slice μ (partialDeriv_fst_contMDiffOn hW hf i).continuousOn φ hφ hcφ hxW
  have hDD (i j : Fin (Module.finrank ℝ E)) : Integrable (fun y => φ y * DD i j y) μ :=
    integrable_weighted_slice μ
      (partialDeriv_fst_contMDiffOn hW (partialDeriv_fst_contMDiffOn hW hf j) i).continuousOn
      φ hφ hcφ hxW
  let a (i j : Fin (Module.finrank ℝ E)) :=
    ((centeredChartTangentBasis (I := I) x).repr v) i *
      ((centeredChartTangentBasis (I := I) x).repr w) j
  let b (i j l : Fin (Module.finrank ℝ E)) := chartChristoffel g x i j l (κ x)
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun y => a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y))) μ :=
    ((hDD i j).sub (integrable_finsetSum _ (fun l _ => (hD l).const_mul _))).const_mul _
  have heq (y : N) :
      (∑ i, ∑ j, a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y))) =
        φ y * hessFun g (fun z => k (z, y)) x v w := by
    rw [hessFun_apply]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def]
    change a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y)) =
      φ y * (a i j * (DD i j y - ∑ l, b i j l * D l y))
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      ring
  refine ⟨(integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))).congr
      (Filter.Eventually.of_forall heq), ?_⟩
  calc
    _ = ∑ i, ∑ j, a i j *
        ((∫ y, φ y * DD i j y ∂μ) - ∑ l, b i j l * (∫ y, φ y * D l y ∂μ)) := by
      rw [hessFun_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [chartHessianTensor_def, chartIteratedPartialDeriv_def]
      change partialDeriv i (partialDeriv j (fun z => ∫ y, φ y * f (z, y) ∂μ)) (κ x) -
        ∑ l, b i j l * partialDeriv l (fun z => ∫ y, φ y * f (z, y) ∂μ) (κ x) = _
      rw [two_partialDeriv_integral_mul_compact_support hW μ f hf φ hφ hcφ i j hxW]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [partialDeriv_integral_mul_compact_support hW μ f hf φ hφ hcφ l hxW]
    _ = ∫ y, ∑ i, ∑ j, a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y)) ∂μ := by
      symm
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_sub (hDD i j)
        (integrable_finsetSum _ (fun l _ => (hD l).const_mul _)),
        integral_finsetSum _ (fun l _ => (hD l).const_mul _)]
      simp_rw [integral_const_mul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall heq)


end RicciFlow.Analysis.Integration
