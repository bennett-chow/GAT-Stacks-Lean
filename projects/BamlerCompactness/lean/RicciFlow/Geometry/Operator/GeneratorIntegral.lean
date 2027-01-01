/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChart
import RicciFlow.Analysis.Integration.SecondOrderOperator
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import RicciFlow.Analysis.Manifold.ChartJetIntegral
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# The canonical scalar generator commutes with a compact kernel integral

The Laplacian and the integral are actual geometric operations. The input
multiplier needs only continuity on the compact sample manifold. The proof
constructs the coordinate derivative/integral interchange and integrability.

## Commuting the actual scalar generator with finite-smooth integration

The canonical Levi-Civita Laplacian commutes with the actual pointwise
integral of a continuously observed C2 family. All integrability and the
actual derivative identities are conclusions, not compatibility assumptions.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `two_partialDeriv_eq_iteratedFDeriv_two` from
`partialDeriv_partialDeriv_eq_iteratedFDeriv_two` in
`Analysis/Calculus/PartialDerivative/Iterated.lean`. Changes: smoothness of class `C²` in place of
`C^∞`.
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

end

noncomputable section
open Set Bundle Manifold Filter MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem two_partialDeriv_eq_iteratedFDeriv_two {u : E → ℝ} {y : E}
    (hu : ContDiffAt ℝ 2 u y) (i j : Fin (Module.finrank ℝ E)) :
    partialDeriv i (partialDeriv j u) y =
      iteratedFDeriv ℝ 2 u y ![chartModelBasis E i, chartModelBasis E j] := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun z => fderiv ℝ u z (chartModelBasis E j)) y (chartModelBasis E i) = _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hfderiv (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]

/-- The actual canonical Laplacian commutes with integration of a continuously
observed finite C2 family. Integrability of the actual Laplacians is derived. -/
theorem laplacian_integral_of_finiteChartObservation
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (g : SmoothRiemannianMetric I M) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) 2 (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K 2 (f p) (hf p))) (x : M) :
    Integrable (fun p => laplacian (LeviCivita g) g (f p) x) μ ∧
      laplacian (LeviCivita g) g (fun y => ∫ p, f p y ∂μ) x =
        ∫ p, laplacian (LeviCivita g) g (f p) x ∂μ := by
  classical
  let κ := extChartAt I x
  let A : CompactPreferredChartCore I M :=
    ⟨x, {κ x}, isCompact_singleton, fun y hy => by
      have he : y = κ x := mem_singleton_iff.mp hy
      rw [he]
      exact mem_extChartAt_target x⟩
  obtain ⟨U, hU, hAU, hUt, hVchart, hj⟩ :=
    integral_chart_regular_and_jets_of_observation K hcover A 2 μ f hf hc
  have hxU : κ x ∈ U := hAU (mem_singleton _)
  let F (p : P) (y : E) := f p (κ.symm y)
  have hF (p : P) : ContDiffAt ℝ 2 (F p) (κ x) :=
    (((hf p).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.mono hUt).contDiffAt
      (hU.mem_nhds hxU)
  have hVi : ContDiffAt ℝ 2 (fun y => ∫ p, F p y ∂μ) (κ x) :=
    hVchart.contDiffAt (hU.mem_nhds hxU)
  have hV := contMDiff_integral_of_finiteChartObservation K hcover 2 μ f hf hc
  let D (i : Fin (Module.finrank ℝ E)) (p : P) := partialDeriv i (F p) (κ x)
  let DD (i j : Fin (Module.finrank ℝ E)) (p : P) := partialDeriv i (partialDeriv j (F p)) (κ x)
  have hD (i : Fin (Module.finrank ℝ E)) : Integrable (D i) μ := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
      ![chartModelBasis E i]).integrable_comp (hj 1 (by omega) (κ x) hxU).1
    have he (p : P) : D i p = iteratedFDeriv ℝ 1 (F p) (κ x)
        ![chartModelBasis E i] := partialDeriv_eq_iteratedFDeriv_one (F p) i (κ x)
    exact h.congr (Filter.Eventually.of_forall (fun p => (he p).symm))
  have hDD (i j : Fin (Module.finrank ℝ E)) : Integrable (DD i j) μ := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
      ![chartModelBasis E i, chartModelBasis E j]).integrable_comp (hj 2 le_rfl (κ x) hxU).1
    have he (p : P) : DD i j p = iteratedFDeriv ℝ 2 (F p) (κ x)
        ![chartModelBasis E i, chartModelBasis E j] :=
      two_partialDeriv_eq_iteratedFDeriv_two (hF p) i j
    exact h.congr (Filter.Eventually.of_forall (fun p => (he p).symm))
  have hDint (i : Fin (Module.finrank ℝ E)) :
      partialDeriv i (fun y => ∫ p, F p y ∂μ) (κ x) = ∫ p, D i p ∂μ := by
    rw [partialDeriv_eq_iteratedFDeriv_one, (hj 1 (by omega) (κ x) hxU).2,
      ContinuousMultilinearMap.integral_apply (hj 1 (by omega) (κ x) hxU).1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p =>
      (partialDeriv_eq_iteratedFDeriv_one (F p) i (κ x)).symm)
  have hDDint (i j : Fin (Module.finrank ℝ E)) :
      partialDeriv i (partialDeriv j (fun y => ∫ p, F p y ∂μ)) (κ x) = ∫ p, DD i j p ∂μ := by
    rw [two_partialDeriv_eq_iteratedFDeriv_two hVi i j, (hj 2 le_rfl (κ x) hxU).2,
      ContinuousMultilinearMap.integral_apply (hj 2 le_rfl (κ x) hxU).1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p =>
      (two_partialDeriv_eq_iteratedFDeriv_two (hF p) i j).symm)
  let a (i j : Fin (Module.finrank ℝ E)) := chartInvGramMatrix g x x i j
  let c (i j l : Fin (Module.finrank ℝ E)) := chartChristoffel g x i j l (κ x)
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun p => a i j * (DD i j p - ∑ l, c i j l * D l p)) μ :=
    ((hDD i j).sub (integrable_finsetSum _ (fun l _ => (hD l).const_mul _))).const_mul _
  have he (p : P) : laplacian (LeviCivita g) g (f p) x =
      ∑ i, ∑ j, a i j * (DD i j p - ∑ l, c i j l * D l p) := by
    rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x isOpen_univ
      (hf p).contMDiffOn (mem_univ _) (mem_chart_source _ _)]
    rfl
  refine ⟨(integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))).congr
    (Filter.Eventually.of_forall (fun p => (he p).symm)), ?_⟩
  calc
    _ = ∑ i, ∑ j, a i j * ((∫ p, DD i j p ∂μ) - ∑ l, c i j l * (∫ p, D l p ∂μ)) := by
      rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x isOpen_univ
        hV.contMDiffOn (mem_univ _) (mem_chart_source _ _)]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [chartHessianTensor_def, chartIteratedPartialDeriv_def]
      change partialDeriv i (partialDeriv j (fun y => ∫ p, F p y ∂μ)) (κ x) -
        ∑ l, c i j l * partialDeriv l (fun y => ∫ p, F p y ∂μ) (κ x) = _
      rw [hDDint]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [hDint]
    _ = ∫ p, ∑ i, ∑ j, a i j * (DD i j p - ∑ l, c i j l * D l p) ∂μ := by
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
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun p => (he p).symm))

/-- The actual scalar generator commutes with the genuine pointwise integral
of a continuously observed C2 family. A fixed potential needs no regularity
for this pointwise identity, since it is independent of the integration parameter. -/
theorem scalarGenerator_integral_of_finiteChartObservation
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) 2 (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K 2 (f p) (hf p))) (x : M) :
    Integrable (fun p => laplacianSubPotential g Q (f p) x) μ ∧
      laplacianSubPotential g Q (fun y => ∫ p, f p y ∂μ) x =
        ∫ p, laplacianSubPotential g Q (f p) x ∂μ := by
  obtain ⟨hi, he⟩ := laplacian_integral_of_finiteChartObservation K hcover g μ f hf hc x
  have hxc := continuous_apply_of_finiteChartObservation K hcover 2 f hf hc x
  have hx : Integrable (fun p => f p x) μ := integrableOn_univ.mp
    (hxc.continuousOn.integrableOn_compact isCompact_univ)
  refine ⟨hi.sub (hx.const_mul _), ?_⟩
  dsimp only [laplacianSubPotential]
  rw [he, integral_sub hi (hx.const_mul _), integral_const_mul]

end RicciFlow.Geometry.Operator

end
