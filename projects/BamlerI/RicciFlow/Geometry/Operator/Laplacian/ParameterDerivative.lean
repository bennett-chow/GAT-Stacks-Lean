/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.TimeDerivative
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Bundle.PartialMfderiv.Regularity
import RicciFlow.Bundle.PartialMfderiv.Time
/-! # Frozen parameter derivatives commute with a fixed metric Laplacian

The parameter is a genuine manifold point and tangent vector. A local chart
line and the pinned metric-variation formula prove the actual commutation.
No compactness, kernel or differential equation is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator
variable {E H M F G P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P] [T2Space P]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space P] in
/-- A frozen parameter derivative of a jointly smooth scalar family remains smooth. -/
theorem contMDiff_parameter_mvfderiv (f : P → M → ℝ)
    (hf : ContMDiff (J.prod I) 𝓘(ℝ) ∞ (Function.uncurry f))
    (p : P) (v : TangentSpace J p) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => mvfderiv J (fun q => f q y) p v) := by
  have hswap : ContMDiff (I.prod J) 𝓘(ℝ) ∞
      (Function.uncurry (fun y q => f q y)) :=
    hf.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hh := hswap.tangentMap_const_apply p v (m := ∞) (by simp)
  have h := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ)) (n := ∞)).comp hh
  convert! (contDiff_snd.contMDiff.comp h) using 1

omit [FiniteDimensional ℝ F] [T2Space P] in
private theorem chartLine_derivative (p : P) (v : F)
    {f : P → ℝ} (hf : ContMDiffAt J 𝓘(ℝ) ∞ f p) :
    HasDerivAt (fun r : ℝ => f ((extChartAt J p).symm (extChartAt J p p + r • v)))
      (mvfderiv J f p v) 0 := by
  have he : (extChartAt J p).symm (extChartAt J p p) = p :=
    (extChartAt J p).left_inv (mem_extChartAt_source p)
  have hf' : ContMDiffAt J 𝓘(ℝ) ∞ f ((extChartAt J p).symm (extChartAt J p p)) := by
    simpa only [he] using hf
  have hc := hf'.comp (extChartAt J p p)
    ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := J) p).mem_nhds (mem_extChartAt_target (I := J) p)))
  have hd : HasDerivAt (fun r : ℝ => extChartAt J p p + r • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add
      (extChartAt J p p)
  have hfc : HasFDerivAt (f ∘ (extChartAt J p).symm)
      (fderiv ℝ (f ∘ (extChartAt J p).symm) (extChartAt J p p))
      (extChartAt J p p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using
      (hc.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hh := hfc.comp_hasDerivAt 0 hd
  exact hh.congr_deriv (mvfderiv_eq_fderiv_of_isInteriorPoint
    (BoundarylessManifold.isInteriorPoint (I := J))
    (hf.mdifferentiableAt (by simp)) (show TangentSpace J p from v)).symm

/-- A fixed metric Laplacian commutes with an actual frozen manifold parameter derivative. -/
theorem laplacian_parameter_mvfderiv (g : SmoothRiemannianMetric I M)
    (f : P → M → ℝ) (hf : ContMDiff (J.prod I) 𝓘(ℝ) ∞ (Function.uncurry f))
    (p : P) (v : TangentSpace J p) (y : M) :
    mvfderiv J (fun q => laplacian (LeviCivita g) g (f q) y) p v =
      laplacian (LeviCivita g) g (fun z => mvfderiv J (fun q => f q z) p v) y := by
  let V : F := v
  let γ : ℝ → P := fun r => (extChartAt J p).symm (extChartAt J p p + r • V)
  have hγ : ContMDiffAt 𝓘(ℝ) J ∞ γ 0 := by
    have hl : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) ∞
        (fun r : ℝ => extChartAt J p p + r • V) 0 :=
      contMDiffAt_const.add (contMDiffAt_id.smul contMDiffAt_const)
    have hc : ContMDiffAt 𝓘(ℝ, F) J ∞ (extChartAt J p).symm
        (extChartAt J p p + (0 : ℝ) • V) := by
      simpa only [zero_smul, add_zero] using
        (contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).contMDiffAt
          ((isOpen_extChartAt_target (I := J) p).mem_nhds (mem_extChartAt_target (I := J) p))
    exact hc.comp 0 hl
  have hs (r : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (f (γ r)) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hj (z : M) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => f (γ q.1) q.2) (0,z) :=
    hf.contMDiffAt.comp _ ((hγ.comp (0, z) contMDiffAt_fst).prodMk contMDiffAt_snd)
  have ht (z : M) : HasDerivAt (fun r => f (γ r) z)
      (mvfderiv J (fun q => f q z) p v) 0 :=
    chartLine_derivative p V ((hf.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
  have hg (z : M) (V W : TangentSpace I z) :
      HasDerivAt (fun _ : ℝ => g.inner z V W) (0 * metricRicci g z (vec2 V W)) 0 := by
    simpa using hasDerivAt_const (0 : ℝ) (g.inner z V W)
  have hgs (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (z : M) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2
        (fun q : ℝ × M => g.inner q.2 (Y q.2) (Z q.2)) (0,z) :=
    ((DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g Y Z).comp
      contMDiff_snd).contMDiffAt.of_le (by simp)
  have h := laplacian_leviCivita_hasDerivAt_of_ricci_deriv (fun _ => g) 0 0 hg hgs
    (fun r => f (γ r)) hs (fun z => mvfderiv J (fun q => f q z) p v)
    (contMDiff_parameter_mvfderiv f hf p v) hj ht y
  simp only [zero_mul, sub_zero] at h
  have hLs : ContMDiffOn (J.prod I) 𝓘(ℝ) ∞
      (fun q : P × M => laplacian (LeviCivita g) g (f q.1) q.2) univ :=
    contMDiffOn_laplacian_leviCivita_prod_of_isOpen (IP := J) (f := f) g
      isOpen_univ hf.contMDiffOn
  have hL : ContMDiff J 𝓘(ℝ) ∞ (fun q : P => laplacian (LeviCivita g) g (f q) y) := by
    intro q
    have hh : ContMDiffAt (J.prod I) 𝓘(ℝ) ∞
        (fun z : P × M => laplacian (LeviCivita g) g (f z.1) z.2) (q, y) :=
      (hLs (q, y) (mem_univ _)).contMDiffAt (by simp)
    have harg : ContMDiffAt J (J.prod I) ∞ (fun z : P => (z, y)) q :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hz := hh.comp q harg
    exact hz
  exact (chartLine_derivative p V hL.contMDiffAt).unique h
end DifferentialGeometry.Geometry.Operator
