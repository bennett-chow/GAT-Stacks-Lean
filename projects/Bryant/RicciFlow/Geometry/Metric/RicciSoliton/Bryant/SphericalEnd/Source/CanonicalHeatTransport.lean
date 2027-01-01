/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalKernel
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # Transport of the ordinary heat equation to the stationary soliton

Differentiating along the forward soliton orbit expresses the full derivative
as the fixed-point derivative plus the drift. This computes the heat generator
without differentiating a coordinate formula for the inverse diffeomorphism. -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.Calculus
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
  (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 hc hs
local notation "G" => canonicalMetricFamily g (-f) 0 hc hs

/-- Joint smoothness of the inverse coordinate map, as a genuine map on real time. -/
theorem contMDiff_steady_inverse_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod I₄) I₄ ∞ (fun z : ℝ × M => (Φ z.1).symm z.2) := by
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod I₄) I₄ ∞
      (fun z : ℝ × M => canonicalFlowMap g (-f) 0 hc hs z.1 z.2) := by
    intro z
    have ht : z.1 ∈ canonicalTimeDomain 0 := by simp [canonicalTimeDomain]
    simpa only [canonicalFlowParameter_of_zero] using
      canonicalFlowMap_contMDiffAt g (-f) 0 hc hs ht z.2
  simp only [canonicalFlowDiffeomorph_symm_apply]
  exact hh.comp (contMDiff_fst.neg.prodMk contMDiff_snd)

/-- The ordinary heat equation on the evolving canonical metric pulls back
to the drifted steady heat equation at every interior time. -/
theorem hasDerivAt_stationary_of_canonical_heat
    {U : ℝ → M → ℝ} {t : ℝ} (x : M)
    (hU : ContMDiffAt (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ) ∞ (uncurry U) (t, (Φ t).symm x))
    (hheat : HasDerivAt (fun r => U r ((Φ t).symm x))
      (sliceLaplacian G t (U t) ((Φ t).symm x)) t) :
    let V := fun r z => U r ((Φ r).symm z)
    HasDerivAt (fun r => V r x) (laplacian (LeviCivita g) g (V t) x +
      g.inner x (gradFun g f x) (gradientFun g (V t) x)) t := by
  let y := (Φ t).symm x
  let V := fun r z => U r ((Φ r).symm z)
  have hxy : Φ t y = x := (Φ t).apply_symm_apply x
  have hV : ContMDiffAt (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ) ∞ (uncurry V) (t,x) :=
    hU.comp (t,x) (contMDiff_fst.prodMk (contMDiff_steady_inverse_flow g f hc hs)).contMDiffAt
  have hsp : ContMDiffAt I₄ 𝓘(ℝ) ∞ (V t) x :=
    hV.comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have htm : ContDiffAt ℝ ∞ (fun r => V r x) t :=
    (hV.comp t (contMDiff_id.prodMk contMDiff_const).contMDiffAt).contDiffAt
  have ht : t ∈ canonicalTimeDomain 0 := by simp [canonicalTimeDomain]
  have hγ := canonicalFlowDiffeomorph_hasMFDerivAt g (-f) 0 hc hs ht y
  have hparam : canonicalFlowParameter 0 = id := funext fun _ => canonicalFlowParameter_of_zero
  rw [hparam] at hγ
  simp only [id_eq,zero_mul,sub_zero,div_one,one_smul] at hγ
  have hV' : MDifferentiableAt (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ) (uncurry V) (t,Φ t y) := by
    rw [hxy]
    exact hV.mdifferentiableAt (by simp)
  have hfixed := (htm.differentiableAt (by simp)).hasDerivAt
  have hdiag := hasDerivAt_along_curve g (F := V) (gamma := fun r => Φ r y) hV'
    hγ.mdifferentiableAt (hxy ▸ hfixed)
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I₄ (fun r : ℝ => Φ r y) t) (1 : ℝ) =
      -gradFun g f x := by
    rw [hγ.mfderiv,hxy]
    change (1 : ℝ) • gradFun g (fun z => -f z) x = _
    rw [one_smul,Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)]
  rw [hvel,hxy] at hdiag
  have hid (r : ℝ) : V r (Φ r y) = U r y := congrArg (U r) ((Φ r).symm_apply_apply y)
  simp only [hid] at hdiag
  have hl := laplacian_pullbackCross g (Φ t) (x := y) (f := V t)
    (hxy ▸ hsp.of_le (by simp))
  have hm : V t ∘ (Φ t) = U t := funext (fun z => congrArg (U t) ((Φ t).symm_apply_apply z))
  rw [hm,hxy,← steady_canonical_metric_pullback g f hc hs t] at hl
  have hval := hdiag.unique hheat
  change _ = laplacian (LeviCivita (G t)) (G t) (U t) y at hval
  rw [hl,map_neg,g.symm x (gradientFun g (V t) x) (gradFun g f x)] at hval
  exact hfixed.congr_deriv (by linarith)

end BryantBlueprint.SphericalEnd
