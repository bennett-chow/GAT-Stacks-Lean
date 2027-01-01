/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Busemann.Line.MetricSplit
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # A genuine complete smooth three-factor from an actual metric line

The factor is constructed as a regular level of the actual Busemann function.
No smooth factor or product metric is a premise.
-/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A complete genuine smooth product with a three-dimensional factor. -/
def HasCompleteSmoothThreeFactor (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ (N : Type u) (_ : TopologicalSpace N)
    (hcs : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 3) N),
    let _ := hcs
    ∃ hmanifold : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ N,
      let _ := hmanifold
      ∃ ht2 : T2Space N,
        let _ := ht2
        ∃ hσ : SigmaCompactSpace N,
          let _ := hσ
          ∃ h : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) N,
            ∃ Φ : (N × ℝ) ≃ₘ⟮
              𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3).prod 𝓘(ℝ, ℝ), I⟯ M,
              ConnectedSpace N ∧ RiemannianMetricComplete h ∧
                Diffeomorph.pullbackMetricCross g Φ = h.prod (flatModelMetric ℝ)

omit [T2Space (TangentBundle I M)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete connected four-manifold with nonnegative Ricci and an actual
minimizing line has an actual complete smooth three-factor. -/
theorem hasCompleteSmoothThreeFactor_of_minimizing_line
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (hg : RiemannianMetricComplete g) (hRic : RicciBoundedBelow g 0)
    {γ : ℝ → M} (hγ :
      let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsMinimizingLine g γ) : HasCompleteSmoothThreeFactor g := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hd : 2 < Module.finrank ℝ E := by rw [hdim]; norm_num
  let e : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel (3+1) := by
    apply ContinuousLinearEquiv.ofFinrankEq
    simpa [DifferentialGeometry.Topology.Morse.MorseModel] using hdim
  let b : M → ℝ := busemann (I := I) γ
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := by
    constructor
    change range (I.transContinuousLinearEquiv e) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range,I.range_eq_univ,image_univ]
    exact range_eq_univ.mpr e.surjective
  let : IsManifold J ∞ M := by dsimp [J]; infer_instance
  have hbJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ b :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff hEnorm hd hRic)
  have hregJ : ∀ x : M, b x = 0 →
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero g hEnorm hγ.positive_ray x
      ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff
        I e b x).1 hx)
  let N := DifferentialGeometry.Topology.Morse.LevelSetSpace b 0
  let hcs := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  let : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 3) N := hcs
  let hman := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ N := hman
  have hclosed : IsClosed {x : M | b x = 0} :=
    isClosed_eq (hγ.busemann_contMDiff hEnorm hd hRic).continuous continuous_const
  let : SigmaCompactSpace N := hclosed.sigmaCompactSpace
  let h := busemannLevelMetric g hEnorm hγ hd hRic e
  let Φ := busemannProdDiffeomorph g hEnorm hγ hd hRic e
  have hpull : Diffeomorph.pullbackMetricCross g Φ = h.prod (flatModelMetric ℝ) :=
    pullbackMetricCross_busemannProdDiffeomorph g hEnorm hγ hd hRic e
  let : ConnectedSpace (N × ℝ) := Φ.toHomeomorph.symm.surjective.connectedSpace
    Φ.toHomeomorph.symm.continuous
  have hf : Function.Surjective (Prod.fst : N × ℝ → N) := fun x => ⟨(x,0),rfl⟩
  have hconn : ConnectedSpace N := hf.connectedSpace continuous_fst
  have hprodComplete := riemannianMetricComplete_pullbackMetricCross hg Φ
  rw [hpull] at hprodComplete
  have hcomplete := RiemannianMetricComplete.fst_of_prod hprodComplete (0:ℝ)
  exact ⟨N,inferInstance,hcs,hman,inferInstance,inferInstance,h,Φ,hconn,hcomplete,hpull⟩

end RicciFlow.VolumeDichotomy
