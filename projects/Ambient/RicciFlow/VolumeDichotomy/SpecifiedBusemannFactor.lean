/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentBusemannCoordinate
import RicciFlow.VolumeDichotomy.MetricZeroLevelFactor
import RicciFlow.VolumeDichotomy.ProductZeroSectionDistance
import DifferentialGeometry.Geometry.Comparison.Busemann.Line.MetricSplit
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # The specific metric factor has an actual complete smooth three-model -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth complete three-factor realizing a specified metric space Y. -/
structure SpecificMetricThreeFactor (g : SmoothRiemannianMetric I M)
    (Y : Type v) [MetricSpace Y] where
  Carrier : Type u
  [metricSpace : MetricSpace Carrier]
  [charted : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 3) Carrier]
  [smooth : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ Carrier]
  [sigmaCompact : SigmaCompactSpace Carrier]
  metric : SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) Carrier
  connected : ConnectedSpace Carrier
  complete : RiemannianMetricComplete metric
  edist_eq : ∀ x y, edist x y = riemannianEDistOf metric x y
  identify : Carrier ≃ᵢ Y
  product : (Carrier × ℝ) ≃ₘ⟮
    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3).prod 𝓘(ℝ, ℝ), I⟯ M
  pullback : Diffeomorph.pullbackMetricCross g product = metric.prod (flatModelMetric ℝ)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace RiemannianSliceRealization
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual Busemann zero level realizes the specific metric product factor,
including canonical compatibility with its zero-coordinate slice. -/
theorem exists_specific_complete_smooth_threeFactor
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    (R : RiemannianSliceRealization (I := I) X) [ConnectedSpace R.model.M]
    (hdim : Module.finrank ℝ E = 4) (hRic : RicciBoundedBelow R.model.metric 0)
    {Y : Type v} [MetricSpace Y] (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (y₀ : Y) :
    ∃ D : SpecificMetricThreeFactor R.model.metric Y,
      (∀ n : D.Carrier, R.identify (D.product (n,0)) =
        L (WithLp.toLp 2 (D.identify n,0))) ∧
      ∀ (n : D.Carrier) (r : ℝ), (L.symm (R.identify (D.product (n,r)))).ofLp.2 = r := by
  let g := R.model.metric
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 R.model.M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace R.model.M := Manifold.metrizableSpace I R.model.M
  let : T3Space R.model.M := inferInstance
  let : RiemannianBundle (fun x : R.model.M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric I R.model.M
  let : PseudoEMetricSpace R.model.M :=
    (EMetricSpace.ofRiemannianMetric I R.model.M).toPseudoEMetricSpace
  let : MetricSpace R.model.M := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf g x y ≠ (⊤ : ENNReal)
    rw [← R.edist_eq]
    exact edist_ne_top _ _)
  let : PseudoEMetricSpace R.model.M :=
    (inferInstance : MetricSpace R.model.M).toEMetricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I R.model.M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace R.model.M := R.riemannianMetricComplete.complete
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hd : 2 < Module.finrank ℝ E := by omega
  let γ : ℝ → X := fun r => L (WithLp.toLp 2 (y₀,r))
  have hiso : Isometry γ := L.isometry.comp (withLp_prod_line_isometry y₀)
  have hline : ∀ s t, edist (γ s) (γ t) = ENNReal.ofReal |s-t| := by
    intro s t
    rw [hiso.edist_eq,edist_dist,Real.dist_eq]
  have hγ := R.metricLine_isMinimizingLine hnorm γ hline
  let b : R.model.M → ℝ := busemann (I := I) (fun r => R.identify.symm (γ r))
  let e : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel (3+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simpa [DifferentialGeometry.Topology.Morse.MorseModel] using hdim)
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := by
    constructor
    change range (I.transContinuousLinearEquiv e) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range,I.range_eq_univ,image_univ]
    exact range_eq_univ.mpr e.surjective
  let : IsManifold J ∞ R.model.M := by dsimp [J]; infer_instance
  have hbJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ b :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I := I) (e := e)).2
      (hγ.busemann_contMDiff hnorm hd hRic)
  have hregJ : ∀ x, b x = 0 →
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero g hnorm hγ.positive_ray x
      ((hγ.busemann_contMDiff hnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff
        I e b x).1 hx)
  let N := DifferentialGeometry.Topology.Morse.LevelSetSpace b 0
  let hcs := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  let : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 3) N := hcs
  let hman := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ N := hman
  have hclosed : IsClosed {x : R.model.M | b x = 0} :=
    isClosed_eq (hγ.busemann_contMDiff hnorm hd hRic).continuous continuous_const
  let : SigmaCompactSpace N := hclosed.sigmaCompactSpace
  let h := busemannLevelMetric g hnorm hγ hd hRic e
  let Ψ := busemannProdDiffeomorph g hnorm hγ hd hRic e
  have hpull : Diffeomorph.pullbackMetricCross g Ψ = h.prod (flatModelMetric ℝ) :=
    pullbackMetricCross_busemannProdDiffeomorph g hnorm hγ hd hRic e
  let : ConnectedSpace (N × ℝ) := Ψ.toHomeomorph.symm.surjective.connectedSpace
    Ψ.toHomeomorph.symm.continuous
  have hf : Function.Surjective (Prod.fst : N × ℝ → N) := fun x => ⟨(x,0),rfl⟩
  let : ConnectedSpace N := hf.connectedSpace continuous_fst
  have hprodComplete := riemannianMetricComplete_pullbackMetricCross R.riemannianMetricComplete Ψ
  rw [hpull] at hprodComplete
  have hcomplete := RiemannianMetricComplete.fst_of_prod hprodComplete (0:ℝ)
  let : ConnectedSpace (N × ℝ) := Ψ.toHomeomorph.symm.surjective.connectedSpace
    Ψ.toHomeomorph.symm.continuous
  let : ConnectedSpace N :=
    (show Function.Surjective (Prod.fst : N × ℝ → N) from fun x => ⟨(x,0),rfl⟩).connectedSpace
      continuous_fst
  let : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) 1 N :=
    IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace
    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) N
  let : T3Space N := inferInstance
  let : RiemannianBundle (fun x : N =>
    TangentSpace 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (DifferentialGeometry.Topology.Morse.MorseModel 3)
    (fun x : N => TangentSpace 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) x) :=
    ⟨⟨h.inner,h.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric
    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) N
  let : MetricSpace N := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf h x y ≠ (⊤ : ENNReal)
    exact riemannianEDistOf_ne_top h x y)
  let : PseudoEMetricSpace N :=
    (inferInstance : MetricSpace N).toEMetricSpace.toPseudoEMetricSpace
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  have hziso := isometry_zero_section_of_pullback_product g h Ψ
    (hpull.trans (congrArg (fun k : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ => h.prod k) hflat))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hRiso : Isometry R.identify := fun x y => R.edist_eq x y
  let i : N → X := fun n => R.identify (Ψ (n,0))
  have hi : Isometry i := hRiso.comp hziso
  have hzero (n : N) : Ψ (n,0) = n.1 := by
    change busemannProdEquiv g hnorm hγ hd hRic (n,0) = n.1
    exact busemannProdEquiv_apply_zero g hnorm hγ hd hRic n
  have hbc := R.busemann_eq_neg_of_product_identification hnorm L y₀
  have hrange : range i = {p : X | (L.symm p).ofLp.2 = 0} := by
    ext p
    constructor
    · rintro ⟨n,rfl⟩
      change (L.symm (R.identify (Ψ (n,0)))).ofLp.2 = 0
      rw [hzero]
      have hb := n.2
      have he := hbc n.1
      change b n.1 = -(L.symm (R.identify n.1)).ofLp.2 at he
      linarith
    · intro hz
      change (L.symm p).ofLp.2 = 0 at hz
      let x := R.identify.symm p
      have hb : b x = 0 := by
        have he := hbc x
        change b x = -(L.symm (R.identify x)).ofLp.2 at he
        simpa only [x,R.identify.apply_symm_apply,hz,neg_zero] using he
      refine ⟨⟨x,hb⟩,?_⟩
      change R.identify (Ψ (⟨x,hb⟩,0)) = p
      rw [hzero]
      exact R.identify.apply_symm_apply p
  obtain ⟨eY,heY⟩ := exists_factor_isometry_of_zero_level L i hi hrange
  let D : SpecificMetricThreeFactor g Y := {
    Carrier := N
    metric := h
    connected := inferInstance
    complete := hcomplete
    edist_eq := fun _ _ => rfl
    identify := eY
    product := Ψ
    pullback := hpull }
  refine ⟨D,?_,?_⟩
  · intro n
    have hz : (L.symm (i n)).ofLp.2 = 0 := by
      have hx : i n ∈ range i := ⟨n,rfl⟩
      rw [hrange] at hx
      exact hx
    have hw : L.symm (i n) = WithLp.toLp 2 (eY n,0) := by
      change WithLp.toLp 2 (L.symm (i n)).ofLp = WithLp.toLp 2 (eY n,0)
      congr 1
      exact Prod.ext (heY n).symm hz
    exact (L.apply_symm_apply (i n)).symm.trans (congrArg L hw)
  · intro n r
    have hb : b (Ψ (n,r)) = -r := by
      change busemann (I := I) (fun q => R.identify.symm (γ q))
        (busemannProdEquiv g hnorm hγ hd hRic (n,r)) = -r
      exact busemann_busemannProdEquiv g hnorm hγ hd hRic (n,r)
    have he := hbc (Ψ (n,r))
    change b (Ψ (n,r)) = -(L.symm (R.identify (Ψ (n,r)))).ofLp.2 at he
    change (L.symm (R.identify (Ψ (n,r)))).ofLp.2 = r
    linarith

end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
