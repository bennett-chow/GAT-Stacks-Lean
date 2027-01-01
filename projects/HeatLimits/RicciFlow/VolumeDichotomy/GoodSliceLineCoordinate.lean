/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodSliceFunctions
import RicciFlow.VolumeDichotomy.TangentGoodSliceCharts
import RicciFlow.VolumeDichotomy.TangentSliceTopology
import RicciFlow.VolumeDichotomy.TangentBusemannGradient
import RicciFlow.VolumeDichotomy.SplitLineSpaceTime

/-! Genuine smooth harmonic unit geometry of the specified Gaussian line
coordinate on every regular chart of a complete intrinsic good slice. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual specified split coordinate, pulled through a native regular
chart, is smooth, harmonic and has unit gradient. No coordinate operator
identity or smoothness premise is supplied by the caller. -/
theorem InteriorGaussianSplit.chart_lineCoordinate_smooth_harmonic_unit
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F) (t : Iio h)
    (hdim : ∀ x : F.Slice t, F.HasLocalDimension ⟨t,x⟩ 4)
    (hint : F.IsIntrinsicAt t)
    (hRic : ∀ φ : F.RegularChart, (t : ℝ) ∈ φ.openTimes →
      ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x, 0 ≤ ricciTensor (φ.metric t) x v v)
    (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (hn : φ.dim = 4) :
    let u : φ.Carrier → ℝ := fun a => L.lineCoordinate t (φ.slice ⟨t,ht.1⟩ a)
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, laplacian (LeviCivita (φ.metric t)) (φ.metric t) u x = 0) ∧
      (∀ x, normGradSqFun (φ.metric t) u x = 1) := by
  classical
  intro u
  cases isEmpty_or_nonempty φ.Carrier with
  | inl he =>
    let := he
    exact ⟨fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  | inr he =>
    let q : φ.Carrier := Classical.choice he
    let z : F.Slice t := φ.slice ⟨t,ht.1⟩ q
    have hIn : (Iio h).Nontrivial :=
      ⟨h-2,by change h-2 < h; linarith,h-1,by change h-1 < h; linarith,by norm_num⟩
    let R := goodSliceRealization F ordConnected_Iio hIn t.property 4 z hdim hint
    let g := R.model.metric
    let : ConnectedSpace R.model.M := R.connectedSpace hint
    let : IsManifold (𝓡 4) 1 R.model.M := IsManifold.of_le (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace R.model.M := Manifold.metrizableSpace (𝓡 4) R.model.M
    let : T3Space R.model.M := inferInstance
    let : RiemannianBundle (fun x : R.model.M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4))
        (fun x : R.model.M => TangentSpace (𝓡 4) x) :=
      ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
    let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric (𝓡 4) R.model.M
    let : PseudoEMetricSpace R.model.M :=
      (EMetricSpace.ofRiemannianMetric (𝓡 4) R.model.M).toPseudoEMetricSpace
    let : MetricSpace R.model.M := EMetricSpace.toMetricSpace (fun x y => by
      change riemannianEDistOf g x y ≠ (⊤ : ENNReal)
      rw [← R.edist_eq]
      exact edist_ne_top _ _)
    let : PseudoEMetricSpace R.model.M :=
      (inferInstance : MetricSpace R.model.M).toEMetricSpace.toPseudoEMetricSpace
    let : IsRiemannianManifold (𝓡 4) R.model.M := ⟨fun _ _ => rfl⟩
    let : CompleteSpace R.model.M := R.riemannianMetricComplete.complete
    have hmetric : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
    have hRicR : RicciBoundedBelow g 0 := by
      intro x v
      simpa only [zero_mul] using
        (goodSliceRealization_ricci_nonneg F ordConnected_Iio hIn t.property 4 z hdim hint
          hRic x v)
    let y₀ := ((L.identify t).symm z).ofLp.1
    have hcoord := R.product_coordinate_smooth_harmonic_unit_parallel hmetric
      (by norm_num : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) hRicR (L.identify t) y₀
    let c : R.model.M → ℝ := fun x => ((L.identify t).symm (R.identify x)).ofLp.2
    let ι := goodSliceChartMap F ordConnected_Iio hIn t.property 4 z hdim hint φ ht
    have hlocal := goodSliceChartMap_localDiffeomorph F ordConnected_Iio hIn
      t.property 4 z hdim hint φ ht hn
    have hinj : Function.Injective ι := by
      rw [show ι = φ.toSliceManifold ht hn from
        goodSliceChartMap_eq F ordConnected_Iio hIn t.property 4 z hdim hint φ ht hn]
      exact φ.injective_toSliceManifold ht hn
    have hunit : ∀ x, normGradSqFun g c x = 1 := by
      simpa only [normGradSqFun_def,
        DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using hcoord.2.2.1
    have hc := smooth_harmonic_unit_comp_of_local_isometry (φ.metric t) g ι hlocal hinj
      (fun x v w => (goodSliceChartMap_inner F ordConnected_Iio hIn t.property
        4 z hdim hint φ ht hn x v w).symm) hcoord.1 hcoord.2.1 hunit
    have heq : c ∘ ι = u := by
      funext x
      change ((L.identify t).symm (R.identify (R.identify.symm (φ.slice ⟨t,ht.1⟩ x)))).ofLp.2 = _
      rw [Equiv.apply_symm_apply]
      rfl
    rwa [heq] at hc

end RicciFlow.VolumeDichotomy
