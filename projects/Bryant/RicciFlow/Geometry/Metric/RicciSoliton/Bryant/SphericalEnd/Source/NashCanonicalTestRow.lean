/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalRegularChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashSmallTimeTests
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Intrinsic potential tests of the entire physical steady limit

The actual conjugate measures and their regular-part densities in the given measured
limit identify, pointwise on the whole earlier slice, with the canonical kernel.
Consequently every nonnegative bounded continuous potential test satisfies the
Euclidean liminf at each genuine pole. -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hB he in
/-- On the actual earlier slice the integral of an arbitrary bounded potential test
at a recentered pole equals the canonical-kernel integral in soliton coordinates. -/
theorem intrinsic_test_eq_canonical_integral [ConnectedSpace M]
    {a b : ℝ} {K : KernelFunction M} (hK : VolumeControlledKernel G a b K)
    (x : P.flow.SpaceTime) (s : P.times) (hsx : s < x.time)
    (ha : a ≤ s) (hb : (x.time : ℝ) < b) (ψ : BoundedPotentialTest) :
    let t : Iio (0 : ℝ) := ⟨x.time, P.subset x.time.property⟩
    let p := (Φ t).symm ((e t).symm x.point)
    let τ := (x.time : ℝ)-s
    let u := fun y : P.flow.Slice s => P.flow.regularPartHeatKernel x ⟨s,y⟩
    (∫ y, ψ.test (perelmanPotential 4 τ u y) ∂P.flow.kernel s x.time hsx.le x.point) =
      ∫ y, K p t y s * ψ.test (perelmanPotential 4 τ (fun z => K p t z s) y)
        ∂riemannianVolumeMeasure I₄ M (G s) := by
  intro t p τ u
  let r : Iio (0 : ℝ) := ⟨s,P.subset s.property⟩
  let ψr : M ≃ₜ P.flow.Slice s := (Φ r).toHomeomorph.trans (e r)
  let μ := P.flow.kernel s x.time hsx.le x.point
  let m := riemannianVolumeMeasure I₄ M (G s)
  let k := fun y : M => K p t y s
  have hm : μ.map ψr.symm = m.withDensity (fun y => ENNReal.ofReal (k y)) := by
    have hh := map_transition_eq_canonical_density g f H.complete H.steady e he
      hK t ⟨s,hsx⟩ ha hb p
    have ht : Φ t p = (e t).symm x.point := (Φ t).apply_symm_apply _
    rw [ht] at hh
    let z : (P.flow.restrict hdom).Slice t := x.point
    let κ := (P.flow.restrict hdom).kernel r t hsx.le
    change ((κ (e t ((e t).symm z))).map (e r).symm).map (Φ s).symm = _ at hh
    rw [(e t).apply_symm_apply z,Measure.map_map (Φ s).symm.continuous.measurable
      (e r).symm.measurable] at hh
    exact hh
  have hk : Continuous k := by
    apply continuousOn_univ.mp
    exact hK.smooth.continuousOn.comp
      ((continuousOn_const.prodMk continuousOn_const).prodMk
        (continuousOn_const.prodMk continuousOn_id)) (fun _ _ => ⟨ha,hsx,hb.le⟩)
  have hk₀ (y : M) : 0 ≤ k y := hK.nonneg ((t,p),(s,y)) ⟨ha,hsx,hb.le⟩
  let c := H.physicalCanonicalRegularChart hB hdom e he
  have hneg := P.subset s.property
  have ho : (s : ℝ) ∈ c.openTimes :=
    ⟨hneg,mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hneg)⟩
  have heq (y : M) : u (ψr y) = k y := by
    have hd := Subset.antisymm P.subset hdom
    apply Eq.symm
    apply eq_regularPartHeatKernel_of_comap_eq_withDensity (by rw [hd]; exact ordConnected_Iio)
      (fun t ht => ⟨t-1,hdom ((sub_lt_self t zero_lt_one).trans (P.subset ht)),
        by linarith⟩) c x ho hsx hk hk₀ _ y
    exact (ψr.toMeasurableEquiv.map_symm (μ := μ)).symm.trans hm
  have heq' (y : P.flow.Slice s) : u y = k (ψr.symm y) := by
    simpa only [Homeomorph.apply_symm_apply] using heq (ψr.symm y)
  let w := perelmanPotential 4 τ k
  have hw : Measurable w := (Real.measurable_log.comp (hk.measurable.div_const _)).neg
  change (∫ y, ψ.test (perelmanPotential 4 τ u y) ∂μ) = ∫ y, k y * ψ.test (w y) ∂m
  calc
    _ = ∫ y, ψ.test (w (ψr.symm y)) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [w,perelmanPotential,heq']
    _ = ∫ y, ψ.test (w y) ∂μ.map ψr.symm :=
      (integral_map ψr.symm.measurable.aemeasurable
        (ψ.continuous.measurable.comp hw).aestronglyMeasurable).symm
    _ = _ := by
      rw [hm]
      refine (integral_withDensity_eq_integral_toReal_smul (μ := m)
        (f := fun y => ENNReal.ofReal (k y)) (ENNReal.measurable_ofReal.comp hk.measurable)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun y => ψ.test (w y))).trans ?_
      exact integral_congr_ae (Eventually.of_forall fun y => by
        change (ENNReal.ofReal (k y)).toReal * _ = _
        rw [ENNReal.toReal_ofReal (hk₀ y)])

end BryantBlueprint.SmoothCylindricalModel
