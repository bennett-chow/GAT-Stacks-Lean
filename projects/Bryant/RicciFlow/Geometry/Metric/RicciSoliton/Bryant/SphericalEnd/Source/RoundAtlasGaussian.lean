/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundChartGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundAtlasDomain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.GaussianCenterGerm

/-! # A single signed Gaussian center on the entire open round chart locus -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- The true nonterminal density evaluated in the given geometric round identification. -/
def densityInRoundCoordinates {t : ℝ} (ht : t < 0)
    (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder) (y : RoundCylinder) : ℝ :=
  nonterminalDensity ordConnected_Iic (P).conjugate ⟨⟨t,ht.le⟩,θ.symm y⟩

/-- A single locally constant function on the full-measure open chart union specifies the
signed center of the true density relative to the fixed global axial coordinate. The center
is therefore identical on arbitrary chart overlaps, without a chart connectivity hypothesis. -/
theorem EntropyFlatTangent.ae_round_atlas_gaussian_density
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      let U := ⋃ j, D.roundChartImage ht θ j
      IsOpen U ∧ (∀ᵐ y ∂(@Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
        ((P).conjugate.probability ⟨t, ht.le⟩).toMeasure), y ∈ U) ∧
        ∃ a : U → ℝ, IsLocallyConstant a ∧ ∀ y : U, HasAxialGaussianGerm
          (densityInRoundCoordinates ht θ) (roundDensityCeiling E.entropy t) (-t) y (a y) := by
  classical
  filter_upwards [D.ae_round_chart_domain hfull] with t h
  intro ht θ hθ
  let U := ⋃ j, D.roundChartImage ht θ j
  let C := roundDensityCeiling E.entropy t
  let v := densityInRoundCoordinates ht θ
  obtain ⟨hinter,hopen,hcover⟩ := h ht θ hθ
  have hC : 0 < C := mul_pos (prefactor_pos 4 (neg_pos.mpr ht)) (Real.exp_pos _)
  refine ⟨isOpen_iUnion hopen,hcover,?_⟩
  apply exists_locallyConstant_center_of_gaussian_germs hC.ne' (neg_ne_zero.mpr ht.ne) U
  intro y
  obtain ⟨j,hj⟩ := mem_iUnion.mp y.2
  let φ := (D.chart j).lim
  by_cases hw : t ∈ φ.times
  · let st : φ.times := ⟨t,hw⟩
    let χ := θ ∘ φ.slice st
    change (y : RoundCylinder) ∈ dite (t ∈ φ.times) _ _ at hj
    rw [dite_eq_left hw] at hj
    obtain ⟨x,hx⟩ := hj
    change χ x = (y : RoundCylinder) at hx
    obtain ⟨b,hb,hform⟩ := E.round_chart_gaussian_density B D.strictMono D.setting (D.chart j)
      (hinter j hw) ht θ hθ
    refine ⟨b x,?_⟩
    have hχ := (round_slice_isOpenEmbedding ⟨t,ht⟩ θ hθ).comp
      (φ.isOpenEmbedding_slice_of_leftAccumulation st (isLeftAccumulationTime_Iic ht.le))
    change v =ᶠ[𝓝 (y : RoundCylinder)] fun z => C * Real.exp (-((z.2-b x)^2/(4*(-t))))
    rw [← hx,← hχ.map_nhds_eq x]
    change ∀ᶠ z in 𝓝 x, v (χ z) = C * Real.exp (-(((χ z).2-b x)^2/(4*(-t))))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq b).1 hb x] with z hz
    have hval : v (χ z) = pullFun φ id
        (nonterminalDensity (D.setting.ordConnected_times none) (P).conjugate) (t,z) := by
      simp only [v, densityInRoundCoordinates, SmoothConvergence.pullFun, dite_eq_left hw, id_eq]
      have hid : θ.symm (χ z) = φ.slice st z := θ.symm_apply_apply _
      rw [hid]
      rfl
    rw [hval,← hz]
    exact hform z
  · change (y : RoundCylinder) ∈ dite (t ∈ φ.times) _ _ at hj
    rw [dite_eq_right hw] at hj
    exact hj.elim

end BryantBlueprint
