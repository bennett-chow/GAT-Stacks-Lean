/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorLimitMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorNonnegativePotential

/-! # A measured Euclidean first moment with its true potential on the regular image -/
noncomputable section
open Set Filter MeasureTheory Function Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)


local notation "P" => ofConjugateHeatFlowSupport ν

/-- After an isometric inclusion into Euclidean four-space, the pushed-forward genuine
kernel measure has a nonnegative potential representative with the Nash upper moment bound. -/
theorem ZoomAtlas.ae_euclidean_potential_moment (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ (hs : s < 0) (j : (P).flow.Slice ⟨s,hs.le⟩ → Euc 4), Isometry j →
    let U := j '' A.interiorChartDomain ⟨s,hs.le⟩
    ∃ (b : ℝ) (φ : Euc 4 → ℝ), -E.entropy ≤ b ∧ Measurable φ ∧ (∀ y, 0 ≤ φ y) ∧
      EqOn φ (fun y => embeddedPotential j y + b) U ∧
      ∫⁻ y, ENNReal.ofReal (φ y) ∂(((P).conjugate.probability ⟨s,hs.le⟩).toMeasure.map j) ≤
        ENNReal.ofReal (E.entropy + 2 + b) := by
  classical
  filter_upwards [A.ae_shifted_potential_moment hH,A.ae_euclidean_law hH] with s hmoment hu
  intro hs j hj
  obtain ⟨b₀,_,hb₀⟩ := E.exists_eventual_physical_potential_lower hs
  let b := max b₀ (-E.entropy)
  let U := j '' A.interiorChartDomain ⟨s,hs.le⟩
  let φ := U.indicator (fun y => embeddedPotential j y + b)
  have ho : IsOpen U := (hu hs.le hs j hj).1
  have hφ : Measurable φ := by
    apply measurable_of_restrict_of_restrict_compl ho.measurableSet
    · have he : U.domRestrict φ = fun y : U => embeddedPotential j y + b := by
        funext y
        exact indicator_of_mem y.2 (fun y => embeddedPotential j y + b)
      rw [he]
      have hcont : ContinuousOn (embeddedPotential j) U := fun y hy =>
        (A.embeddedPotential_smoothAt hs j hj y hy).continuousAt.continuousWithinAt
      exact (hcont.domRestrict.add continuous_const).measurable
    · have he : Uᶜ.domRestrict φ = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (show (y : Euc 4) ∉ U from y.2)
          (fun y => embeddedPotential j y + b)
      rw [he]
      exact measurable_const
  have hpos (y : Euc 4) : 0 ≤ φ y := by
    by_cases hy : y ∈ U
    · change 0 ≤ U.indicator _ y
      rw [indicator_of_mem hy]
      dsimp only [b]
      linarith only [A.entropy_le_embeddedPotential hs j hj y hy,le_max_right b₀ (-E.entropy)]
    · exact (indicator_of_notMem hy (fun y => embeddedPotential j y + b)).ge
  refine ⟨b,φ,le_max_right _ _,hφ,hpos,fun y hy => indicator_of_mem hy _,?_⟩
  have hm : Measurable (fun x => ENNReal.ofReal (φ x)) := ENNReal.measurable_ofReal.comp hφ
  rw [lintegral_map hm hj.continuous.measurable]
  apply hmoment hs b (φ ∘ j) (hφ.comp hj.continuous.measurable) (fun x => hpos (j x))
  · intro i hi x
    have hx : (A.chart i).lim.slice ⟨s,interior_subset hi⟩ x ∈ A.interiorChartDomain ⟨s,hs.le⟩ :=
      mem_iUnion.mpr ⟨⟨i,hi⟩,x,rfl⟩
    change U.indicator (fun y => embeddedPotential j y + b)
      (j ((A.chart i).lim.slice ⟨s,interior_subset hi⟩ x)) = A.potential i s x + b
    rw [indicator_of_mem (mem_image_of_mem j hx),A.embeddedPotential_chart i hs hi j hj]
  · filter_upwards [hb₀] with n hn y
    exact (neg_le_neg (le_max_left _ _)).trans (hn y)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
