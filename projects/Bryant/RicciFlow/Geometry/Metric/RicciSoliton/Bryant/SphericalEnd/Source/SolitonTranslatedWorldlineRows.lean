/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedPhysicalHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedSourceRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadiusAt
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartKernel

/-! # Visibility of translated original worldlines from positive curvature radius -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Transport
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "Πst" => B.subsequencePairs D.index
local notation "𝒞" => D.correspondence

/-- Strict-past original spatial labels belong to the support of the genuine
terminal-pole law. This fixes one unchanging physical label at different times. -/
def physicalPastLabel (B : PhysicalSourceSlabs R) (j : ℕ) (t : physicalWindow j)
    (ht : (t : ℝ) < 0) (x : S.Space) : (B.supportedPair j).flow.Slice t :=
  (B.supportedPhysicalChart j).slice ⟨t,t.2,ht⟩ x

set_option maxHeartbeats 850000 in
-- The supported and full original slices use different dependent carriers.
/-- Source-row visibility along the actual original closed worldline. A uniform
positive radius at arbitrarily close later good times and a central label within
bounded distance suffice. No bound on the row measure is an input. -/
theorem RadiusAtlas.translated_rows_of_original_worldline
    {σ : ℕ → ℕ} {s : ℝ} (hs : ∀ o : Option ℕ, s ∈ (𝒞).times (Option.map σ o))
    (z : ∀ n, (Πst (some (σ n))).flow.Slice ⟨s, (𝒞).subset_domain (some (σ n)) (hs (some n))⟩)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, s < t ∧ t < s + ε ∧
      ∃ ht : ∀ o : Option ℕ, t ∈ (𝒞).times (Option.map σ o),
        ((𝒞).reindex (Option.map σ)).StrictlyConvergesWithin ht (fun o =>
          (Πst (Option.map σ o)).conjugate.probability
            ⟨t, (𝒞).subset_domain (Option.map σ o) (ht o)⟩) ∧
        ∃ (b : ∀ o : Option ℕ, (Πst (Option.map σ o)).flow.Slice
            ⟨t, (𝒞).subset_domain (Option.map σ o) (ht o)⟩)
          (x : ∀ n, (Πst (some (σ n))).flow.Slice
            ⟨t, (𝒞).subset_domain (some (σ n)) (ht (some n))⟩) (A : ℝ),
          Tendsto (fun n => (𝒞).embedding (some (σ n)) ⟨t,ht (some n)⟩ (b (some n))) atTop
            (𝓝 ((𝒞).embedding none ⟨t,ht none⟩ (b none))) ∧
          ∀ᶠ n in atTop, (x n).val = (z n).val ∧ dist (x n) (b (some n)) ≤ A ∧
            ENNReal.ofReal ρ < curvatureRadius (B.originalSolution (D.index (σ n))) (x n).val t) :
    TranslatedRowBounds ((𝒞).reindex (Option.map σ))
      (fun o => (Πst (Option.map σ o)).conjugate) hs z := by
  apply translatedRowBounds_of_central_label
  intro r hr _
  let C := localKernelLocationConstant 4 1 1
  have hC : 0 < C := localKernelLocationConstant_pos 4 one_pos
  let δ := min ((r / (2*C))^2) (ρ^2/16)
  have hδ : 0 < δ := lt_min (sq_pos_of_pos (div_pos hr (by positivity)))
    (div_pos (sq_pos_of_pos hρ) (by norm_num))
  obtain ⟨t,hst,hδ',ht,hμ,b,x,A,hb,hnear⟩ := hnear δ hδ
  have hgap : t-s ≤ δ := by linarith
  have h1 := hgap.trans (min_le_left _ _)
  have h2 := hgap.trans (min_le_right _ _)
  have hsize : 2*C*Real.sqrt (t-s) ≤ r := by
    have h := Real.sqrt_le_iff.mpr ⟨(div_pos hr (by positivity : 0 < 2*C)).le,h1⟩
    exact (mul_comm (2*C) _).le.trans ((le_div_iff₀ (by positivity : 0 < 2*C)).mp h)
  refine ⟨t,ht,hst,hμ,(Πst none).fullSupport _,b,x,A,hb,?_,?_⟩
  · exact hnear.mono fun n hn => hn.2.1
  filter_upwards [hnear] with n hn
  apply B.half_supported_row_of_original_radius (D.index (σ n)) _ _ hst (z n) (x n) hn.1
    hr hρ hsize (by linarith) hn.2.2

end BryantBlueprint.PhysicalSourceSlabs
