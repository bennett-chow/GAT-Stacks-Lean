/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci

/-! # Separate the shift from the prescribed density in Ricci curvature -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open private fixed_ricci_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci

/-- Keep the signed multiple of the solution metric. Estimating
the whole density Hessian relative to θ would require the metric
upper bound that this step is intended to prove. -/
theorem spatial_relative_lower [T2Space G] [CompactSpace G] [Nontrivial E]
    (θ : Form₂) : SpatialRelativeLower θ := by
  intro ht pt cl h
  obtain ⟨K,hK,base⟩ := fixed_ricci_bound h
  refine ⟨K,hK,?_⟩
  intro l D hl _ u Ω ho po g f law data y v
  have cΩ : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω spatialMAForm manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add,cl,DifferentialForm.exteriorDerivative_sq,zero_add]
  have mg : MetricOfForm g Ω :=
    metricOfPositiveReal11Form_inner J Ω canonicalRealTangentJ_sq ho po
  have mh : MetricOfForm h θ :=
    metricOfPositiveReal11Form_inner J θ canonicalRealTangentJ_sq ht pt
  have d : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x + l * u x + 0) :=
    (f.contMDiff.add (contMDiff_const.mul u.contMDiff)).add contMDiff_const
  have he := ricciFormAt_sub_eq g h Ω θ _ d mg mh cΩ cl (fun x => by
    rw [law,spatialLogMap,sub_add_cancel,add_zero]) y (J y v) v
  rw [FCapacityPotentialRicciFlowProof.form_swap _ y v (J y v),
    manifoldDdc_affine_apply f.contMDiff u.contMDiff l 0 d, neg_neg] at he
  have hr : ricciTensor g y v v = ricciTensor h y v v -
      (manifoldDdc J f f.contMDiff y ![v,J y v] +
        l * manifoldDdc J u u.contMDiff y ![v,J y v]) := by
    rw [ricciTensor_eq_neg_ricciFormAt, ricciTensor_eq_neg_ricciFormAt h]
    linarith only [he]
  change _ ≤ ricciTensor g y v v
  have lower := (abs_le.mp (base y v)).1
  rw [mh y v v] at lower
  rw [hr,mg y v v,mh y v v]
  unfold Ω spatialMAForm
  rw [form_add_apply]
  linarith only [lower,(abs_le.mp (data y v)).2,
    mul_nonneg hl (show 0 ≤ θ y ![v,J y v] by
      rw [← mh y v v]
      exact metric_inner_self_nonneg h y v)]


end MMPCheck.Projective
end
