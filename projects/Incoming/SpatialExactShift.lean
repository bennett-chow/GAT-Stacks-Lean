/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMakeSequence
import SpatialGlueLimit
import SpatialChartLimit

/-! # Exact positive exponential equation on the original class -/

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

open DifferentialGeometry.CheegerGromovCompactness

/-- The smooth representative is positive by the uniform chart
bound. Evaluate the determinant on this same limit and use the
pointwise convergence of the shifted log equation. -/
theorem spatial_exact_shift [Nontrivial E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (θ : Form₂) (l : ℝ) (z : Sc) : SpatialExactShift θ l z := by
  intro ht pt cl hl
  obtain ⟨N,x,r,hr,cov⟩ := native_ball_atlas E G
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  have sub (i) : U i ⊆ (c i).target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by
      linarith [(hr i).1] : r i ≤ 3 * r i)).trans (hr i).2)
  obtain ⟨u,po,err,⟨R,hR,ord⟩,jets⟩ := spatial_make_sequence x r θ l z hr cov ht pt cl hl
  obtain ⟨φ,v,hφ,lim,chart⟩ := spatial_glue_limit x r u sub cov jets
  have out (y : G) : PosAt (spatialMAForm θ v) y ∧
      Tendsto (fun j => volumeRatio (spatialMAForm θ (u (φ j))) θ y) atTop
        (𝓝 (volumeRatio (spatialMAForm θ v) θ y)) := by
    obtain ⟨i,w,hw,rfl⟩ := cov y
    exact spatial_chart_limit (x i) (U i) θ (u ∘ φ) v isOpen_ball (sub i) ht pt cl
      (fun j => po (φ j)) ⟨R,hR,fun j => ord (φ j) i⟩ (chart i) w hw
  refine ⟨v,fun y => (out y).1,?_⟩
  intro y
  have e := ((err y).comp hφ.tendsto_atTop).add
    ((tendsto_const_nhds (x := l)).mul (lim y))
  rw [add_comm (l * v y)]
  apply tendsto_nhds_unique (out y).2
  refine e.rexp.congr fun j => ?_
  change Real.exp (spatialLogMap θ l (u (φ j)) y + l * u (φ j) y) = _
  have ho := isReal11_add ht (isReal11_manifoldDdc (u (φ j)).contMDiff)
  rw [spatialLogMap,sub_add_cancel]
  exact Real.exp_log (volumeRatio_pos ho (po _ y) ht (pt y))


end MMPCheck.Projective
end
