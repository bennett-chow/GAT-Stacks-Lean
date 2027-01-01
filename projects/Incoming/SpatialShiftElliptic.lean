/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftSchwarz
import SpatialRelativeLower
import SpatialPotentialCap

/-! # Two-sided ellipticity in the fixed positive class -/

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

open private static_metric from OriginalStaticSchwarzSources
open Manifold

/-- Compare the same pair of metrics in the Schwarz estimate,
the Ricci formula and the determinant bound. -/
theorem spatial_shift_elliptic [Nontrivial E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (θ : Form₂) (l D C : ℝ) : SpatialShiftElliptic θ l D C := by
  intro ht pt hc hl hd
  let q := metricOfPositiveReal11Form J θ canonicalRealTangentJ_sq ht pt
  obtain ⟨hq,_⟩ := static_metric θ ht pt hc
  obtain ⟨K,hk,low⟩ := spatial_relative_lower θ ht pt hc
  obtain ⟨P,A,hp,ha,hsch⟩ := spatial_shift_schwarz q l (K + D) hq hl.le (add_nonneg hk hd)
  obtain ⟨B,hB,hbound⟩ := native_fixed_ellipticity θ θ ht pt ht pt P A (Real.exp (2 * C))
    hp ha (Real.exp_pos _).le
  refine ⟨B,hB,?_⟩
  intro u Ω po f law cap ddc
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
  have hr := low l D hl.le hd u ho po f law ddc
  have hS (y) : volumeRatio Ω θ y ≤ Real.exp (2 * C) :=
    (spatial_potential_cap θ l u C ht pt hl po (fun z => (law z) ▸ cap z) y).2
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω spatialMAForm manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add,hc,DifferentialForm.exteriorDerivative_sq,zero_add]
  obtain ⟨hg,he⟩ := static_metric Ω ho po hclosed
  have hpot : SchwarzPotential.Potential g θ u := by
    refine ⟨canonicalDC u,canonicalDC_apply u,?_⟩
    rw [he]
    unfold Ω spatialMAForm manifoldDdc
    rw [eq_manifoldDc_of_apply J u.contMDiff (canonicalDC_apply u)]
  have hqv (y : G) (v : TangentSpace I y) : q.inner y v v = θ y ![v,J y v] :=
    metricOfPositiveReal11Form_inner J θ canonicalRealTangentJ_sq ht pt y v v
  have hgv (y : G) (v : TangentSpace I y) : g.inner y v v = Ω y ![v,J y v] :=
    metricOfPositiveReal11Form_inner J Ω canonicalRealTangentJ_sq ho po y v v
  have hΔ (y : G) : ΔG g u y ≤ 2 * (Module.finrank ℂ E : ℝ) - 2 * energy g q id y := by
    have htr := SchwarzPotential.energy_mul_le_complexTrace g q id θ ht 1 y (by
      intro v
      simp only [SchwarzPotential.pullbackValue,id_eq,mfderiv_id,one_mul,
        ContinuousLinearMap.id_apply]
      exact (hqv y v).le)
    rw [SchwarzPotential.differentialContract.2.2 g θ u hg ht hpot y]
    rw [one_mul] at htr
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left htr (by norm_num)) _
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty u.contMDiff.continuous.continuousOn
  have hm (y : G) : u b ≤ u y := hb (mem_univ y)
  exact (hbound u (u b) hm ⟨b,rfl⟩ ho po hS (by
    intro y v
    change θ y ![v,J y v] ≤ A * Real.exp (P * (u y - u b)) * Ω y ![v,J y v]
    rw [← hqv y v,← hgv y v]
    exact hsch g u (u b) hg hr hm hΔ y v)).2


end MMPCheck.Projective
end
