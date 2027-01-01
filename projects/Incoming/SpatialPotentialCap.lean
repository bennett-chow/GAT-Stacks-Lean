/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs

/-! # Bounds from the two extrema of the potential -/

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

/-- Compare the two positive forms only at extrema of u. The
shift controls the constant mode without any normalization of u. -/
theorem spatial_potential_cap [CompactSpace G] [Nonempty G]
    (θ : Form₂) (l : ℝ) (u : Sc) (C : ℝ) : SpatialPotentialCap θ l u C := by
  intro ht pt hl po bound y
  let Ω := spatialMAForm θ u
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have diag (x : G) : volumeRatio θ θ x = 1 :=
    ((pointwise_scaling E G θ θ θ x 1 one_pos).2.2 ht (pt x)).1
  have upper : u y ≤ C / l := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      u.contMDiff.continuous.continuousOn
    have h : SemiposAt (θ - Ω) x := by
      intro v
      have hm := manifoldDdc_nonpos_of_isLocalMax E G _ u.contMDiff x
        (hx.isLocalMax univ_mem) v
      unfold Ω spatialMAForm
      rw [form_sub_apply, form_add_apply]
      linarith only [hm]
    have hv := (form_trace_volume E G Ω θ θ θ x ho ht ht ht (po x) (pt x) (pt x)).2.1 h
    rw [diag] at hv
    have hv' := Real.log_nonpos (volumeRatio_pos ho (po x) ht (pt x)).le hv
    have h₁ := (abs_le.mp (bound x)).1
    unfold spatialLogMap at h₁
    exact (hx (mem_univ y)).trans ((le_div_iff₀ hl).mpr (by
      unfold Ω at hv'
      linarith only [hv',h₁]))
  have lower : -u y ≤ C / l := by
    have d : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => u x + (-2) * u x + 0) :=
      (u.contMDiff.add (contMDiff_const.mul u.contMDiff)).add contMDiff_const
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty d.continuous.continuousOn
    have h : SemiposAt (Ω - θ) x := by
      intro v
      have hm := manifoldDdc_nonpos_of_isLocalMax E G _ d x (hx.isLocalMax univ_mem) v
      rw [manifoldDdc_affine_apply u.contMDiff u.contMDiff (-2) 0 d] at hm
      unfold Ω spatialMAForm
      rw [form_sub_apply, form_add_apply]
      linarith only [hm]
    have hv := (form_trace_volume E G θ Ω θ θ x ht ho ht ht (pt x) (po x) (pt x)).2.1 h
    rw [diag] at hv
    have hv' := Real.log_nonneg hv
    have h₂ := (abs_le.mp (bound x)).2
    unfold spatialLogMap at h₂
    have hx' : u y + (-2) * u y + 0 ≤ u x + (-2) * u x + 0 := hx (mem_univ y)
    apply le_trans (b := -u x) (by linarith only [hx'])
    exact (le_div_iff₀ hl).mpr (by
      unfold Ω at hv'
      linarith only [hv',h₂])
  refine ⟨abs_le.mpr ⟨neg_le.mp lower,upper⟩,?_⟩
  apply (Real.log_le_iff_le_exp (volumeRatio_pos ho (po y) ht (pt y))).mp
  have h₂ := (abs_le.mp (bound y)).2
  unfold spatialLogMap at h₂
  unfold Ω
  linarith only [h₂,(le_div_iff₀ hl).mp upper]


end MMPCheck.Projective
end
