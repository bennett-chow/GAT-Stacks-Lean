/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSimultaneous

/-! # The smooth global limit of the same subsequence -/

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

open IsManifold Manifold

/-- Uniqueness of pointwise limits supplies the overlap identity.
The representative is smooth in the original real manifold structure. -/
theorem spatial_glue_limit {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (u : ℕ → Sc) :
    SpatialGlueLimit x r u := by
  unfold SpatialGlueLimit
  intro c U p sub cov jets
  let F := fun i j => u j ∘ p i
  have hc (i) : c i ∈ maximalAtlas I ∞ G := chart_mem_maximalAtlas (x i)
  have op (i) : IsOpen (U i) := isOpen_ball
  have reg (i j) : ContDiffOn ℝ ∞ (F i j) (U i) := by
    intro y hy
    have d : ContDiffAt ℝ ∞ (F i j) y := contMDiffAt_iff_contDiffAt.mp
      ((u j).contMDiff.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas
        (hc i) (sub i hy)))
    exact d.contDiffWithinAt
  obtain ⟨φ,f,hφ,conv⟩ := spatial_simultaneous U F op reg (by
    intro i k
    obtain ⟨C,hC,h⟩ := jets k
    exact ⟨C,zero_le_one.trans hC,h.mono fun _ h' => h' i⟩)
  have loc (i) (w) (hw : w ∈ U i) :
      Tendsto (fun j => u (φ j) (p i w)) atTop (𝓝 (f i w)) :=
    (tendstoUniformlyOn_of_cPConvergence
      ((conv i).2 {w} isCompact_singleton (singleton_subset_iff.mpr hw) 0)).tendsto_at
        (mem_singleton _)
  have existsLimit (y : G) : ∃ a : ℝ, Tendsto (fun j => u (φ j) y) atTop (𝓝 a) := by
    obtain ⟨i,w,hw,rfl⟩ := cov y
    exact ⟨_,loc i w hw⟩
  choose v lim using existsLimit
  have eq (i) : EqOn (v ∘ p i) (f i) (U i) :=
    fun w hw => tendsto_nhds_unique (lim _) (loc i w hw)
  have smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
    intro y
    obtain ⟨i,w,hw,rfl⟩ := cov y
    have hs := (c i).map_target (sub i hw)
    have he : c i (p i w) ∈ U i := by
      rw [show c i (p i w) = w from (c i).right_inv (sub i hw)]
      exact hw
    have d : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f i) (c i (p i w)) :=
      contMDiffAt_iff_contDiffAt.mpr ((conv i).1.contDiffAt ((op i).mem_nhds he))
    apply (d.comp (p i w) (contMDiffAt_of_mem_maximalAtlas (hc i) hs)).congr_of_eventuallyEq
    filter_upwards [(c i).open_source.mem_nhds hs,
      ((c i).continuousAt hs).eventually ((op i).mem_nhds he)] with a ha hb
    exact (congrArg v ((c i).left_inv ha)).symm.trans (eq i hb)
  exact ⟨φ,⟨v,smooth⟩,hφ,lim,fun i =>
    (conv i).2.congr (op i) (fun _ _ _ => rfl) (eq i)⟩


end MMPCheck.Projective
end
