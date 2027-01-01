/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPhysicalOrder
import SpatialCenteredGain
import SpatialAffineTail
import SpatialDensityJets

/-! # Interior gain for the physical smoothing sequence -/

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

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open FCapacityPotentialRicciFlow
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "κ" => Fin (Module.finrank ℂ E)
local notation "Met" => SmoothRiemannianMetric I G
local notation "ω" => canonicalFundamentalForm

variable [T2Space G] [CompactSpace G]


open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

omit [T2Space G] in
theorem spatial_physical_gain [Nontrivial E] (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (s l : ℝ) (A : Form₂) (h : Met)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → Met) (u r : ℕ → Sc) :
    SpatialPhysicalGain Ω x e T s l A h D a q δ g u r := by
  unfold SpatialPhysicalGain
  rintro c U hs sub hl chart cl kh hd lim pos tail kg form ratio ⟨N, bound⟩ low
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have comp : IsCompact (closure U) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  let b := Module.finBasis ℝ E
  let F := fun j z => -l * r j (c.symm z) + q (c.symm z) +
    ∑ i, a i * Real.log (δ j + D i (c.symm z))
  obtain ⟨hh, ph, _⟩ := native_disc_class_bounds h isCompact_univ kh
  have olds := spatial_affine_tail (c.symm : E → G) U δ r (fun j => (hd j).1) lim tail
  have jets (m : ℕ) := spatial_density_jets x.val b U (ω h) D a q δ l r m
    isOpen_ball comp sub hh ph hd pos olds
  have eq (j : ℕ) (z : E) (_ : z ∈ U) :
      volumeRatio (ω (g j)) (ω h) (c.symm z) = Real.exp (F j z + l * u j (c.symm z)) := by
    rw [ratio]
    congr 1
    dsimp [F]
    ring
  obtain ⟨K,hK⟩ := (jets 0).exists
  obtain ⟨m,hm⟩ := comp.bddBelow_image (f := spatialLogVolume x.val b (ω h))
    (fun z hz => (spatial_reference_jet x.val b (ω h) hh ph z
      (sub hz)).continuousAt.continuousWithinAt)
  have cap (j : ℕ) (z : E) (hz : z ∈ U) :
      volumeRatio (ω (g j)) (ω h) (c.symm z) ≤ Real.exp (K - m + l * N) := by
    rw [eq j z hz, Real.exp_le_exp]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (bound j _)) hl)
    have up : |F j z + spatialLogVolume x.val b (ω h) z| ≤ K := (hK j).2.1 z hz
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (hm ⟨z,subset_closure hz,rfl⟩)).trans
      ((le_abs_self _).trans up))
  obtain ⟨R,hR,hb,ord⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.mpr fun i => eventually_ge_atTop ‖b i‖).and
      (spatial_physical_order x.val U h g comp sub kh kg low ⟨_,cap⟩))).exists
  apply spatial_family_gain Ω x e T s l u hs (subset_closure.trans sub) hl chart
  intro k
  obtain ⟨C,hc,cn,hf,hA⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop N).and
    ((jets (k + 3)).and (spatial_background_jets x.val U A (ω h) δ (k + 3)
      isOpen_ball comp sub hd)))).exists
  refine ⟨b,R,C,hR,hb,hc,fun j => ?_⟩
  obtain ⟨hg,pg,_⟩ := native_disc_class_bounds (g j) isCompact_univ (kg j)
  have ch : IsClosedReal11 (ω h) := ⟨kh.2,hh⟩
  have closed := closed_add _ _ cl (closed_smul (δ j) (ω h) ch)
  exact ⟨ω h, A + δ j • ω h, ω (g j), F j, hh, ph, closed.2, closed.1, hg, pg, form j,
    eq j, hf j, hA j, ord j, fun z _ => (bound j (c.symm z)).trans cn⟩


end MMPCheck.Projective
end
