/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ModelDensity
import StalkGeneration

/-! # Recover the local comparison data from the two adapted measures -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

set_option maxHeartbeats 1000000 in
-- The two dependent chart families are restricted just once near this pair.
/-- Spanning at the incoming center and separate adapted volumes suffice.
All target charts are chosen only after restricting to the common open. -/
theorem adapted_to_generators : AdaptedToGenerators := by
  intro X Z Y _ _ _ _ _ _ _ _ _ F V _ _ _ _ _ s t _ _ p r e f Q a b E h R S A B
    he hf hn cx cz labels hs ht charts span x z pair
  obtain ⟨U, k, w, hu, hk, hw, hunit⟩ :=
    common_generator p hn (frameOrder e Q) A.ℓ A.d A.equation (x.val pt) (span x) B.ℓ
  let m := A.ℓ * (k * B.ℓ)
  have hm : 0 < m := Nat.mul_pos A.pos (Nat.mul_pos hk B.pos)
  have hz : B.ℓ * (A.ℓ * k) = m :=
    (Nat.mul_comm _ _).trans (Nat.mul_assoc _ _ _)
  have hu' : r (z.val pt) ∈ U := by
    change (z.val ≫ r) pt ∈ U
    rw [← pair]
    exact hu
  obtain ⟨u, rfl⟩ := e.surjective w
  refine ⟨m, U, u, A.patch x (k * B.ℓ) m rfl, B.patch z (A.ℓ * k) m hz, hm, hu',
    fun y _ => ⟨_, inverse_equation (A.equation y) (k * B.ℓ) rfl⟩,
    fun y _ => ⟨_, inverse_equation (B.equation y) (A.ℓ * k) hz⟩, hw, hunit, ?_⟩
  have ax := cx.continuousAt.eventually
    ((A.U (x.val pt)).isOpen.eventually_mem (A.mem (x.val pt)))
  have bz := cz.continuousAt.eventually
    ((B.U (z.val pt)).isOpen.eventually_mem (B.mem (z.val pt)))
  filter_upwards [(continuous_fst.tendsto (x, z)).eventually ax,
    (continuous_snd.tendsto (x, z)).eventually bz] with q hq hq'
  rintro i rfl
  obtain ⟨c⟩ := charts i
  let g := fun j => (a j).val ≫ p
  have ha := A.density p he g (fun _ => rfl) x (k * B.ℓ) m rfl i (hs i) hq c
  have hb := B.density r hf g (fun j => (labels j).symm) z (A.ℓ * k) m hz i (ht i) hq' c
  exact ⟨chartMinor Q c, chartJac c, kltCoefficient E h i, ha.1, c.nonsingular,
    klt_coefficient_pos E h i, ha.2, hb.2⟩

end MMPCheck.Projective
end
