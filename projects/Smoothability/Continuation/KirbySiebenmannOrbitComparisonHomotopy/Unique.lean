import Continuation.KirbySiebenmannOrbitComparisonHomotopy.Joined

/-! Every fiber of the joined comparison, in a specified TOP frame, is exactly EH. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "T[" n "]" => TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F
local notation "H[" n "]" => simplexPLSubgroup F n

/-- Above a specified TOP frame, a point in the joined space has one and only one
coordinate in the original homogeneous PL space. The proof uses the actual common
right multiplier in the equality of the two original PL orbits. -/
theorem joinedFrameCoordinate_unique (n : SimplexCategory) (a : Fin (n.len + 1) → T[n])
    (z : (joinedFrameSpace F).obj (op n))
    (he : QuotientGroup.mk (s := homogeneousRightSubgroup n.len H[n]) a =
      (joinedFrameProjection F).app (op n) z) :
    ∃! b : Fin (n.len + 1) → H[n], joinedFrameCoordinate F n a b = z := by
  obtain ⟨c, q⟩ := z
  revert he
  refine QuotientGroup.induction_on q fun d he => ?_
  change Fin (n.len + 1) → T[n] at c
  change Fin (n.len + 1) → H[n] at d
  let e (i : Fin (n.len + 1)) : T[n] := c i * (d i).val
  obtain ⟨h, hh, he⟩ := (homogeneous_orbit_eq_iff n.len H[n] a e).mp he
  let t : H[n] := ⟨h, hh⟩
  let b (i : Fin (n.len + 1)) : H[n] := d i * t⁻¹
  have hc (i : Fin (n.len + 1)) : a i * (b i).val⁻¹ = c i := by
    change a i * ((d i).val * h⁻¹)⁻¹ = c i
    rw [mul_inv_rev, inv_inv, ← mul_assoc, ← he]
    exact mul_inv_cancel_right (c i) (d i).val
  have hb : joinedFrameCoordinate F n a b = (c, QuotientGroup.mk d) := by
    apply Prod.ext (funext hc)
    apply (homogeneous_orbit_eq_iff n.len (⊤ : Subgroup H[n]) b d).mpr
    exact ⟨t, trivial, fun i => (inv_mul_cancel_right (d i) t).symm⟩
  refine ⟨b, hb, fun l hl => ?_⟩
  funext i
  apply Subtype.ext
  have h := congrArg (fun z : (joinedFrameSpace F).obj (op n) => z.1 i) (hl.trans hb.symm)
  exact inv_injective (mul_left_cancel (show a i * (l i).val⁻¹ = a i * (b i).val⁻¹ from h))

end Smoothability.TopologicalHomeomorphismFamily
