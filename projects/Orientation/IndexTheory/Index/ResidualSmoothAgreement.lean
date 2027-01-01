import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ResidualSmoothAgreement

/-- Additive completion inclusions preserve the literal quadratic-minus-curvature
residual once its three actual smooth agreements have been supplied. -/
theorem projected_residual
    {R Z V S : Type*} [AddCommGroup R] [AddCommGroup Z]
    [AddCommGroup V] [AddCommGroup S]
    (j : R →+ Z) (i : Z →+ V) (e : S →+ Z) (l : S →+ V)
    (b r d : R) (q c t : S)
    (hb : j b = e q) (hr : j r = e c) (hd : j d = e t)
    (hil : ∀ s, i (e s) = l s) :
    i (j (b - (r + d))) = l (q - (c + t)) := by
  rw [map_sub, map_add, hb, hr, hd, ← map_add, ← map_sub, hil]

/-- The inherited real submodule projection preserves the smooth residual.
Its ambient group and module are supplied once, exactly as stored by the
selected actual closed-range completion. -/
theorem submodule_residual
    {Z V S : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup V] [AddCommGroup S]
    (R : Submodule ℝ Z) (i : Z →+ V) (e : S →+ Z) (l : S →+ V)
    (b r d : R) (q c t : S)
    (hb : (b : Z) = e q) (hr : (r : Z) = e c) (hd : (d : Z) = e t)
    (hil : ∀ s, i (e s) = l s) :
    i ((b - (r + d) : R) : Z) = l (q - (c + t)) := by
  rw [Submodule.coe_sub, Submodule.coe_add, hb, hr, hd, ← map_add, ← map_sub, hil]

/-- The exact diagonal and affine-curvature normalizations turn the smooth
residual into its physical form. -/
theorem normalized_residual
    {S V : Type*} [AddCommGroup S] [AddCommGroup V]
    (l : S →+ V) (p q c t f : S) (hp : p = q) (hf : f = c+t) :
    l (p-(c+t)) = l (q-f) := by rw [hp,hf]

end IndexTheory.Index.ResidualSmoothAgreement
#lint- only unusedArguments simpNF synTaut
