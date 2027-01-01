import IndexTheory.Bundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! # Canonical normed structures on pullback fibers -/

noncomputable section

namespace Bundle.Pullback

variable {B B' : Type*} {V : B → Type*} (f : B' → B)

@[instance_reducible]
instance normedAddCommGroup [∀ x, NormedAddCommGroup (V x)] (x : B') :
    NormedAddCommGroup ((f *ᵖ V) x) where
  toNorm := inferInstanceAs (Norm (V (f x)))
  toAddCommGroup := inferInstanceAs (AddCommGroup (V (f x)))
  toMetricSpace :=
    let m : MetricSpace ((f *ᵖ V) x) := inferInstanceAs (MetricSpace (V (f x)))
    m.replaceTopology (by rfl)
  dist_eq := by
    intro v w
    exact @NormedAddCommGroup.dist_eq (V (f x)) (inferInstance) v w

@[instance_reducible]
instance normedSpace {𝕜 : Type*} [NormedField 𝕜]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace 𝕜 (V x)] (x : B') :
    NormedSpace 𝕜 ((f *ᵖ V) x) where
  toModule := inferInstanceAs (Module 𝕜 (V (f x)))
  norm_smul_le := by
    intro c v
    exact norm_smul_le (β := V (f x)) c v

end Bundle.Pullback
