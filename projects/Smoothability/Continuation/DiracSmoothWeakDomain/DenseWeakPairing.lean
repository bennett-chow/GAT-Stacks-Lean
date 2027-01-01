import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.DenseEmbedding

/-! A weak pairing equation can be tested on any dense family. -/
namespace Smoothability.DiracSmoothWeakDomain

variable {𝕜 S V H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Equality of the two continuous weak pairings is determined on a dense test family.
The smooth restrictions are explicit, so this also compares independently defined test maps. -/
theorem weak_pairing_iff_dense (e : S → V) (he : DenseRange e)
    (A : V →L[𝕜] H) (j : V →L[𝕜] K) (a : S → H) (q : S → K)
    (ha : ∀ s, A (e s) = a s) (hq : ∀ s, j (e s) = q s) (x : H) (y : K) :
    (∀ s, inner 𝕜 (a s) x = inner 𝕜 (q s) y) ↔
      ∀ v, inner 𝕜 (A v) x = inner 𝕜 (j v) y := by
  constructor
  · intro h
    apply congrFun (he.equalizer (A.continuous.inner continuous_const)
      (j.continuous.inner continuous_const) ?_)
    funext s
    simpa only [Function.comp_apply, ha, hq] using h s
  · intro h s
    simpa only [ha, hq] using h (e s)

end Smoothability.DiracSmoothWeakDomain
