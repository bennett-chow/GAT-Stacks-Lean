import Continuation.DiracHeat.Analysis.WeakEnergyEigenspace

/-! The transpose equation of the original weak energy eigenvector. -/
noncomputable section
namespace ContinuousLinearMap
variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Real weak energy rates give the genuine transpose test equation. -/
theorem weakEnergyEigenspace_transpose (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (r : ℝ) (u : weakEnergyEigenspace i D r) (v : V) :
    inner 𝕜 (D v) (D u) = inner 𝕜 (i v) ((r : 𝕜) • i u) := by
  have h := congrArg (starRingEnd 𝕜) (u.property v)
  simp only [map_mul, RCLike.conj_ofReal, inner_conj_symm] at h
  exact h.trans (inner_smul_right (𝕜 := 𝕜) (i v) (i u) (r : 𝕜)).symm
end ContinuousLinearMap
