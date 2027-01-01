/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CoveringNashLocalIsometry

/-! # Equivariance of supplied compact evolving heat kernels

This is a consequence of heat uniqueness and ordinary Riemannian volume,
not an extra hypothesis on the supplied kernel.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

/-- A timewise isometric smooth involution acts simultaneously on both poles
of the actual supplied kernel. -/
theorem IsEvolvingHeatKernel.equivariance_of_isometric_involution
    {g : ℝ → SmoothRiemannianMetric I N} {K : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {d : N → N} (hd : IsLocalDiffeomorph I I ∞ d) (hinv : Function.Involutive d)
    (hmetric : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (g r).inner y v w =
        (g r).inner (d y) (mfderiv I I d y v) (mfderiv I I d y w)) (q y : N) :
    K (d q) t (d y) s = K q t y s := by
  apply le_antisymm
  · have hh := RicciFlow.Bamler.Entropy.kernel_density_le_pullback_of_timewise_local_isometry
      hK hK has hst htb hd hmetric (d q) (d y)
    rw [hinv q, hinv y] at hh
    exact hh
  · exact RicciFlow.Bamler.Entropy.kernel_density_le_pullback_of_timewise_local_isometry
      hK hK has hst htb hd hmetric q y

end RicciFlow.Analysis.Heat.Evolving
