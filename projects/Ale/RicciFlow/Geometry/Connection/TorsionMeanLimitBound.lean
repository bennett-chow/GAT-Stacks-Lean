/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.BilinearCoordinatesNorm
import RicciFlow.Geometry.Hodge.FrameTorsionProjection

/-! # The actual limiting bracket retains the uniform torsion bound

The bracket is the limit of the negative genuine torsion means in the actual
orthonormal coframes. Mean projection and Euclidean transport lose no factor.
-/

noncomputable section
open Bundle Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A uniform full torsion bound passes with constant one to the same
limiting negative torsion mean. The mean is the actual scalar Hilbert
projection; no separate bound on an arbitrary bracket is assumed. -/
theorem norm_torsion_mean_limit_le
    (g : ℕ → SmoothRiemannianMetric I M)
    (D : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (hD : ∀ n i x, D n (X n i) x = 0) (b : M)
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hlim : Tendsto
      (fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
          (frameTorsionForm (g n) (X n)) b)) atTop (𝓝 B))
    {t : ℝ} (ht : ∀ n x, orderedTorsionNorm (g n) (D n) (X n) x ≤ t) :
    ‖B‖ ≤ t := by
  apply le_of_tendsto hlim.norm
  apply Filter.Eventually.of_forall
  intro n
  rw [norm_neg]
  exact (norm_metricFrameBilinearCoordinates_le_orderedBilinearNorm
    (g n) (X n) (hframe n) (horth n) b _).trans
      (orderedBilinearNorm_torsionMeanProjection_le
        (g n) (D n) (X n) (hframe n) (horth n) (hD n) (ht n) b)

end DifferentialGeometry
