/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.PolarCoordinates
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # The actual polar map into an open ball -/

noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open polar domain with radial coordinate strictly between zero and R. -/
def polarBallSource (E : Type*) [NormedAddCommGroup E] (R : ℝ) :
    TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo 0 R}, isOpen_Ioo.preimage continuous_snd⟩

/-- The polar map restricted to its actual bounded open source and ball target. -/
def euclideanPolarMapToBall {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (R : ℝ) :
    C^∞⟮(𝓡 n).prod 𝓘(ℝ), polarBallSource E R; 𝓘(ℝ, E),
      (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E)⟯ := by
  let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let f : polarBallSource E R → U := fun q =>
    ⟨euclideanPolarMap (q : Metric.sphere (0 : E) 1 × ℝ), by
    change dist (euclideanPolarMap (q : Metric.sphere (0 : E) 1 × ℝ)) 0 < R
    rw [dist_zero_right, euclideanPolarMap_norm_of_pos q.property.1]
    exact q.property.2⟩
  refine ⟨f, ?_⟩
  apply (ContMDiff.subtypeVal_comp_iff U f).mp
  exact (euclideanPolarMap_smooth (n := n)).comp contMDiff_subtype_val

/-- The underlying map is literally the original Euclidean polar map. -/
theorem euclideanPolarMapToBall_apply {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (R : ℝ) (q : polarBallSource E R) :
    (euclideanPolarMapToBall (n := n) R q : E) =
      euclideanPolarMap (q : Metric.sphere (0 : E) 1 × ℝ) := rfl

/-- Both actual open-subtype derivatives cancel through their canonical
inclusions; the resulting derivative is that of the genuine polar map. -/
theorem euclideanPolarMapToBall_mfderiv {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (R : ℝ) (q : polarBallSource E R) :
    mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) (euclideanPolarMapToBall (n := n) R) q =
      mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) euclideanPolarMap (q : Metric.sphere (0 : E) 1 × ℝ) := by
  rw [← mfderiv_subtypeVal_comp]
  change mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E)
    (fun z : polarBallSource E R => euclideanPolarMap (z : Metric.sphere (0 : E) 1 × ℝ)) q = _
  exact mfderiv_restrict_open _ _ _

end DifferentialGeometry.Geometry.Riemannian
