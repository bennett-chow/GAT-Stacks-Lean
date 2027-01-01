/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyScaleScaling
import RicciFlow.Bamler.Entropy.ZeroDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A dimensional continuous entropy scale on the original flow

The canonical Euclidean model is fixed before the continuous scale and all
source geometry. In positive dimension this specializes the physical-scale
theorem. In dimension zero the actual supplied-kernel Nash entropy vanishes,
so the constant scale one half works. No zero-dimensional kernel construction
or inference from flat curvature is used in the primary theorem.

The source is Bamler I Theorem 10.4, arXiv:2008.07093v3. This formulation uses
compact connected manifolds with the standard Euclidean model in each
dimension. Transport from an independently specified model is a separate API.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Regularity
universe u

/-- A jointly continuous dimensional scale, strictly between zero and one,
is chosen before every original compact connected source manifold, flow,
kernel and physical scale. The curvature cylinder uses the terminal open
ball and the closed past interval. Both entropies retain the original kernel.
The statement includes dimension zero via the actual zero-entropy identity. -/
theorem exists_canonical_continuous_entropy_small_scale (n : ℕ) :
    ∃ δ : C((Ioi (0 : ℝ)) × ℝ, ℝ),
      (∀ p, δ p ∈ Ioo 0 1) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
        (J : Set ℝ),
        RicciFlow.Geometry.Flow.IsRicciFlowOn g J →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn g J K →
        ∀ (ε : Ioi (0 : ℝ)) (Y : ℝ) (x : M) (t r : ℝ),
          0 < r → Icc (t - r ^ 2) t ⊆ J →
          (∀ q ∈ Icc (t - r ^ 2) t,
            ∀ y ∈ riemannianBallOf (g t) x r,
              curvDerivNorm 0 (g q) y ≤ (r ^ 2)⁻¹) →
          -Y ≤ pointedNashEntropy g K (t - r ^ 2) t x →
          -(ε : ℝ) ≤ pointedNashEntropy g K (t - δ (ε, Y) * r ^ 2) t x := by
  by_cases hn : 0 < n
  · let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
    exact exists_continuous_entropy_small_scale.{u, 0, 0}
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    refine ⟨ContinuousMap.const _ (1 / 2 : ℝ), ?_, ?_⟩
    · intro p
      norm_num
    · intro M _ _ _ _ _ _ g J _ K hK ε Y x t r hr hwindow _ _
      change -(ε : ℝ) ≤ pointedNashEntropy g K (t - (1 / 2) * r ^ 2) t x
      have hgap : t - (1 / 2) * r ^ 2 < t := by
        nlinarith [sq_pos_of_pos hr]
      have hsmall : Icc (t - (1 / 2) * r ^ 2) t ⊆ J := by
        intro q hq
        apply hwindow
        exact ⟨by nlinarith [sq_nonneg r, hq.1], hq.2⟩
      rw [pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero hK
        (by simp only [finrank_euclideanSpace_fin]) hgap hsmall x]
      exact neg_nonpos.mpr ε.property.le

end RicciFlow.Bamler.Regularity
