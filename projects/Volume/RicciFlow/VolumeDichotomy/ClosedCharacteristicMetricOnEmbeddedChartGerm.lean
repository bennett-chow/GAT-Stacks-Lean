/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPartialMetricHomothety

/-! # Metric scaling on spatial directions carried by a commuting chart germ -/
noncomputable section
open Function Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M F K X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace X] [ChartedSpace K X]

/-- A metric scaling for an endpoint map in spatial coordinates transfers to the
spacetime endpoint differential on precisely the image of the initial chart tangent.
It suffices that the endpoint diagrams agree on a neighborhood of the initial point. -/
theorem characteristic_metric_on_embedded_chart_germ [IsManifold I ∞ M] [IsManifold J ∞ X]
    (G : SmoothRiemannianMetric J X) (g h : SmoothRiemannianMetric I M)
    (i j : M → X) (Ψ : X → X) (ψ : M → M) (x : M)
    (si : MDifferentiableAt I J i x) (sj : MDifferentiableAt I J j (ψ x))
    (sΨ : MDifferentiableAt J J Ψ (i x)) (sψ : MDifferentiableAt I I ψ x)
    (commute : Ψ ∘ i =ᶠ[𝓝 x] j ∘ ψ) {c : ℝ}
    (source : ∀ u v, G.inner (i x) (mfderiv I J i x u) (mfderiv I J i x v) = g.inner x u v)
    (target : ∀ u v, G.inner (j (ψ x)) (mfderiv I J j (ψ x) u) (mfderiv I J j (ψ x) v) =
      h.inner (ψ x) u v)
    (scale : ∀ u v, h.inner (ψ x) (mfderiv I I ψ x u) (mfderiv I I ψ x v) = c * g.inner x u v)
    (v w : TangentSpace I x) :
    G.inner (Ψ (i x)) (mfderiv J J Ψ (i x) (mfderiv I J i x v))
      (mfderiv J J Ψ (i x) (mfderiv I J i x w)) =
        c * G.inner (i x) (mfderiv I J i x v) (mfderiv I J i x w) := by
  have eq : Ψ (i x) = j (ψ x) := commute.self_of_nhds
  have D := commute.mfderiv_eq (I := I) (I' := J)
  rw [mfderiv_comp x sΨ si,mfderiv_comp x sj sψ] at D
  have vec (u : TangentSpace I x) :
      mfderiv J J Ψ (i x) (mfderiv I J i x u) =
        mfderiv I J j (ψ x) (mfderiv I I ψ x u) := congrArg (fun L => L u) D
  have same {a b : X} (ab : a = b) (v w : TangentSpace J a) (v' w' : TangentSpace J b)
      (vv : v = v') (ww : w = w') : G.inner a v w = G.inner b v' w' := by
    subst b
    rw [vv,ww]
  exact (same eq _ _ _ _ (vec v) (vec w)).trans
    ((target _ _).trans ((scale v w).trans (congrArg (c * ·) (source v w).symm)))

end RicciFlow.VolumeDichotomy
