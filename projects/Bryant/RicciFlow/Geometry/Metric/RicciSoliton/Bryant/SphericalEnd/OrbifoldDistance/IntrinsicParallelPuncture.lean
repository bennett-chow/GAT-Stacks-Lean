/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.OpenModelForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ParallelPuncture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric

/-! # A punctured parallel field forces regularity of an orbifold center

Bamler–Chow–Deng–Ma–Zhang, Proposition 3.1, use the absence of isolated
orbifold points on a split limit. This formulation only asks for a lift
of the parallel direction on the punctured uniformizer. The value assigned
to the field at the center plays no role in the parallel equation.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X]

/-- An invariant nonvanishing parallel direction on the punctured chart of
a smooth connection excludes isotropy, even when the direction has been
defined arbitrarily at the center. -/
theorem Chart.subsingleton_of_punctured_parallel_lift (c : Chart X)
    (D : CovariantDerivative model V (TangentSpace model : c.Domain → Type _))
    (hD : D.ContMDiffCovariantDerivative ∞) (σ : (x : c.Domain) → TangentSpace model x)
    (hs : ∀ x : c.Domain, x.val ≠ 0 →
      ContMDiffAt model (ModelWithCorners.prod model model) 1 (T% σ) x)
    (hp : ∀ x : c.Domain, x.val ≠ 0 → D σ x = 0)
    (hn : ∀ x : c.Domain, x.val ≠ 0 → σ x ≠ 0)
    (he : ∀ γ : c.group, ∀ x : c.Domain, x.val ≠ 0 →
      σ (c.move γ.val x) = γ.val (σ x)) : Subsingleton c.group := by
  let U := ballOpen c.radius
  let W : V → V := Function.extend Subtype.val (fun q : c.Domain => (σ q : V)) 0
  let A := openModelConnectionForm U c.origin D
  let Γ : V → V →L[ℝ] V →L[ℝ] V := Function.extend Subtype.val A 0
  have hw (q : c.Domain) : W q = σ q := Subtype.val_injective.extend_apply _ _ q
  have ha (q : c.Domain) : Γ q = A q := Subtype.val_injective.extend_apply _ _ q
  have hc : ContinuousAt Γ (c.origin : V) := by
    apply (U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp
    have eqn : Γ ∘ (Subtype.val : U → V) = A := funext ha
    exact eqn.symm ▸ (contMDiffAt_openModelConnectionForm U c.origin D hD c.origin).continuousAt
  apply c.subsingleton_of_punctured_parallel_equation W Γ hc c.radius_pos
  · intro z hz hR
    let q : c.Domain := ⟨z, by simpa only [ballOpen, TopologicalSpace.Opens.mem_mk, Metric.mem_ball,
      dist_zero_right] using hR⟩
    have hd : DifferentiableAt ℝ W z :=
      (contDiffAt_extend_openModelField U σ q (hs q hz)).differentiableAt (by simp)
    have hp' : D (fun y : U => W y) q = 0 := by
      have heq : (fun y : U => W y) = σ := funext hw
      rw [heq, hp q hz]
    refine ⟨?_, ?_⟩
    · change W q ≠ 0
      rw [hw]
      exact hn q hz
    · have h := fderiv_eq_neg_openModelConnectionForm U c.origin D W q hd hp'
      change fderiv ℝ W z = -(A q).flip (W z) at h
      have hg : Γ z = A q := ha q
      rw [hg, ← h]
      exact hd.hasFDerivAt
  · intro γ z hz hR
    let q : c.Domain := ⟨z, by simpa only [ballOpen, TopologicalSpace.Opens.mem_mk, Metric.mem_ball,
      dist_zero_right] using hR⟩
    exact (hw (c.move γ.val q)).trans ((he γ q hz).trans (congrArg γ.val (hw q).symm))

/-- A parallel direction for the actual Levi-Civita connection of the
orbifold metric on a punctured invariant lift forces the point to be regular. -/
theorem RiemannianMetric.regular_of_punctured_parallel_lift {A : Atlas X}
    (g : RiemannianMetric A) (p : X) (σ : (x : (A.chart p).Domain) → TangentSpace model x)
    (hs : ∀ x : (A.chart p).Domain, x.val ≠ 0 →
      ContMDiffAt model (ModelWithCorners.prod model model) 1 (T% σ) x)
    (hp : ∀ x : (A.chart p).Domain, x.val ≠ 0 → LeviCivita (g.lift p) σ x = 0)
    (hn : ∀ x : (A.chart p).Domain, x.val ≠ 0 → σ x ≠ 0)
    (he : ∀ γ : (A.chart p).group, ∀ x : (A.chart p).Domain, x.val ≠ 0 →
      σ ((A.chart p).move γ.val x) = γ.val (σ x)) : A.Regular p :=
  (A.chart p).subsingleton_of_punctured_parallel_lift (LeviCivita (g.lift p)) inferInstance
    σ hs hp hn he

end BryantOrbifold
