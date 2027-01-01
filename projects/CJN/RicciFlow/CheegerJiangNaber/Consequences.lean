/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Headlines
import RicciFlow.Geometry.Metric.UniqueTangent
import RicciFlow.Geometry.Manifold.HolderCharts
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Open geometric consequence contracts

These proposition definitions retain the model, smooth structure and pointed
uniqueness conclusions. They do not prove them. A proof of the codimension-two
contracts must assume `2 ≤ n`; a proof of the codimension-four contract must
assume `4 ≤ n`. The positive volume parameter is also a theorem hypothesis.

The circle is the quotient with its intrinsic arc distance, with period β and
radius β/(2π). A spherical quotient carries the descended round Riemannian
distance, not the ambient chord distance. Local Hölder control is the meaning
used in the local-chart proof of Theorem 1.14; the smooth structure itself is
still an explicit output and remains an open dependency.
-/

noncomputable section
open Set MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open scoped MeasureTheory ENNReal NNReal Manifold ContDiff
universe u

namespace CheegerJiangNaber

/-- Theorem 1.14, with a genuine smooth Riemannian manifold as target and local
Hölder estimates in its specified charts. No mere topological-manifold predicate
is substituted for the smooth target. The positive tolerance is quantified
before the constant, as in the source; no uniformity in that tolerance is claimed. -/
def ManifoldComplement (n : ℕ) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsNoncollapsedRicciLimit n v p →
      ∃ S : Set X, CountablyRectifiable (n - 2) S ∧
        μH[((n - 2 : ℕ) : ℝ)] (S ∩ ball p 1) ≤ ENNReal.ofReal C ∧
        ∃ (M : Type u) (_ : TopologicalSpace M)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
          (_ : T2Space M) (_ : SigmaCompactSpace M),
          Nonempty (SmoothRiemannianMetric (𝓡 n) M) ∧
          ∃ e : ↥(Sᶜ) ≃ₜ M, e.HasLocalBiHolderCoordinates (n := n)

/-- Theorem 1.15. The same angle models every tangent at the selected point;
the isometry carries its basepoint to the specified cone vertex. -/
def CodimensionTwoTangentUniqueness (n : ℕ) (v : ℝ) : Prop :=
  ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
    IsNoncollapsedRicciLimit n v p →
    ∃ S : Set X, μH[((n - 2 : ℕ) : ℝ)] S = 0 ∧
      ∀ x ∉ S, ∃ β : ℝ, ∃ hβ : 0 < β, β ≤ 2 * Real.pi ∧
        letI : Fact (0 < β) := ⟨hβ⟩
        HasUniqueTangentModel x (SplitCone.vertex : SplitCone (n - 2) (AddCircle β))

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- An actual smooth presentation satisfying the pointwise Hilbert--Schmidt
norm bound on the Ricci tensor. The existing normalized lower bound is retained
as a compatible part of the same presentation, not a different sequence. -/
def IsTwoSidedRicciLimit (n : ℕ) (v : ℝ) {X : Type u} [MetricSpace X] (p : X) : Prop :=
  ∃ P : NoncollapsedRicciLimitPresentation n v X p, ∀ i (x : (P.manifolds i).M),
    Real.sqrt (Tensor0SBundle.normSq0S (P.manifolds i).metric x 2
      (Curvature.metricRicciAt (P.manifolds i).metric x)) ≤ ((n - 1 : ℕ) : ℝ)

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The canonical spherical-space-form tangent model. The quotient's group is
finite and acts freely by the fields of `RoundSphereQuotient`; the displayed
distance identity pins the metric to the descended round metric. -/
def HasSphericalQuotientTangent {X : Type u} [MetricSpace X] (n : ℕ) (x : X) : Prop :=
  ∃ D : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3,
    let d := riemannianEDistOf D.gQuot
    ∃ (_ : MetricSpace D.Q) (_ : CompactSpace D.Q),
      (∀ a b : D.Q, edist a b = d a b) ∧
      HasUniqueTangentModel x (SplitCone.vertex : SplitCone (n - 4) D.Q)

/-- Theorem 1.16. The singular set is the global classical `(n-1)` stratum.
The tube is taken around its unit-ball localization. The last conclusion follows
the supplied TeX's `a.e. x ∈ X`; the journal instead prints `a.e. x ∈ S`.
These differ by the regular-point model assertion, which must be proved. -/
def TwoSidedRicciStratification (n : ℕ) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsTwoSidedRicciLimit n v p →
      CountablyRectifiable (n - 4) (singularStratum (n - 1) X) ∧
      (∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        μH[(n : ℝ)] (thickening (r : ℝ) (singularStratum (n - 1) X ∩ ball p 1)) ≤
          ENNReal.ofReal (C * (r : ℝ) ^ 4)) ∧
      μH[((n - 4 : ℕ) : ℝ)] (singularStratum (n - 1) X ∩ ball p 1) ≤ ENNReal.ofReal C ∧
      (∀ᵐ x : X ∂μH[((n - 4 : ℕ) : ℝ)], HasSphericalQuotientTangent n x)

end CheegerJiangNaber
