import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderLine

/-! The shrinking cylinder from an intrinsic line, at geometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.Book

open Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

private local instance lineCylinderSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
universe u uE uH

section Three

variable (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem book_round_cylinder_of_line {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (horientable : Nonempty (TangentOrientationSection F.M))
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s t : ℝ, riemannianEDistOf (F.S.family.metric t₀) (γ s) (γ t) =
      ENNReal.ofReal |s - t|) :
    ∃ T : ℝ, 0 < T ∧ ∃ d : Cylinder ≃ₘ⟮CI, ThreeModel⟯ F.M,
      ∀ t : ℝ, t ≤ 0 → ∀ (y : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
        (F.S.family.metric t).inner (d (y, s))
          (mfderiv CI ThreeModel d (y, s) (v, a))
          (mfderiv CI ThreeModel d (y, s) (w, b)) =
          (2 * (T - t)) * (gS).inner y v w + a * b := by
  exact ancientKappa_cylinder_of_intrinsic_line F hF horientable ht₀ γ hline

#print axioms book_round_cylinder_of_line

end Three
end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.Book
end
