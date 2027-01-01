import RicciFlow.CheegerNaber2015.FourManifold.BoundedQuotient.Catalogue
import RicciFlow.CheegerNaber2015.FourManifold.AnnularRigidity.Uniqueness

/-! Uniform orthogonal conjugacy for all bounded-order round observations of a marked ball. -/
noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "O" => V ≃ₗᵢ[ℝ] V
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- At a precision depending only on the order ceiling, any two spherical quotients
approximating the same marked source two-ball have orthogonally conjugate deck groups. -/
theorem exists_unique_marked_quotient_of_bounded_order (N : ℕ) :
    ∃ θ > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
      (p : M) (Q D : RoundSphereQuotient.{0,0} V 3), Nat.card Q.Γ ≤ N → Nat.card D.Γ ≤ N →
      HasRoundQuotientApproximation g hg p Q 2 θ → HasRoundQuotientApproximation g hg p D 2 θ →
      ∃ U : O, Q.ρ.range.map (MulAut.conj U).toMonoidHom = D.ρ.range := by
  obtain ⟨models,_,hcov⟩ := exists_finite_marked_quotient_models_of_bounded_order N
  obtain ⟨θ,hθ,H⟩ := exists_unique_marked_quotient_in_catalogue models
  refine ⟨θ,hθ,?_⟩
  intro M _ _ _ _ _ _ g hg p Q D hQ hD hq hd
  obtain ⟨A,hA,hQA⟩ := hcov Q hQ
  obtain ⟨B,hB,hDB⟩ := hcov D hD
  obtain ⟨U,hU⟩ := H M g hg p A B hA hB
    (HasRoundQuotientApproximation.of_marked_isometry hq hQA)
    (HasRoundQuotientApproximation.of_marked_isometry hd hDB)
  let := deckFintype A
  let := deckFintype B
  obtain ⟨F,hF⟩ := exists_orbit_isometry_of_orthogonal_conjugation A.ρ.range B.ρ.range U hU
  have hAB : HasMarkedQuotientIsometry A B := ⟨F,by rw [hF,map_zero]⟩
  obtain ⟨T,hT,_⟩ := ((hQA.trans hAB).trans hDB.symm).exists_conjugacy
  exact ⟨T,hT⟩

end DifferentialGeometry.FourManifold
