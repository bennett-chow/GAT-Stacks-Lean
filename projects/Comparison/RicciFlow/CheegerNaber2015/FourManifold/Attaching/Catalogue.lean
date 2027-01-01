import RicciFlow.CheegerNaber2015.FourManifold.Attaching.IsometryLift
import Mathlib.Topology.MetricSpace.Bounded

/-! Finite nets of actual quotient isometries indexed by their deck actions. -/
noncomputable section
open Set Metric Manifold Function Finset
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- A smooth quotient isometry and one of its orthogonal lifts realizing a specified action
on deck transformations. The deck character remains fixed in every interpolation. -/
structure RoundIsometryLift (D Q : RoundSphereQuotient V 3) (σ : D.Γ → Q.Γ) where
  map : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q
  orthogonal : V ≃ₗᵢ[ℝ] V
  metric : Diffeomorph.pullbackMetricCross Q.gQuot map = D.gQuot
  projection (x : S) : map (D.proj x) = Q.proj (sphereDiffeo (n := 3) orthogonal x)
  deck (γ : D.Γ) (x : V) : orthogonal (D.ρ γ x) = Q.ρ (σ γ) (orthogonal x)

theorem exists_finite_lift_net (D Q : RoundSphereQuotient V 3) (ε : ℝ) (hε : 0 < ε)
    (σ : D.Γ → Q.Γ) : ∃ F : Finset (RoundIsometryLift D Q σ),
      ∀ P : RoundIsometryLift D Q σ, ∃ B ∈ F,
        ‖P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
          B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap‖ < ε := by
  classical
  let A (P : RoundIsometryLift D Q σ) := P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap
  let K := Set.range A
  have hsub : K ⊆ closedBall (0 : V →L[ℝ] V) 1 := by
    rintro _ ⟨P,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact P.orthogonal.toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨T,hTK,hT,hcov⟩ := exists_finite_cover_balls_of_isCompact_closure
    ((isBounded_closedBall.subset hsub).isCompact_closure) hε
  let P₀ (u : T) := (hTK u.property).choose
  have h₀ (u : T) : A (P₀ u) = u.val := (hTK u.property).choose_spec
  let : Fintype T := hT.fintype
  refine ⟨univ.image P₀,fun P => ?_⟩
  obtain ⟨t,ht,hd⟩ := mem_iUnion₂.mp (hcov (Set.mem_range_self P))
  refine ⟨P₀ ⟨t,ht⟩,mem_image_of_mem _ (mem_univ _),?_⟩
  change ‖A P - A (P₀ ⟨t,ht⟩)‖ < ε
  rw [← dist_eq_norm,h₀]
  exact mem_ball.mp hd

/-- One finite list on the genuine quotients, covering all genuine isometries by nearby
orthogonal lifts with the same deck character. -/
theorem exists_finite_round_isometry_net (D Q : RoundSphereQuotient V 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q),
      (∀ f ∈ F, Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot) ∧
      ∀ f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph.pullbackMetricCross Q.gQuot f = D.gQuot →
        ∃ (σ : D.Γ → Q.Γ) (P B : RoundIsometryLift D Q σ), P.map = f ∧ B.map ∈ F ∧
          ‖P.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap -
            B.orthogonal.toContinuousLinearEquiv.toContinuousLinearMap‖ < ε := by
  classical
  let : Fintype D.Γ := Fintype.ofFinite _
  let : Fintype Q.Γ := Fintype.ofFinite _
  choose G hG using exists_finite_lift_net D Q ε hε
  let F := univ.biUnion (fun σ => (G σ).image RoundIsometryLift.map)
  refine ⟨F,?_,fun f hf => ?_⟩
  · intro f h
    obtain ⟨σ,_,hm⟩ := mem_biUnion.mp h
    obtain ⟨P,_,rfl⟩ := mem_image.mp hm
    exact P.metric
  · obtain ⟨U,hU,σ,hσ⟩ := exists_orthogonal_lift_of_round_isometry D Q f hf
    let P : RoundIsometryLift D Q σ := ⟨f,U,hf,hU,hσ⟩
    obtain ⟨B,hB,hd⟩ := hG σ P
    exact ⟨σ,P,B,rfl,mem_biUnion.mpr ⟨σ,mem_univ _,mem_image_of_mem _ hB⟩,hd⟩

end DifferentialGeometry.FourManifold
