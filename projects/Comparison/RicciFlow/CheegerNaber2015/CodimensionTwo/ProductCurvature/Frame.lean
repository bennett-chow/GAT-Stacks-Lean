import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.TwoDirections
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

/-! Curvature-nullity rigidity for an actual Ricci-flat tangent space. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Connection

private theorem clm_eq_zero_on_basis {V W J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : Module.Basis J ℝ V) (T : V →L[ℝ] W)
    (h : ∀ j, T (B j) = 0) : T = 0 := by
  have hh : T.toLinearMap = 0 := B.ext h
  ext v
  exact DFunLike.congr_fun hh v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- At a Ricci-flat point, curvature-nullity of every member of an orthonormal frame
except two implies vanishing of the whole Riemann curvature operator at that point. -/
theorem riemannOp_eq_zero_of_orthonormal_codimension_two_nullity
    (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (B : Module.Basis (Fin k ⊕ Fin 2) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (hnull : ∀ a b i, riemannOp (LeviCivita g) x a b (B (.inl i)) = 0)
    (hRic : ∀ v, ricciTensor g x v v = 0) :
    riemannOp (LeviCivita g) x = 0 := by
  classical
  let J := Fin k ⊕ Fin 2
  let R := riemannOp (LeviCivita g) x
  let A (i j l m : J) := g.inner x (R (B i) (B j) (B l)) (B m)
  have hd : Fintype.card J = Module.finrank ℝ E := (Module.finrank_eq_card_basis B).symm
  let e : J ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq hd
  have hpair (i j l m : J) : A i j l m = A l m i j :=
    riemannOp_inner_pair_symm g x _ _ _ _
  have h₁ (i j l m : J) : A i j l m = -A j i l m := by
    dsimp only [A, R]
    rw [riemannOp_swap (LeviCivita g) x, ContinuousLinearMap.map_neg, neg_apply]
  have h₂ (i j l m : J) : A i j l m = -A i j m l := by
    rw [hpair i j l m, h₁ l m i j, hpair m l i j]
  have h₃ (i j : J) (l : Fin k) (m : J) : A i j (.inl l) m = 0 := by simp [A, R, hnull]
  have htrace (j : J) : ∑ i, A i j j i = 0 := by
    have h := ricciTensor_eq_orthonormal_trace g x (B j) (B j) (B ∘ e.symm) (by
      intro i l
      simp only [Function.comp_apply, hB, EmbeddingLike.apply_eq_iff_eq])
    rw [hRic] at h
    calc
      _ = ∑ i, A (e.symm i) j j (e.symm i) := (e.symm.sum_comp (fun l => A l j j l)).symm
      _ = 0 := h.symm
  have hall := components_eq_zero_of_codimension_two_curvature_nullity A h₁ h₂ hpair h₃ htrace
  change R = 0
  apply clm_eq_zero_on_basis B
  intro i
  apply clm_eq_zero_on_basis B
  intro j
  apply clm_eq_zero_on_basis B
  intro l
  let w := R (B i) (B j) (B l)
  have hw := clm_eq_zero_on_basis B (g.inner x w) (hall i j l)
  change w = 0
  by_contra hne
  have hpos := g.pos x w hne
  have hz : g.inner x w w = 0 := DFunLike.congr_fun hw w
  linarith

end DifferentialGeometry
