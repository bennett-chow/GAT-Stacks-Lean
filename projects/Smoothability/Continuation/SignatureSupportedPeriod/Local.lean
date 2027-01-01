import Continuation.SignatureOrientedSimplex.PointCalibration
import Continuation.SignatureDeRhamProduct.Period

/-! Relative normalization fixes the top-form period on each actual oriented ball. -/
noncomputable section
open Bundle Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem kroneckerChain_eq_of_locRelClass_eq {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) {z c : locRelCycles I A (k + 1)}
    (h : locRelClass I A (k + 1) z = locRelClass I A (k + 1) c) :
    kroneckerChain I M (k + 1) f z = kroneckerChain I M (k + 1) f c := by
  have h1 : (Submodule.Quotient.mk (z : SmoothChain I M (k + 1)) :
      SmoothChain I M (k + 1) ⧸ locRelBoundaries I A (k + 1)) =
        Submodule.Quotient.mk (c : SmoothChain I M (k + 1)) := by
    have h2 := congrArg Subtype.val h
    exact h2
  have hmem := (Submodule.Quotient.eq _).1 h1
  have h0 := kroneckerChain_eq_zero_of_mem_locRelBoundaries hfA hδ hmem
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0


variable [IsManifold I ∞ M] {k : ℕ}
/-- The closed support of a differential form. -/
def formTSupport (α : DifferentialForm I M k) : Set M :=
  closure {x | α x ≠ 0}
theorem integralSimplex_eq_zero_of_forall {k : ℕ} (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M k) (h : ∀ x, α (σ.1 x) = 0) : integralSimplex α σ = 0 := by
  rw [integralSimplex]
  have h' : integralStd (pullbackModel α σ.extension) =
      integralStd (fun _ => (0 : (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ)) :=
    integralStd_congr fun x hx => by
      have hx' : σ.extension x = σ.1 ⟨x, hx⟩ := σ.extension_apply ⟨x, hx⟩
      change (α (σ.extension x)).compContinuousLinearMap _ = 0
      rw [hx', h]
      ext v
      rfl
  rw [h', integralStd]
  simp

theorem eq_zero_of_not_mem_formTSupport {k : ℕ} {α : DifferentialForm I M k} {p : M}
    (hp : p ∉ formTSupport α) : α p = 0 := by
  by_contra h
  exact hp (subset_closure h)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {n : ℕ}
/-- Every top-degree form is closed: an `(n+2)`-form on an `(n+1)`-dimensional manifold
vanishes. -/
theorem exteriorDerivative_eq_zero_of_top (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M (n + 1)) : exteriorDerivative α = 0 := by
  ext x v
  have hdim : Module.finrank ℝ (TangentSpace I x) = n + 1 := o.dimension_eq
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have h2 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at h2
    omega
  exact (exteriorDerivative α x).toAlternatingMap.map_linearDependent v hv

variable {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

theorem kroneckerChain_eq_integralSimplex_of_locRelClass_eq
    (z : smoothCycles I M (m + 1)) (ψ : OrientedBallParam m o) {r : ℝ}
    (hr : r < 1 / ((m : ℝ) + 1))
    (hz : locRelClass I (ψ.ballImage r)ᶜ (m + 1)
        ⟨z, smoothCycles_le_locRelCycles _ _ z.2⟩ =
      locRelClass I (ψ.ballImage r)ᶜ (m + 1)
        ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩)
    (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η) z =
      integralSimplex η ψ.simplex := by
  have hfA : ∀ σ : SmoothSimplex I M (m + 1),
      (∀ x, σ.1 x ∈ (ψ.ballImage r)ᶜ) → deRhamCochainMap (m + 1) η σ = 0 := by
    intro σ hσ
    rw [deRhamCochainMap_apply]
    refine integralSimplex_eq_zero_of_forall η σ fun x => eq_zero_of_not_mem_formTSupport ?_
    intro hx
    obtain ⟨y, hy, hyx⟩ := hsupp hx
    exact hσ x ⟨y, Metric.ball_subset_closedBall hy, hyx⟩
  have hδ : smoothCoboundary (m + 1) (deRhamCochainMap (m + 1) η) = 0 := by
    rw [← deRhamCochainMap_exteriorDerivative, exteriorDerivative_eq_zero_of_top o, map_zero]
  have h := kroneckerChain_eq_of_locRelClass_eq hfA hδ hz
  exact h.trans (by rw [kroneckerChain_single, one_mul, deRhamCochainMap_apply])

end IndexTheory.DeRham
