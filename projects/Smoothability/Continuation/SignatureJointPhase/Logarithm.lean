import Continuation.SignatureJointPhase.NormalDomain

/-! The genuine normal logarithm equals the inverse of the same exponential chart. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual normal logarithm is the same chart inverse expressed in the tangent frame.
Neither agreement outside the chart source nor an orthonormal frame is required. -/
theorem riemannianLog_eq_exponential_chart_inverse {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (Φ : OpenPartialHomeomorph F M)
    (L : F ≃L[ℝ] TangentSpace I p) (hmem : ∀ v ∈ Φ.source, L v ∈ U)
    (hΦ : ∀ v ∈ Φ.source, Φ v = riemannianExp I M p (L v)) {q : M} (hq : q ∈ Φ.target) :
    riemannianLog I M p U q = L (Φ.symm q) := by
  have hv := Φ.map_target hq
  have he : riemannianExp I M p (L (Φ.symm q)) = q :=
    (hΦ _ hv).symm.trans (Φ.right_inv hq)
  calc
    riemannianLog I M p U q =
        riemannianLog I M p U (riemannianExp I M p (L (Φ.symm q))) := congrArg _ he.symm
    _ = L (Φ.symm q) := hU.riemannianLog_riemannianExp (hmem _ hv)

end TauCeti.Manifold
