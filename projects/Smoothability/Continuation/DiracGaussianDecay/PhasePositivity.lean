import Continuation.DiracNormalPhase.Phase

/-! Strict positivity of the original logarithmic phase away from its center. -/

noncomputable section

open Bundle Set TauCeti.Manifold
open scoped Manifold ContDiff

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- On its actual normal neighborhood, the original phase is positive precisely off center. -/
theorem normalPhase_pos_iff {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    0 < normalPhase p U q ↔ q ≠ p := by
  constructor
  · intro hp heq
    subst q
    rw [normalPhase_self h] at hp
    exact lt_irrefl _ hp
  · intro hp
    have hlog : riemannianLog I M p U q ≠ 0 := by
      intro hz
      have hexp := h.riemannianExp_riemannianLog hq
      rw [hz, riemannianExp_zero] at hexp
      exact hp hexp.symm
    exact mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos (norm_pos_iff.mpr hlog))

end Smoothability
