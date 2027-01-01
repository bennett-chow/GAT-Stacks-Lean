import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The half squared logarithmic radius on a genuine original normal neighborhood. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Smoothability
open TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The actual logarithmic radius with the heat-phase normalization of one half. -/
def normalPhase (p : M) (U : Set (TangentSpace I p)) (q : M) : ℝ :=
  (1 / 2 : ℝ) * ‖riemannianLog I M p U q‖ ^ 2

/-- The phase is nonnegative, including outside its regularity domain. -/
theorem normalPhase_nonneg (p : M) (U : Set (TangentSpace I p)) (q : M) :
    0 ≤ normalPhase p U q := mul_nonneg (by norm_num) (sq_nonneg _)

/-- On the same normal domain, exponential coordinates give exactly the half squared norm. -/
theorem normalPhase_riemannianExp {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U) :
    normalPhase p U (riemannianExp I M p v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [normalPhase, h.riemannianLog_riemannianExp hv]

/-- The phase is smooth on the image of its original normal domain. -/
theorem contMDiffOn_normalPhase {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (normalPhase p U) (riemannianExp I M p '' U) :=
  contMDiffOn_const.mul
    ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog)

variable [I.Boundaryless] [T2Space M]

/-- The phase vanishes at the original center. -/
theorem normalPhase_self {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) : normalPhase p U p = 0 := by
  rw [normalPhase, h.riemannianLog_self]
  simp

omit [I.Boundaryless] [T2Space M] in
/-- Radial contraction scales the same phase by the square of the contraction parameter. -/
theorem normalPhase_smul {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    normalPhase p U (riemannianExp I M p (t • v)) =
      t ^ 2 * normalPhase p U (riemannianExp I M p v) := by
  rw [normalPhase_riemannianExp h (h.smul_mem hv ht₀ ht₁), normalPhase_riemannianExp h hv,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
  ring

end Smoothability
