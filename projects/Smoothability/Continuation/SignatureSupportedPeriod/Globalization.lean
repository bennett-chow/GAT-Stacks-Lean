import Continuation.SignatureSupportedPeriod.Cover
import Continuation.SignatureFormCalculus.IntegralLinear

/-! Local integral equalities on a covering family of signed chart balls imply all top periods. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.DeRham
def bumpRadius (m : ℕ) : ℝ :=
  1 / (2 * ((m : ℝ) + 1) ^ 2)

theorem bumpRadius_pos (m : ℕ) : 0 < bumpRadius m := by
  unfold bumpRadius
  positivity

theorem bumpRadius_lt (m : ℕ) : bumpRadius m < 1 / ((m : ℝ) + 1) := by
  unfold bumpRadius
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

variable [Nontrivial E] [T2Space M] [CompactSpace M]

def ChartIntegralFormula {m : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) : Prop :=
  ∀ (ψ : OrientedBallParam m o) (r : ℝ), 0 < r → r < 1 / ((m : ℝ) + 1) →
    ∀ η : DifferentialForm I M (m + 1), formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r →
      integralTopForm g o η = integralSimplex η ψ.simplex


def integralTopFormLinear (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) : DifferentialForm I M (m + 1) →ₗ[ℝ] ℝ where
  toFun := integralTopForm g o
  map_add' := integralTopForm_add_of_compactSpace g o
  map_smul' r α := by
    rw [integralTopForm_smul, smul_eq_mul, RingHom.id_apply]


theorem period_of_selected_parameters
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    (ψ : M → OrientedBallParam m o) (hψ : ∀ p, (ψ p).toFun 0 = p)
    (hchart : ∀ p (r : ℝ), 0 < r → r < 1 / ((m : ℝ) + 1) →
      ∀ α : DifferentialForm I M (m + 1), formTSupport α ⊆ (ψ p).toFun '' Metric.ball 0 r →
        integralTopForm g o α = integralSimplex α (ψ p).simplex)
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ)
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker) :
    kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
      integralTopForm g o (η : DifferentialForm I M (m + 1)) := by
  classical
  obtain ⟨z, hz, hloc⟩ := hμ
  let r := bumpRadius m
  have hr0 : 0 < r := bumpRadius_pos m
  have hr : r < 1 / ((m : ℝ) + 1) := bumpRadius_lt m
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let U : M → Set M := fun p => (ψ p).toFun '' Metric.ball 0 r
  have hUo (p : M) : IsOpen (U p) :=
    (ψ p).isOpen_image _ (fun y hy => (ψ p).closedBall_subset
      (Metric.closedBall_subset_closedBall hr1 (Metric.ball_subset_closedBall hy)))
        Metric.isOpen_ball
  have hcov : ⋃ p, U p = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self hr0, hψ p⟩
  let L : DifferentialForm I M (m + 1) →ₗ[ℝ] ℝ :=
    (kroneckerChain I M (m + 1)).flip z ∘ₗ deRhamCochainMap (m + 1)
  have hlocal (p : M) (α : DifferentialForm I M (m + 1))
      (hα : α ∈ formsSupportedIn I M (m + 1) (U p)) :
      L α = integralTopFormLinear g o α := by
    exact (kroneckerChain_eq_integralSimplex_of_locRelClass_eq z (ψ p) hr
      (hloc (ψ p) r hr0 hr) α hα).trans (hchart p r hr0 hr α hα).symm
  have hle : (⨆ p, formsSupportedIn I M (m + 1) (U p)) ≤
      LinearMap.ker (L - integralTopFormLinear g o) := by
    apply iSup_le
    intro p α hα
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hlocal p α hα))
  rw [iSup_formsSupportedIn_eq_top U hUo hcov] at hle
  have hL : L = integralTopFormLinear g o := by
    ext α
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top : α ∈ ⊤)))
  rw [← hz, deRhamHom_mk (m + 1) (η : DifferentialForm I M (m + 1))
    (LinearMap.mem_ker.mp η.2), kroneckerPairing_apply]
  exact LinearMap.congr_fun hL (η : DifferentialForm I M (m + 1))


theorem period_of_orientedChartCover
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    (hparam : ∀ p : M, ∃ ψ : OrientedBallParam m o, ψ.toFun 0 = p)
    (hchart : ChartIntegralFormula g o)
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ)
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker) :
    kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
      integralTopForm g o (η : DifferentialForm I M (m + 1)) := by
  choose ψ hψ using hparam
  exact period_of_selected_parameters g o ψ hψ (fun p => hchart (ψ p)) hμ η

end IndexTheory.DeRham
