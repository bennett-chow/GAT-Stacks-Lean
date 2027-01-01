/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectedCoercivity
import RicciFlow.Analysis.InnerProductSpace.CoerciveQuadratic
/-!
# The actual projected variational minimizer

For a fixed actual H1 initial form, the proved Q d / delta coercivity gives a
unique coefficient-mean-zero correction satisfying the stationary equation.
The exact affine energy gap proves global minimization and uniqueness. Testing
the stationary equation yields the covariant H1 squared bound
16*(P+1)*projectedEnergy(initial). The initial form need not yet be smooth.
Regularity and the strong finite-multiplier equation are separate consumers.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)


/-- The actual projected energy has a unique constrained stationary correction. -/
theorem existsUnique_projectedCorrection (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
      (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
        (8 * (P + 1)) ≤ 1 / 2)
    (omega : FrameH1 g X k) :
    ∃! u : meanZeroFrameH1 g X hframe horth k,
      ∀ v : meanZeroFrameH1 g X hframe horth k,
        ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + u),
          FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ = 0 := by
  let L := FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
  let ell : meanZeroFrameH1 g X hframe horth k →L[ℝ] ℝ :=
    (innerSL ℝ (L omega)).comp (L.comp (meanZeroFrameH1 g X hframe horth k).subtypeL)
  have hB := meanZeroProjectedHodgeBilinear_isCoercive g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection
  let u₀ : meanZeroFrameH1 g X hframe horth k := CoerciveQuadratic.solution hB ell
  refine ⟨u₀, ?_, ?_⟩
  · intro v
    have h := CoerciveQuadratic.euler hB ell v
    change ⟪L (u₀ : FrameH1 g X k), L v⟫_ℝ = -⟪L omega, L v⟫_ℝ at h
    change ⟪L (omega + _), L v⟫_ℝ = 0
    rw [map_add, inner_add_left, h, add_neg_cancel]
  · intro u hu
    apply CoerciveQuadratic.eq_solution_of_euler hB ell
    intro v
    have h := hu v
    change ⟪L (omega + u), L v⟫_ℝ = 0 at h
    rw [map_add, inner_add_left] at h
    change ⟪L u, L v⟫_ℝ = -⟪L omega, L v⟫_ℝ
    linarith

/-- The energy gap is exactly the projected energy of the correction difference. -/
theorem projectedCorrection_energy_gap {k : ℕ} (omega : FrameH1 g X k)
    (u : meanZeroFrameH1 g X hframe horth k)
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth k,
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + u),
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k w⟫_ℝ = 0)
    (v : meanZeroFrameH1 g X hframe horth k) :
    ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + v)‖^2 =
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + u)‖^2 +
        ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (v - u)‖^2 := by
  let L := FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
  have he : omega + (v : FrameH1 g X k) = (omega + u) + (v - u) := by abel
  change ‖L (omega + v)‖^2 = ‖L (omega + u)‖^2 + ‖L (v - u)‖^2
  rw [he, map_add, norm_add_sq_real]
  have h := hu (v - u)
  change ⟪L (omega + u), L (v - u)⟫_ℝ = 0 at h
  rw [h, mul_zero, add_zero]

/-- The actual Q d / delta energy on the affine H1 space has one global minimizer. -/
theorem existsUnique_projectedCorrectionMinimizer (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
      (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
        (8 * (P + 1)) ≤ 1 / 2)
    (omega : FrameH1 g X k) :
    ∃! u : meanZeroFrameH1 g X hframe horth k,
      IsMinOn (fun v : meanZeroFrameH1 g X hframe horth k =>
        ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + v)‖^2)
        Set.univ u := by
  obtain ⟨u, hu, _⟩ := existsUnique_projectedCorrection g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection omega
  refine ⟨u, ?_, ?_⟩
  · intro v _
    change ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + u)‖^2 ≤
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + v)‖^2
    rw [projectedCorrection_energy_gap g D X hframe horth hD ht hT omega u hu v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro v hv
    have hg := projectedCorrection_energy_gap g D X hframe horth hD ht hT omega u hu v
    have hm := hv (Set.mem_univ u)
    have hz : ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
        (v - u)‖^2 = 0 := by
      have hn := sq_nonneg ‖FrameH1.projectedHodgeDifferential
        g D X hframe horth hD ht hT k (v - u)‖
      change ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
        (omega + v)‖^2 ≤ ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
        (omega + u)‖^2 at hm
      linarith
    have hn := meanZeroFrameH1_norm_sq_le_projected g D X hframe horth hD ht hT
      P b hP0 hP hsmall hprojection (v - u)
    change ‖v - u‖^2 ≤ 16 * (P + 1) *
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (v - u)‖^2 at hn
    rw [hz, mul_zero] at hn
    have heq : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)

/-- The actual stationary correction has the uniform covariant H1 energy bound. -/
theorem projectedCorrection_norm_sq_le (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * (k : ℝ)^2 * ((2 * k + 1) * (Fintype.card ι : ℝ)^(k + 3) +
      (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) *
      (Fintype.card ι : ℝ)^(k + 4) + (Fintype.card ι : ℝ)^6)) * t^2 *
        (8 * (P + 1)) ≤ 1 / 2)
    (omega : FrameH1 g X k) (u : meanZeroFrameH1 g X hframe horth k)
    (hu : ∀ v : meanZeroFrameH1 g X hframe horth k,
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k (omega + u),
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ = 0) :
    ‖u‖^2 ≤ 16 * (P + 1) *
      ‖FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k omega‖^2 := by
  let L := FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k
  have he := hu u
  change ⟪L (omega + u), L u⟫_ℝ = 0 at he
  rw [map_add, inner_add_left, real_inner_self_eq_norm_sq] at he
  have hi := real_inner_le_norm (-L omega) (L u)
  rw [inner_neg_left, norm_neg] at hi
  have hs : ‖L u‖ ≤ ‖L omega‖ := by
    by_cases hz : ‖L u‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hp : 0 < ‖L u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply (mul_le_mul_iff_of_pos_right hp).mp
      nlinarith only [he, hi]
  have hn := meanZeroFrameH1_norm_sq_le_projected g D X hframe horth hD ht hT
    P b hP0 hP hsmall hprojection u
  exact hn.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hs) (by positivity))
end DifferentialGeometry.Geometry.Hodge.Frame
