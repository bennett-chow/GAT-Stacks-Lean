/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoframePointwiseSource
import RicciFlow.Geometry.Hodge.FrameProjectionPointwiseBound
import RicciFlow.Geometry.Hodge.FrameOneFormPointwise

/-! # Actual corrector and preprojection pointwise bounds

The genuine coupled residual bound and the actual normalized L2 bound imply
both pointwise bounds needed by the geometric gauge step. Every residual is
defined from the original alpha, and the parallel term Pi d alpha is retained.
The constants depend only on the supplied energy and Sobolev constants and
the frame dimension. Vanishing torsion or fluctuation is included.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- The same actual corrector has a pointwise size bound and a torsion-small
preprojection residual, from its coupled residual and normalized L2 estimates. -/
theorem coframeCorrection_pointwise_of_coupled_bound
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : ι → DifferentialForm I M 1)
    {t u L C_R : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (ht1 : t ≤ 1)
    (hL : 0 ≤ L) (hC_R : 0 ≤ C_R)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (hB : ∀ x, ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) ≤ u ^ 2)
    (hL2 : ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
      ∑ a, l2Pairing g 1 (α a) (α a) ≤ L * u ^ 2)
    (hR : ∀ x,
      let R := fun a => frameMeanComplement g X hframe horth 2
        (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a))
      let s := fun a => codifferential g (coefficientRepresenter g X 1 (fun _ => a) + α a)
      ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 0).inner x (s a x) (s a x)) ≤ C_R * t ^ 2 * u ^ 2)
    {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal
          ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
            riemannianVolumeMeasure I M g)) :
    let n := (Fintype.card ι : ℝ)
    let q := 36 * (5 * n ^ 5 + n ^ 6)
    let H := 3 * (C_R + q * L) + 3 + 4 * n ^ 2
    let A := (8 / 3 : ℝ) * ((40 * n + 1) + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
    let C := max 1 (S * (1 + A))
    let K := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
    ∀ x, And (Real.sqrt (∑ a, (normalizedMetric g 1).inner x (α a x) (α a x)) ≤
        (K * Real.sqrt (H + L)) * u)
      (let ρ := fun a => frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a)) +
        frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a)))
      Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x)) ≤
        (2 * Real.sqrt (C_R + q * L)) * t * u) := by
  intro n q H A C K x
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hK : 0 ≤ K := (Real.exp_pos _).le
  let V := (riemannianVolumeMeasure I M g).real Set.univ
  let c := fun a => frameMeanProjection g X hframe horth 2
    (toFormL2 g 2 (exteriorDerivative (α a)))
  have hc (y : M) : ∑ a, (normalizedMetric g 2).inner y (c a y) (c a y) ≤
      q * L * t ^ 2 * u ^ 2 := by
    have h := sum_meanProjection_d_pointwise_le g X hframe horth D hD ht hT α y
    have h' : ∑ a, (normalizedMetric g 2).inner y (c a y) (c a y) ≤
        q * t ^ 2 * (V⁻¹ * ∑ a, l2Pairing g 1 (α a) (α a)) := by
      convert h using 1
      dsimp only [q, n, V]
      norm_num
      ring
    exact h'.trans ((mul_le_mul_of_nonneg_left hL2 (mul_nonneg hq (sq_nonneg t))).trans_eq
      (by ring))
  have hsource (y : M) : ∑ a, ordinaryFormPairingDensity g (α a) (α a) y ≤ H * u ^ 2 := by
    have hh := coframeCorrection_ordinaryDensity_le g X hframe horth α y
    have hr := hR y
    have hp := hc y
    have hb := mul_le_mul_of_nonneg_left (hB y)
      (show 0 ≤ 3 + 4 * n ^ 2 by positivity)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hct := mul_le_mul_of_nonneg_left ht2
      (show 0 ≤ 3 * (C_R + q * L) * u ^ 2 by positivity)
    dsimp only [H]
    nlinarith only [hh, hr, hp, hb, hct]
  constructor
  · let : Nonempty M := ⟨x⟩
    let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure g
    have hV : 0 < V := measureReal_univ_pos
    have hm := oneForm_norm_le_of_source_bound g D X hframe horth hD α
      (fun y => (hT y).trans ht1) (mul_nonneg hH (sq_nonneg u))
      (B := 0) (by simpa only [zero_mul, add_zero] using hsource)
      V⁻¹ (inv_pos.mpr hV) hS hκ hsob x
    simp only [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_one] at hm
    change Real.sqrt (∑ a, (normalizedMetric g 1).inner x (α a x) (α a x)) ≤
      K * Real.sqrt (V⁻¹ * (H * u ^ 2 * V + ∑ a, l2Pairing g 1 (α a) (α a))) at hm
    have hav : V⁻¹ * (H * u ^ 2 * V + ∑ a, l2Pairing g 1 (α a) (α a)) ≤
        (H + L) * u ^ 2 := by
      rw [mul_add]
      have he : V⁻¹ * (H * u ^ 2 * V) = H * u ^ 2 := by field_simp [ne_of_gt hV]
      rw [he]
      change H * u ^ 2 + V⁻¹ * ∑ a, l2Pairing g 1 (α a) (α a) ≤ _
      nlinarith only [hL2]
    apply hm.trans
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hav) hK
    rw [Real.sqrt_mul (add_nonneg hH hL), Real.sqrt_sq hu] at hh
    exact hh.trans_eq (by ring)
  · intro ρ
    have hρ : 2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x) ≤
        4 * (C_R + q * L) * t ^ 2 * u ^ 2 := by
      have hh := coframePreprojection_sq_le g X hframe horth α x
      have hr := hR x
      have hp := hc x
      nlinarith only [hh, hr, hp]
    have he : 4 * (C_R + q * L) * t ^ 2 * u ^ 2 =
        ((2 * Real.sqrt (C_R + q * L)) * t * u) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C_R + q * L)]
      ring
    exact (Real.sqrt_le_sqrt hρ).trans_eq (by rw [he, Real.sqrt_sq (by positivity)])

end DifferentialGeometry.Geometry.Hodge.Frame
