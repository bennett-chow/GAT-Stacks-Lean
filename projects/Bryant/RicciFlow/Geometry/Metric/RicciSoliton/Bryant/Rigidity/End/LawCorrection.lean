/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawInputs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ExponentialIntegrability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus

/-! # Correcting the six global linear extensions

This file keeps the same global field, strain and Ricci coefficient throughout the
drift equation, boundedness estimates and weighted integral.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {C : NormalEndChart g f} {A : Euc 4 →L[ℝ] Euc 4}

local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T3Space M] [SigmaCompactSpace M] in
/-- An estimate on the Cartesian tail holds on every sufficiently high potential level. -/
theorem NormalEndChart.tail_to_potential (C : NormalEndChart g f) {P : M → Prop}
    (h : ∀ᶠ x in L∞, P (C.chart x)) : ∃ S : ℝ, ∀ p, S ≤ f p → P p := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨max T (C.start + 1), ?_⟩
  intro p hp
  have ht : p ∈ C.chart.target := by
    rw [C.target_eq]
    exact (lt_add_one _).trans_le ((le_max_right _ _).trans hp)
  have hsrc := C.chart.map_target ht
  have hf := C.potential_eq (C.chart.symm p) hsrc
  have ht' : C.chart (C.chart.symm p) = p := C.chart.right_inv ht
  rw [ht'] at hf
  simpa only [ht'] using
    hT ‖C.chart.symm p‖ (((le_max_left _ _).trans hp).trans_eq hf) (C.chart.symm p) rfl

/-- Direction field of the radially constant comparison rotation. Its values are used
only on the target of the normal chart. -/
def NormalEndChart.rotationLift (C : NormalEndChart g f) (A : Euc 4 →L[ℝ] Euc 4)
    (p : M) : TangentSpace I₄ p := C.chartDirection (A (C.chart.symm p)) p

omit [T3Space M] [SigmaCompactSpace M] in
theorem NormalEndChart.rotationLift_chart {x : Euc 4} (hx : x ∈ C.chart.source) :
    C.rotationLift A (C.chart x) = mfderiv I₄ I₄ C.chart x (A x) := by
  have hleft : C.chart.symm (C.chart x) = x := C.chart.left_inv hx
  rw [NormalEndChart.rotationLift, hleft, C.chartDirection_chart _ hx]

omit [T3Space M] [SigmaCompactSpace M] in
theorem NormalEndChart.rotationLift_tangent (hA : ∀ x, inner ℝ x (A x) = 0)
    {x : Euc 4} (hx : x ∈ C.chart.source) :
    mvfderiv I₄ f (C.chart x) (C.rotationLift A (C.chart x)) = 0 := by
  have h := C.gradient_chart hx (A x)
  rw [inner_gradFun g f, real_inner_smul_left, hA, mul_zero] at h
  exact (congrArg (mvfderiv I₄ f (C.chart x)) (C.rotationLift_chart hx)).trans h

omit [SigmaCompactSpace M] in
theorem SteadySolitonEquations.weighted_potential (h : SteadySolitonEquations g f) (p : M) :
    weightedLaplacian g (-f) f p = 1 := by
  have hd := h.weightedLaplacian_profile (φ := id) contDiff_id p
  simp only [deriv_id', deriv_const', zero_mul, add_zero] at hd
  exact hd

/-- The true Laplacian of the outward potential under Hamilton normalization. -/
theorem normalized_weightedLaplacian_potential (h : NormalizedSmoothSoliton g f) (p : M) :
    weightedLaplacian g (-f) f p = 1 := by
  have hd := h.weightedLaplacian_profile (φ := id) contDiff_id p
  simp only [deriv_id', deriv_const', zero_mul, add_zero] at hd
  exact hd

theorem NormalizedSmoothSoliton.compact_sublevels (h : NormalizedSmoothSoliton g f) (t : ℝ) :
    IsCompact {p : M | f p ≤ t} := by
  have he : {p : M | f p ≤ t} = f ⁻¹' Icc 0 t := by
    ext p
    exact ⟨fun hp => ⟨h.toChart.potential_nonneg p, hp⟩, fun hp => hp.2⟩
  rw [he]
  exact h.2.2.2.2.1.isCompact_preimage isCompact_Icc

theorem NormalizedSmoothSoliton.integrable_exp_neg_half (h : NormalizedSmoothSoliton g f)
    {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {p | f p ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ N) :
    Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    (I := I₄) (M := M) g
  have hc := h.compact_sublevels
  apply integrable_of_exp_decay_of_polynomial_volume μ f _ f.contMDiff.continuous
    ((f.contMDiff.continuous.div_const 2).neg.rexp) h.toChart.potential_nonneg hc
    (b := 1 / 2) (C := 1) (S := 0) (by norm_num) zero_le_one hK N hvol
  intro p _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  apply le_of_eq
  congr 1
  change -(f p / 2) = -(1 / 2) * f p
  ring

namespace LawRotationData
variable (D : LawRotationData C A)

/-- The corrected field associated to Law's one scalar coefficient. -/
abbrev corrected := correctedRotation g f D.field D.coefficient

theorem corrected_harmonic_of_chart (h : PositiveSolitonChart g f) (p : M) :
    weightedVectorLaplacian g (-f) D.corrected p = 0 :=
  correctedRotation_drift g f h.soliton (h.toSteadySolitonEquations.weighted_potential)
    D.field D.harmonic D.coefficient p

theorem corrected_stable_of_chart (h : PositiveSolitonChart g f) (hL : LawStrainStability g f) :
    SteadyStabilityEquation g (-f) (correctedStrain g D.strain D.coefficient) :=
  hL D.corrected _ (D.corrected_harmonic_of_chart h)
    (correctedStrain_realizes g f h.soliton D.field D.coefficient D.strain D.realizes)

/-- Law's correction preserves the uniform metric distance to the transported lift. -/
theorem corrected_close_of_chart (h : PositiveSolitonChart g f) :
    ∃ B ≥ 0, ∀ᶠ x in L∞,
      g.inner (C.chart x) (D.corrected (C.chart x) - C.rotationLift A (C.chart x))
        (D.corrected (C.chart x) - C.rotationLift A (C.chart x)) ≤ B ^ 2 := by
  obtain ⟨K, hK⟩ := D.close
  refine ⟨|K| + |(-D.coefficient / 2)|, by positivity, ?_⟩
  have hsrc : ∀ᶠ x in L∞, x ∈ C.chart.source :=
    (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => (C.source_iff x).mpr hx
  filter_upwards [hK, hsrc] with x hx hs
  let p := C.chart x
  let Z := D.field p - C.rotationLift A p
  let d := -D.coefficient / 2
  have hz : g.inner p Z Z ≤ K ^ 2 := by
    unfold Z p
    rw [C.rotationLift_chart hs]
    change g.inner _ (mfderiv I₄ I₄ C.chart x (_ - _)) (mfderiv I₄ I₄ C.chart x (_ - _)) ≤ _ at hx
    have hd : mfderiv I₄ I₄ C.chart x (C.chartField D.field x - A x) =
        D.field (C.chart x) - mfderiv I₄ I₄ C.chart x (A x) :=
      (map_sub (mfderiv I₄ I₄ C.chart x) (C.chartField D.field x) (A x)).trans
        (congrArg (fun z => z - mfderiv I₄ I₄ C.chart x (A x)) (C.chartField_push D.field hs))
    exact (congrArg (fun u : TangentSpace I₄ (C.chart x) => g.inner (C.chart x) u u) hd).ge.trans hx
  have hG : g.inner p (gradFun g f p) (gradFun g f p) ≤ 1 := by
    linarith only [h.hamilton p, h.scalar_pos p]
  have hsqrt := Riemannian.sqrt_inner_add_le g p Z (d • gradFun g f p)
  rw [Riemannian.sqrt_inner_smul] at hsqrt
  have hnorm := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_sq_eq_abs] at hnorm
  have hnorm' := Real.sqrt_le_sqrt hG
  rw [Real.sqrt_one] at hnorm'
  have hg := hsqrt.trans (add_le_add hnorm (mul_le_mul_of_nonneg_left hnorm' (abs_nonneg d)))
  rw [mul_one] at hg
  have hvec : D.corrected p - C.rotationLift A p = Z + d • gradFun g f p := by
    change (D.field p + d • gradFun g f p) - C.rotationLift A p = _; dsimp only [Z]; abel
  change g.inner p (D.corrected p - C.rotationLift A p) (D.corrected p - C.rotationLift A p) ≤ _
  rw [hvec]
  nlinarith only [sq_le_sq' (by linarith only [Real.sqrt_nonneg (g.inner p
      (Z + d • gradFun g f p) (Z + d • gradFun g f p)), abs_nonneg K, abs_nonneg d]) hg,
    Real.sq_sqrt (metric_inner_self_nonneg g p (Z + d • gradFun g f p))]

/-- The corrected ordinary divergence is uniformly bounded using only the initial
bounded strain and the global scalar normalization. -/
theorem corrected_divergence_bounded_of_chart (h : PositiveSolitonChart g f) :
    ∃ K : ℝ, ∀ᶠ x in L∞, |divergenceG g D.corrected (C.chart x)| ≤ K := by
  obtain ⟨B, hB⟩ := D.strain_bounded
  refine ⟨Real.sqrt (|B| + 1) + |D.coefficient|, ?_⟩
  filter_upwards [hB] with x hx
  let p := C.chart x
  have hs := divergence_sq_le_strain g D.field p (D.strain p) (D.realizes p)
  have hd : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  rw [hd] at hs
  norm_num only [Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero, Nat.cast_one,
    one_mul, div_self (by norm_num : (4 : ℝ) ≠ 0)] at hs
  change (divergenceG g D.field p) ^ 2 ≤ normSq0S g p 2 (D.strain p) at hs
  change normSq0S g p 2 (D.strain p) ≤ B at hx
  have htr := trace_strain_eq_two_divergence g D.corrected p
    (correctedStrain g D.strain D.coefficient p)
    (correctedStrain_realizes g f h.soliton D.field D.coefficient D.strain D.realizes p)
  change metricTracePair0SAt g (D.strain p - D.coefficient • metricRicci g p) = _ at htr
  rw [metricTracePair0SAt_sub, metricTracePair0SAt_smul,
    trace_strain_eq_two_divergence g D.field p _ (D.realizes p)] at htr
  change 2 * divergenceG g D.field p - D.coefficient * metricScalarAt g p =
    2 * divergenceG g D.corrected p at htr
  have habs : |divergenceG g D.field p| ≤ Real.sqrt (|B| + 1) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [hs, hx, le_abs_self B]
  have hR : |metricScalarAt g p| ≤ 1 := by
    rw [abs_of_pos (h.scalar_pos p)]
    linarith only [h.hamilton p, metric_inner_self_nonneg g p (gradFun g f p)]
  have hprod := mul_le_mul_of_nonneg_left hR (abs_nonneg D.coefficient)
  rw [mul_one, ← abs_mul] at hprod
  have hd' : divergenceG g D.corrected p =
      divergenceG g D.field p + -(D.coefficient * metricScalarAt g p) / 2 := by linarith only [htr]
  change |divergenceG g D.corrected p| ≤ _
  rw [hd']
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_neg]
  exact add_le_add habs (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    (show |D.coefficient * metricScalarAt g p| / 2 ≤ |D.coefficient| by
      linarith only [hprod, abs_nonneg D.coefficient]))

theorem corrected_harmonic (h : NormalizedSmoothSoliton g f) (p : M) :
    weightedVectorLaplacian g (-f) D.corrected p = 0 :=
  D.corrected_harmonic_of_chart h.toChart p

theorem corrected_stable (h : NormalizedSmoothSoliton g f) (hL : LawStrainStability g f) :
    SteadyStabilityEquation g (-f) (correctedStrain g D.strain D.coefficient) :=
  D.corrected_stable_of_chart h.toChart hL

theorem corrected_close (h : NormalizedSmoothSoliton g f) :
    ∃ B ≥ 0, ∀ᶠ x in L∞,
      g.inner (C.chart x) (D.corrected (C.chart x) - C.rotationLift A (C.chart x))
        (D.corrected (C.chart x) - C.rotationLift A (C.chart x)) ≤ B ^ 2 :=
  D.corrected_close_of_chart h.toChart

theorem corrected_divergence_bounded (h : NormalizedSmoothSoliton g f) :
    ∃ K : ℝ, ∀ᶠ x in L∞, |divergenceG g D.corrected (C.chart x)| ≤ K :=
  D.corrected_divergence_bounded_of_chart h.toChart

/-- The source's polynomial sublevel-volume bound is sufficient for Law's global
correction to have exponentially weighted radial error modulo one constant. -/
theorem exists_constant_weighted (h : NormalizedSmoothSoliton g f) (hL : LawStrainStability g f)
    (hA : ∀ x, inner ℝ x (A x) = 0) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    (hvol : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure I₄ M g).real
      {p | f p ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ N) :
    ∃ c : ℝ, (∀ p, mvfderiv I₄ f p (D.corrected p) = c - divergenceG g D.corrected p) ∧
      Integrable (fun p => Real.exp (f p / 4) * |mvfderiv I₄ f p (D.corrected p) - c|)
        (riemannianVolumeMeasure I₄ M g) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    (I := I₄) (M := M) g
  let _ : ConnectedSpace M := h.1
  have hc := h.compact_sublevels
  have hf := h.integrable_exp_neg_half hK N hvol
  obtain ⟨B, hB, hc₁⟩ := D.corrected_close h
  obtain ⟨Q, hc₂⟩ := D.corrected_divergence_bounded h
  obtain ⟨S, hS⟩ := C.tail_to_potential (P := fun p =>
    g.inner p (D.corrected p - C.rotationLift A p) (D.corrected p - C.rotationLift A p) ≤ B ^ 2 ∧
    |divergenceG g D.corrected p| ≤ Q ∧ mvfderiv I₄ f p (C.rotationLift A p) = 0) (by
      filter_upwards [hc₁, hc₂, tendsto_comap.eventually_gt_atTop C.start] with x hx hy hz
      exact ⟨hx, hy, C.rotationLift_tangent hA ((C.source_iff x).mpr hz)⟩)
  exact exists_drift_constant_weighted_action g f D.corrected (C.rotationLift A)
    (correctedStrain g D.strain D.coefficient)
    (correctedStrain_realizes g f h.toChart.soliton D.field D.coefficient D.strain D.realizes)
    h.toChart.soliton hc h.toChart.potential_nonneg (fun p => by
      change g.inner p (gradFun g f p) (gradFun g f p) ≤ 1
      linarith only [h.toChart.hamilton p, h.toChart.scalar_pos p])
    (normalized_weightedLaplacian_potential h) (D.corrected_harmonic h) (D.corrected_stable h hL)
    hB (fun p hp => (hS p hp).2.1) (fun p hp => (hS p hp).2.2) (fun p hp => (hS p hp).1)
    μ D.weighted hf

end LawRotationData
end BryantBlueprint
