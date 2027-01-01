/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ModelCutoffSlice

/-! # The uncut defect inside the cutoff Gram estimate -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrability of the *actual* squared-gradient departure from one on the
whole slice. A centered second moment suffices; scalar curvature need not be bounded. -/
theorem centeredGramDefect_integrable (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {q s : ℝ} (hq : 0 < q) (hs : s < q)
    (x : M) (hx : 0 < f x) (ν : Measure M) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun y => (localSignCenteredPotential hn q (f x) s y) ^ 2) ν) :
    Integrable (fun y => |normGradSqFun (localSignScaledMetric hn q hq s)
      (localSignCenteredPotential hn q (f x) s) y - 1|) ν := by
  let U := localSignCenteredPotential hn q (f x) s
  let F := scalarCanonicalPotential hn (s/q)
  let G := localSignScaledMetric hn q hq s
  let a := q/Real.sqrt (q*f x)
  let b := a*(2*(s/q)-f x)
  have ha : 0 < a := div_pos hq (Real.sqrt_pos.2 (mul_pos hq hx))
  have hu : Integrable (fun y => U y) ν := by
    apply (h2.add (integrable_const 1)).mono' U.contMDiff.continuous.aestronglyMeasurable
    filter_upwards with y
    change ‖U y‖ ≤ (U y)^2+1
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|U y|-1), sq_abs (U y)]
  have hf : Integrable F ν := by
    apply ((hu.sub (integrable_const b)).div_const a).congr
    filter_upwards with y
    change (U y-b)/a = F y
    rw [div_eq_iff ha.ne']
    have he := congrFun (modelCenteredCoordinate_affine hn hdim hq x s) y
    change U y = a*F y+b at he
    linarith [mul_comm a (F y)]
  have hgrad : Integrable (normGradSqFun G U) ν := by
    apply (hf.const_mul (a^2/q)).mono'
      (normGradSqFun_contMDiff G U.contMDiff).continuous.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (normGradSqFun_nonneg G U y)]
    have hb := (scaledPotential_gradient_bounds hn hq hs y).2
    have he := modelCenteredCoordinate_gradient hn hdim hq x y s
    change normGradSqFun G U y = a^2 * normGradSqFun G F y at he
    rw [he]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg a)).trans_eq (by
      change a^2*(F y/q) = (a^2/q)*F y; ring)
  exact (hgrad.sub (integrable_const 1)).abs

/-- The total of the two weak-map integrands is bounded by the cutoff
correction and the uncut Bochner defect. The statement pays the Gram
baseline also on the entire zero-extension region. -/
theorem cutoffGramAndHeat_lintegral_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (H A B : X → ℝ) (hB : Integrable (fun y => |B y - 1|) ν) :
    (∫⁻ y, ENNReal.ofReal (|H y| + |A y-1|) ∂ν) ≤
      (∫⁻ y, ENNReal.ofReal (|H y| + |A y-B y|) ∂ν) +
        ENNReal.ofReal (∫ y, |B y - 1| ∂ν) := by
  have h0 (x : X) : 0 ≤ |B x-1| := abs_nonneg _
  have hm : AEMeasurable (fun y => ENNReal.ofReal |B y - 1|) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hB.aestronglyMeasurable.aemeasurable
  rw [ofReal_integral_eq_lintegral_ofReal hB (Eventually.of_forall h0),
    ← lintegral_add_right' (fun y => ENNReal.ofReal (|H y| + |A y-B y|)) hm]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (h0 y)]
  apply ENNReal.ofReal_le_ofReal
  linarith [abs_sub_le (A y) (B y) 1]

end RicciFlow.VolumeDichotomy
