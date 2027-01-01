/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignCanonical
import RicciFlow.VolumeDichotomy.CanonicalRecenter

/-! # Recanonicalizing at the positive pole of a scalar-rescaled shrinker -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

theorem canonicalFlowParameter_rebase {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    canonicalFlowParameter 1 (a + (1-a)*b) =
      canonicalFlowParameter 1 a + canonicalFlowParameter 1 b := by
  simp only [canonicalFlowParameter, one_ne_zero, ↓reduceIte, one_mul, div_one]
  rw [show 1 - (a+(1-a)*b) = (1-a)*(1-b) by ring, Real.log_mul (by linarith) (by linarith)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The fixed spatial identification at the pole time, in the forward direction. -/
abbrev canonicalPoleDiffeomorph (hn : normalizedGradientRicciSoliton g f) (a : ℝ) :=
  canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 a)

theorem canonicalPoleDiffeomorph_trans (hn : normalizedGradientRicciSoliton g f)
    {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    (canonicalPoleDiffeomorph hn a).trans (canonicalPoleDiffeomorph hn b) =
      canonicalPoleDiffeomorph hn (a + (1 - a) * b) := by
  ext x
  change canonicalFlowDiffeomorph _ _ _ _ _ _ (canonicalFlowDiffeomorph _ _ _ _ _ _ x) = _
  simp only [canonicalPoleDiffeomorph, canonicalFlowDiffeomorph_apply,
    canonicalFlowParameter_rebase ha hb, canonicalFlowMap_add]

/-- Exact metric at the old pole gauge and the recanonicalized time. -/
theorem scalarCanonicalMetric_rebase (hn : normalizedGradientRicciSoliton g f)
    {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    scalarCanonicalMetric hn (a + (1-a)*b) = scaleMetric (1-a) (sub_pos.mpr ha)
      (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn b)
        (canonicalPoleDiffeomorph hn a)) := by
  have ht : a+(1-a)*b ∈ canonicalTimeDomain 1 :=
    mem_canonicalTimeDomain_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)])
  have ht' : b ∈ canonicalTimeDomain 1 := mem_canonicalTimeDomain_iff.mpr (by linarith)
  unfold scalarCanonicalMetric
  rw [canonicalMetricFamily_eq _ _ _ _ _ ht, canonicalMetricFamily_eq _ _ _ _ _ ht']
  unfold canonicalMetric
  rw [Diffeomorph.pullbackMetric_trans, canonicalPoleDiffeomorph_trans hn ha hb]
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [Diffeomorph.pullbackMetric_inner, scaleMetric_inner]
  ring

/-- Transfer of the scaled potential itself, with the same spatial map. -/
theorem scalarCanonicalPotential_rebase (hn : normalizedGradientRicciSoliton g f)
    {a b : ℝ} (ha : a < 1) (hb : b < 1) (y : M) :
    scalarCanonicalPotential hn (a + (1-a)*b) y =
      (1-a) * scalarCanonicalPotential hn b (canonicalPoleDiffeomorph hn a y) := by
  have he := congrArg (fun d : Diffeomorph I I M M ∞ => d y)
    (canonicalPoleDiffeomorph_trans hn ha hb)
  change (1 - (a + (1-a)*b)) * f (canonicalPoleDiffeomorph hn (a+(1-a)*b) y) =
    (1-a) * ((1-b) * f (canonicalPoleDiffeomorph hn b (canonicalPoleDiffeomorph hn a y)))
  change canonicalPoleDiffeomorph hn b (canonicalPoleDiffeomorph hn a y) = _ at he
  rw [← he]
  ring

private theorem rebase_time {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) :
    h/Q + (1-h/Q)*((s-h)/(Q-h)) = s/Q := by
  field_simp [hQ.ne', (sub_pos.mpr hh).ne']
  ring

/-- In the new gauge elapsed time is s-h, the scale is Q-h, and the
initial potential at the transported pole is the original potential there. -/
theorem scalarBlowupMetric_rebase_at_pole (hn : normalizedGradientRicciSoliton g f)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < Q) :
    localSignScaledMetric hn Q hQ s = Diffeomorph.pullbackMetric
      (localSignScaledMetric hn (Q-h) (sub_pos.mpr hh) (s-h))
      (canonicalPoleDiffeomorph hn (h/Q)) := by
  have ha := (div_lt_one hQ).mpr hh
  have hb : (s-h)/(Q-h) < 1 := (div_lt_one (sub_pos.mpr hh)).mpr (by linarith)
  have hm := scalarCanonicalMetric_rebase hn ha hb
  rw [rebase_time hQ hh] at hm
  unfold localSignScaledMetric
  rw [hm]
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [Diffeomorph.pullbackMetric_inner, scaleMetric_inner]
  field_simp

/-- The centered heat coordinate at the transported pole agrees, up to the
explicit constant factor, with subtraction of the old pole value. The
identity also fixes the relative gradient normalization in the heat estimates. -/
theorem centeredPotential_rebase_at_pole (hn : normalizedGradientRicciSoliton g f)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < Q) (x y : M)
    (hf : 0 < f x) :
    let φ := canonicalPoleDiffeomorph hn (h/Q)
    localSignCenteredPotential hn (Q-h) (f (φ x)) (s-h) (φ y) =
      Real.sqrt (f x / scalarCanonicalPotential hn (h/Q) x) *
        (localSignCenteredPotential hn Q (f x) s y -
          localSignCenteredPotential hn Q (f x) h x) := by
  intro φ
  let F := scalarCanonicalPotential hn (h/Q) x
  have ha := (div_lt_one hQ).mpr hh
  have hb : (s-h)/(Q-h) < 1 := (div_lt_one (sub_pos.mpr hh)).mpr (by linarith)
  have htr := scalarCanonicalPotential_rebase hn ha hb y
  rw [rebase_time hQ hh] at htr
  have hz : (1-h/Q) * f (φ x) = F := rfl
  have hprod : (Q-h) * f (φ x) = Q * F := by rw [← hz]; field_simp
  have hnum : (Q-h) * scalarCanonicalPotential hn ((s-h)/(Q-h)) (φ y) =
      Q * scalarCanonicalPotential hn (s/Q) y := by rw [htr]; dsimp only [φ]; field_simp
  rw [localSign_centered_value hn (sub_pos.mpr hh), localSign_centered_value hn hQ,
    localSign_centered_value hn hQ, hnum, hprod]
  change _ = Real.sqrt (f x / F) * _
  rw [Real.sqrt_div hf.le, Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le]
  field_simp [(Real.sqrt_pos.mpr hQ).ne', (Real.sqrt_pos.mpr hf).ne']
  dsimp only [F]
  ring

end RicciFlow.VolumeDichotomy
