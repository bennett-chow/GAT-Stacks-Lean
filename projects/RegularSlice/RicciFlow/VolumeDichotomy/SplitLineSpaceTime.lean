/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.InteriorGaussianSplit
import RicciFlow.VolumeDichotomy.TangentSplitTranslation
import RicciFlow.VolumeDichotomy.FlowIsometryRegularity
import RicciFlow.VolumeDichotomy.GaussianLineTransport
import RicciFlow.VolumeDichotomy.SingularTimeProjection

/-! # The splitting line acts on spacetime and measures parabolic separation -/
noncomputable section
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Global translation preserves the exact original Gaussian kernel law. -/
def InteriorGaussianSplit.translate
    {h : ℝ} {P : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit P) (a : ℝ) :
    InteriorGaussianSplit P where
  factor := L.factor
  identify t := (tangentWithLpProdIsometryEquiv (IsometryEquiv.refl _)
    (tangentRealTranslation a)).trans (L.identify t)
  kernel s t hst x z := by
    let k : WithLp 2 (L.factor.Slice s × ℝ) → WithLp 2 (L.factor.Slice s × ℝ) :=
      WithLp.map 2 (Prod.map id (fun r => r + a))
    have hk : Measurable k := (WithLp.measurable_toLp 2 _).comp
      ((measurable_id.prodMap (by fun_prop)).comp (WithLp.measurable_ofLp 2 _))
    change (tangentProductProbability (L.factor.kernelProbability s t hst x)
      (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
        Measure (WithLp 2 (L.factor.Slice s × ℝ))).map ((L.identify s) ∘ k) =
      P.kernel s t hst (L.identify t (WithLp.toLp 2 (x,z+a)))
    rw [← Measure.map_map (L.identify s).continuous.measurable hk]
    have hprod :
        (tangentProductProbability (L.factor.kernelProbability s t hst x)
          (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
            Measure (WithLp 2 (L.factor.Slice s × ℝ))).map k =
        (tangentProductProbability (L.factor.kernelProbability s t hst x)
          (tangentGaussianProbability (z+a) (2 * Real.toNNReal ((t : ℝ) - s))) :
            Measure (WithLp 2 (L.factor.Slice s × ℝ))) := by
      rw [tangentProductProbability_toMeasure, Measure.map_map hk (WithLp.measurable_toLp 2 _)]
      change ((L.factor.kernelProbability s t hst x : Measure (L.factor.Slice s)).prod
        (gaussianReal z (2 * Real.toNNReal ((t : ℝ) - s)))).map
        ((WithLp.toLp 2) ∘ Prod.map id (fun r => r + a)) = _
      rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_id.prodMap (by fun_prop)),
        ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        gaussianReal_map_add_const]
      rfl
    rw [hprod]
    exact L.kernel s t hst x (z+a)

variable {h : ℝ} {P : MetricFlow.{u} (Iio h)}

/-- Translation on the splitting line is an isometry of the entire metric flow. -/
def InteriorGaussianSplit.translationIsometry (L : InteriorGaussianSplit P) (a : ℝ) :
    FlowIsometry P P where
  slice t := (L.identify t).symm.trans ((L.translate a).identify t)
  map_kernel s t hst p := by
    obtain ⟨v,rfl⟩ := (L.identify t).surjective p
    let x := v.ofLp.1
    let z := v.ofLp.2
    have hv : WithLp.toLp 2 (x,z) = v := rfl
    rw [← hv]
    rw [← L.kernel s t hst x z]
    rw [Measure.map_map
      ((L.identify s).symm.trans ((L.translate a).identify s)).continuous.measurable
      (L.identify s).continuous.measurable]
    have hfun (u : Iio h) (v : WithLp 2 (L.factor.Slice u × ℝ)) :
        ((L.identify u).symm.trans ((L.translate a).identify u)) (L.identify u v) =
          (L.translate a).identify u v := by
      change (L.translate a).identify u ((L.identify u).symm ((L.identify u) v)) = _
      rw [IsometryEquiv.symm_apply_apply]
    rw [show (⇑((L.identify s).symm.trans ((L.translate a).identify s))) ∘ (L.identify s) =
      (L.translate a).identify s from funext (hfun s),hfun]
    exact (L.translate a).kernel s t hst x z

/-- The real coordinate determined by the slice isometry. -/
def InteriorGaussianSplit.lineCoordinate (L : InteriorGaussianSplit P)
    (t : Iio h) (p : P.Slice t) : ℝ := ((L.identify t).symm p).ofLp.2

theorem InteriorGaussianSplit.translation_lineCoordinate (L : InteriorGaussianSplit P)
    (t : Iio h) (p : P.Slice t) (a : ℝ) :
    L.lineCoordinate t ((L.translationIsometry a).slice t p) = L.lineCoordinate t p + a := by
  change ((L.identify t).symm ((L.identify t) _)).ofLp.2 = _
  rw [IsometryEquiv.symm_apply_apply]
  rfl

theorem InteriorGaussianSplit.lipschitz_lineCoordinate (L : InteriorGaussianSplit P) (t : Iio h) :
    LipschitzWith 1 (L.lineCoordinate t) := by
  intro x y
  rw [ENNReal.coe_one, one_mul, ← (L.identify t).symm.isometry.edist_eq x y]
  exact WithLp.edist_snd_le ((L.identify t).symm x) ((L.identify t).symm y)

/-- The actual transition kernel at every pole has the prescribed Gaussian marginal. -/
theorem InteriorGaussianSplit.map_lineCoordinate_kernel (L : InteriorGaussianSplit P)
    (s t : Iio h) (hst : s ≤ t) (p : P.Slice t) :
    (P.kernel s t hst p).map (L.lineCoordinate s) =
      gaussianReal (L.lineCoordinate t p) (2 * Real.toNNReal ((t : ℝ) - s)) := by
  obtain ⟨v,rfl⟩ := (L.identify t).surjective p
  let x := v.ofLp.1
  let z := v.ofLp.2
  have hv : WithLp.toLp 2 (x,z) = v := rfl
  rw [← hv, ← L.kernel s t hst x z, Measure.map_map
    (L.lipschitz_lineCoordinate s).continuous.measurable (L.identify s).continuous.measurable]
  have hcomp : L.lineCoordinate s ∘ L.identify s = WithLp.snd := funext fun w => by
    simp only [Function.comp_apply, InteriorGaussianSplit.lineCoordinate,
      IsometryEquiv.symm_apply_apply]
    rfl
  have hmeas : Measurable (WithLp.snd : WithLp 2 (L.factor.Slice s × ℝ) → ℝ) :=
    measurable_snd.comp (WithLp.measurable_ofLp 2 _)
  rw [hcomp,tangentProductProbability_toMeasure,
    Measure.map_map hmeas (WithLp.measurable_toLp 2 _)]
  change ((L.factor.kernelProbability s t hst x : Measure (L.factor.Slice s)).prod
    (gaussianReal z (2 * Real.toNNReal ((t : ℝ) - s)))).snd = _
  simp [InteriorGaussianSplit.lineCoordinate]

/-- Every true P-star ball projects into the Euclidean line-time rectangle
with spatial radius r and temporal radius r squared. -/
theorem InteriorGaussianSplit.project_parabolicBall (L : InteriorGaussianSplit P)
    (p w : P.SpaceTime) (r : ℝ≥0) (hb : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iio h)
    (hw : w ∈ P.parabolicBall p r hb) :
    (L.lineCoordinate w.time w.point, (w.time : ℝ)) ∈
      parabolicProjectionRectangle (L.lineCoordinate p.time p.point, (p.time : ℝ)) r := by
  obtain ⟨hl,hu,hd⟩ := hw
  let b : Iio h := ⟨(p.time : ℝ) - (r ^ 2 : ℝ≥0),hb⟩
  have hbp : b ≤ p.time := sub_le_self _ (NNReal.coe_nonneg _)
  have he := (gaussian_line_separation_le_wassersteinOnePrimal
    (P.kernelProbability b p.time hbp p.point) (P.kernelProbability b w.time hl w.point)
    (L.lipschitz_lineCoordinate b) (L.map_lineCoordinate_kernel b p.time hbp p.point)
    (L.map_lineCoordinate_kernel b w.time hl w.point)).trans_lt hd
  have hdist : dist (L.lineCoordinate p.time p.point) (L.lineCoordinate w.time w.point) < r := by
    rw [edist_dist] at he
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg)).mp (by simpa using he)
  rw [Real.dist_eq,abs_lt] at hdist
  have ht₁ : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ (w.time : ℝ) := hl
  exact ⟨⟨by linarith [hdist.2], by linarith [hdist.1]⟩,
    ⟨by simpa only [NNReal.coe_pow] using ht₁, by simpa only [NNReal.coe_pow] using hu⟩⟩

end RicciFlow.VolumeDichotomy
