/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.VolumeBand
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.SharpLevelHausdorff
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.LevelBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection

/-! # Sharp sublevel volume growth on the spherical end

The coarea formula uses the ambient Hausdorff areas of the true level sets.
The outward gradient speed tends to one by Hamilton normalization and scalar decay.
-/
noncomputable section
open Set Filter Metric Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Integration.Measure
open RicciFlow.Analysis.Manifold.Coarea
open scoped Topology ContDiff Manifold ENNReal
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In any normalized end chart, the true volume enclosed by every sufficiently
high real potential level is bounded by a constant times its height to the power
five halves. The finite core condition also applies to open orbifold exteriors. -/
theorem _root_.BryantBlueprint.SphericalLevelBounds.sublevel_volume_five_halves
    (h : SphericalLevelBounds C) (hs : PositiveSolitonChart g f) {a : ℝ} (ha : C.start < a)
    (hfin : riemannianVolumeMeasure I₄ M g {x | f x ≤ a} ≠ ⊤) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ t} ≤ K * t ^ (5 / 2 : ℝ) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let σ := riemannianHausdorffMeasure g 3
  have hR := C.scalar_zero_of_leading h.scalar_leading
  obtain ⟨A,hA⟩ := C.tail_to_potential (P := fun x => metricScalarAt g x < 1/2)
    (hR.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨_,_,K,hK,harea⟩ := h.uniform_round.hausdorff_area_three_halves C
  obtain ⟨B,hB⟩ := eventually_atTop.mp harea
  let U := max (max 1 C.start) (max A B) + 1
  have hu₁ : 1 ≤ U := (le_max_left 1 C.start).trans
    ((le_max_left ..).trans (le_add_of_nonneg_right (by norm_num)))
  have hu : C.start < U := (le_max_right 1 C.start).trans_lt
    ((le_max_left ..).trans_lt (lt_add_one _))
  have hua : A ≤ U := (le_max_left A B).trans
    ((le_max_right ..).trans (le_add_of_nonneg_right (by norm_num)))
  have hub : B ≤ U := (le_max_right A B).trans
    ((le_max_right ..).trans (le_add_of_nonneg_right (by norm_num)))
  have hcore : μ {x | f x ≤ U} ≠ ⊤ := C.finite_sublevels_of_finite_sublevel ha hfin U
  refine ⟨μ.real {x | f x ≤ U} + 2*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop U] with t ht
  have ht₁ := hu₁.trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hbnd := volume_band_le_of_gradient_floor (n := 3) g f.contMDiff
    (a := U) (b := t) (L := 2) (by norm_num) (fun x hx => by
      have hRs := hA x (hua.trans hx.1.le)
      have hE := hs.hamilton x
      change metricScalarAt g x + g.inner x (gradientFun g f x) (gradientFun g f x) = 1 at hE
      have hpos : 0 ≤ g.inner x (gradientFun g f x) (gradientFun g f x) := by linarith
      have hl := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) hpos).mpr (by linarith)
      linarith)
    (A := ENNReal.ofReal (K*t^(3/2:ℝ))) (fun s hst => by
      have hc := hu.trans hst.1
      have hm := C.hausdorff_level_eq_induced ⟨s,hc⟩
      have hne : σ {x | f x = s} ≠ ⊤ := by
        rw [show σ {x | f x = s} = _ from hm]
        let : IsFiniteMeasure (riemannianVolumeMeasure (𝓡 3) _ (C.inducedLevelMetric ⟨s,hc⟩)) :=
          riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
        exact measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne]
      apply ENNReal.ofReal_le_ofReal
      apply (hB s (hub.trans hst.1.le)).2.trans
      gcongr
      · exact zero_le_one.trans (hu₁.trans hst.1.le)
      · exact hst.2)
  let D := f ⁻¹' Ioc U t
  have hD : μ D ≤ ENNReal.ofReal (2*K*t^(5/2:ℝ)) := by
    refine hbnd.trans ?_
    have he : t^(3/2:ℝ)*t = t ^ (5 / 2 : ℝ) := by
      rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add ht₀,Real.rpow_one]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2*(K*t^(3/2:ℝ))*t := by gcongr; linarith
      _ = _ := by rw [← he]; ring
  have hsub : {x : M | f x ≤ t} ⊆ {x | f x ≤ U} ∪ D :=
    fun x hx => (le_or_gt (f x) U).elim Or.inl (fun h => Or.inr ⟨h,hx⟩)
  have hvol := (measure_mono (μ := μ) hsub).trans ((measure_union_le _ _).trans
    (add_le_add_right hD _))
  have hRpow : 1 ≤ t^(5/2:ℝ) := Real.one_le_rpow ht₁ (by norm_num)
  have hsumm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcore,ENNReal.ofReal_ne_top⟩) hvol
  rw [ENNReal.toReal_add hcore ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hsumm
  refine hsumm.trans ?_
  change μ.real _ + _ ≤ _
  rw [add_mul]
  gcongr
  exact le_mul_of_one_le_right ENNReal.toReal_nonneg hRpow

end BryantBlueprint.NormalEndChart
