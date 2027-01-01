/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.WeightedSphereMomentsContinuity
import RicciFlow.Geometry.Integration.RiemannianMoments
import RicciFlow.Geometry.Metric.SmoothMetricVolumeDensity

/-!
# Weighted moments for varying Riemannian metrics

The scalar mass, vector moment and genuine integrated objective depend jointly
continuously on the smooth metric and the continuous weight and vector map.
On positive weights and nonconstant unit maps, the actual unique minimizer and
its attained value vary continuously. The vector space need not be finite dimensional.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace RiemannianMoments

/-- The literal positive-weight, nonconstant unit-map domain with its inherited topology. -/
abbrev Admissible (M V : Type*) [TopologicalSpace M] [NormedAddCommGroup V] :=
  {p : C(M, ℝ) × C(M, V) //
    (∀ x, 0 < p.1 x) ∧ (∀ x, ‖p.2 x‖ = 1) ∧ ∃ x y, p.2 x ≠ p.2 y}

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- Actual mass transfer to a fixed metric uses the actual continuous density weight. -/
theorem mass_eq_mass_density_mul (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (w : C(M, ℝ)) :
    WeightedSphereMoments.mass μ(g) w = WeightedSphereMoments.mass μ(q)
      (SmoothMapTopology.toContinuousMap (riemannianVolumeDensitySmoothMap q g) * w) :=
  integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g w

omit [CompleteSpace V] in
/-- Actual vector-moment transfer uses the same density weight and the original vector map. -/
theorem moment_eq_moment_density_mul (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (w : C(M, ℝ)) (f : C(M, V)) :
    WeightedSphereMoments.moment μ(g) w f = WeightedSphereMoments.moment μ(q)
      (SmoothMapTopology.toContinuousMap (riemannianVolumeDensitySmoothMap q g) * w) f := by
  unfold WeightedSphereMoments.moment
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (mul_smul _ _ _).symm

private theorem continuous_density_weight (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × C(M, ℝ) =>
      SmoothMapTopology.toContinuousMap (riemannianVolumeDensitySmoothMap q z.1) * z.2) :=
  ((SmoothMapTopology.continuous_toContinuousMap.comp
    (continuous_riemannianVolumeDensitySmoothMap_right q)).comp continuous_fst).mul continuous_snd

/-- Actual mass varies jointly with the smooth metric and continuous weight. -/
theorem continuous_mass :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × C(M, ℝ) =>
      WeightedSphereMoments.mass μ(z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace z.1
  have hc := (WeightedSphereMoments.continuous_mass μ(z.1)).comp
    (continuous_density_weight z.1)
  exact (hc.congr (fun y => (mass_eq_mass_density_mul z.1 y.1 y.2).symm)).continuousAt

/-- Actual vector moments are jointly continuous in metric, weight and vector map. -/
theorem continuous_moment :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × (C(M, ℝ) × C(M, V)) =>
      WeightedSphereMoments.moment μ(z.1) z.2.1 z.2.2) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  rw [continuous_iff_continuousAt]
  intro z
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace z.1
  have hw := (continuous_density_weight z.1).comp
    (continuous_fst.prodMk continuous_snd.fst :
      Continuous (fun y : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
        (C(M, ℝ) × C(M, V)) => (y.1, y.2.1)))
  have hc := (WeightedSphereMoments.continuous_moment (V := V) μ(z.1)).comp
    (hw.prodMk continuous_snd.snd)
  exact (hc.congr (fun y =>
    (moment_eq_moment_density_mul z.1 y.1 y.2.1 y.2.2).symm)).continuousAt

/-- The actual mass and vector moment form a jointly continuous coefficient pair. -/
theorem continuous_coefficients :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × (C(M, ℝ) × C(M, V)) =>
      (WeightedSphereMoments.mass μ(z.1) z.2.1,
        WeightedSphereMoments.moment μ(z.1) z.2.1 z.2.2)) :=
  ((continuous_mass (E := E) (M := M)).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_moment

/-- The genuine integral objective has exactly its actual mass and moment as coefficients. -/
theorem objective_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (w : C(M, ℝ)) (f : C(M, V)) (c : V) :
    WeightedSphereMoments.objective μ(g) w f c =
      HyperbolicMinimization.objective (WeightedSphereMoments.mass μ(g) w)
        (WeightedSphereMoments.moment μ(g) w f) c := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact WeightedSphereMoments.objective_eq μ(g) w f c

/-- The actual integrated objective is jointly continuous also in its optimization variable. -/
theorem continuous_objective :
    Continuous (fun z : (SmoothRiemannianMetric 𝓘(ℝ, E) M ×
        (C(M, ℝ) × C(M, V))) × V =>
      WeightedSphereMoments.objective μ(z.1.1) z.1.2.1 z.1.2.2 z.2) := by
  let Z := (SmoothRiemannianMetric 𝓘(ℝ, E) M × (C(M, ℝ) × C(M, V))) × V
  have hA : Continuous (fun z : Z => WeightedSphereMoments.mass μ(z.1.1) z.1.2.1) :=
    (continuous_coefficients (E := E) (M := M) (V := V)).fst.comp continuous_fst
  have hB : Continuous (fun z : Z =>
      WeightedSphereMoments.moment μ(z.1.1) z.1.2.1 z.1.2.2) :=
    (continuous_coefficients (E := E) (M := M) (V := V)).snd.comp continuous_fst
  have hc := (hA.mul (((continuous_const (y := (1 : ℝ))).add (continuous_snd.norm.pow 2)).sqrt)).sub
    (hB.inner continuous_snd)
  exact hc.congr (fun z => (objective_eq z.1.1 z.1.2.1 z.1.2.2 z.2).symm)

/-- The actual varying-measure objective has exactly the displayed unique global minimizer. -/
theorem isMinOn_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (w : C(M, ℝ)) (f : C(M, V)) (hw : ∀ x, 0 < w x)
    (hf : ∀ x, ‖f x‖ = 1) (hspread : ∃ x y, f x ≠ f y) (c : V) :
    IsMinOn (WeightedSphereMoments.objective μ(g) w f) univ c ↔
      c = HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(g) w)
        (WeightedSphereMoments.moment μ(g) w f) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  exact WeightedSphereMoments.isMinOn_iff μ(g) w f hw hf hspread c

/-- The explicit parameter attains the stated value of the genuine integral objective. -/
theorem objective_minimizer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (w : C(M, ℝ)) (f : C(M, V)) (hw : ∀ x, 0 < w x)
    (hf : ∀ x, ‖f x‖ = 1) (hspread : ∃ x y, f x ≠ f y) :
    WeightedSphereMoments.objective μ(g) w f
      (HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(g) w)
        (WeightedSphereMoments.moment μ(g) w f)) =
      Real.sqrt ((WeightedSphereMoments.mass μ(g) w) ^ 2 -
        ‖WeightedSphereMoments.moment μ(g) w f‖ ^ 2) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  exact WeightedSphereMoments.objective_minimizer μ(g) w f hw hf hspread

/-- The unique minimizing parameter varies continuously on the literal admissible domain. -/
theorem continuous_minimizer :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × Admissible M V =>
      HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(z.1) z.2.val.1)
        (WeightedSphereMoments.moment μ(z.1) z.2.val.1 z.2.val.2)) := by
  have hc := (continuous_coefficients (E := E) (M := M) (V := V)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × Admissible M V =>
        (z.1, z.2.val)))
  exact HyperbolicMinimization.continuous_minimizer.comp
    (hc.subtype_mk fun z => norm_moment_lt_mass z.1 z.2.val.1 z.2.val.2
      z.2.property.1 z.2.property.2.1 z.2.property.2.2)

/-- The attained value of the actual objective varies continuously on the admissible domain. -/
theorem continuous_minimum_value :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × Admissible M V =>
      WeightedSphereMoments.objective μ(z.1) z.2.val.1 z.2.val.2
        (HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(z.1) z.2.val.1)
          (WeightedSphereMoments.moment μ(z.1) z.2.val.1 z.2.val.2))) :=
  (continuous_objective (E := E) (M := M) (V := V)).comp
    (f := fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × Admissible M V =>
      ((z.1, z.2.val), HyperbolicMinimization.minimizer
        (WeightedSphereMoments.mass μ(z.1) z.2.val.1)
        (WeightedSphereMoments.moment μ(z.1) z.2.val.1 z.2.val.2)))
    ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_minimizer)

/-- Continuous metric, weight and vector-map families have continuous actual coefficients. -/
theorem continuous_coefficients_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {w : P → C(M, ℝ)} {f : P → C(M, V)}
    (hg : Continuous g) (hw : Continuous w) (hf : Continuous f) :
    Continuous (fun p => (WeightedSphereMoments.mass μ(g p) (w p),
      WeightedSphereMoments.moment μ(g p) (w p) (f p))) :=
  (continuous_coefficients (E := E) (M := M) (V := V)).comp
    (f := fun p => (g p, (w p, f p))) (hg.prodMk (hw.prodMk hf))

/-- Converging metrics, weights and vector maps preserve the actual coefficient limit. -/
theorem tendsto_coefficients {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {q : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {w : P → C(M, ℝ)} {w₀ : C(M, ℝ)} {f : P → C(M, V)} {f₀ : C(M, V)}
    (hg : Tendsto g l (𝓝 q)) (hw : Tendsto w l (𝓝 w₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun p => (WeightedSphereMoments.mass μ(g p) (w p),
      WeightedSphereMoments.moment μ(g p) (w p) (f p))) l
      (𝓝 (WeightedSphereMoments.mass μ(q) w₀, WeightedSphereMoments.moment μ(q) w₀ f₀)) :=
  ((continuous_coefficients (E := E) (M := M) (V := V)).tendsto (q, (w₀, f₀))).comp
    (f := fun p => (g p, (w p, f p))) (hg.prodMk_nhds (hw.prodMk_nhds hf))

/-- Every continuous admissible parameter family has continuous actual minimizing parameters. -/
theorem continuous_minimizer_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a : P → Admissible M V}
    (hg : Continuous g) (ha : Continuous a) :
    Continuous (fun p => HyperbolicMinimization.minimizer
      (WeightedSphereMoments.mass μ(g p) (a p).val.1)
      (WeightedSphereMoments.moment μ(g p) (a p).val.1 (a p).val.2)) :=
  (continuous_minimizer (E := E) (M := M) (V := V)).comp
    (f := fun p => (g p, a p)) (hg.prodMk ha)

/-- Every convergent admissible parameter filter preserves the actual minimizer limit. -/
theorem tendsto_minimizer {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {q : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {a : P → Admissible M V} {a₀ : Admissible M V}
    (hg : Tendsto g l (𝓝 q)) (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun p => HyperbolicMinimization.minimizer
      (WeightedSphereMoments.mass μ(g p) (a p).val.1)
      (WeightedSphereMoments.moment μ(g p) (a p).val.1 (a p).val.2)) l
      (𝓝 (HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(q) a₀.val.1)
        (WeightedSphereMoments.moment μ(q) a₀.val.1 a₀.val.2))) :=
  ((continuous_minimizer (E := E) (M := M) (V := V)).tendsto (q, a₀)).comp
    (f := fun p => (g p, a p)) (hg.prodMk_nhds ha)

end RiemannianMoments
