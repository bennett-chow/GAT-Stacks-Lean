/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Smooth
import RicciFlow.Analysis.Integration.Measure.HausdorffLocalComparison

/-! # Area of transverse-coordinate and height images on the physical manifold -/
noncomputable section
open Set Manifold Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure RicciFlow.Analysis.Manifold.Coarea
open scoped ContDiff Manifold ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem projected_level_volume_le (g : SmoothRiemannianMetric I M)
    (Z : M → EuclideanSpace ℝ (Fin 3)) {K : ℝ≥0}
    (hZ : ∀ p q, edist (Z p) (Z q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q) (T : Set M) :
    volume (Z '' T) ≤ (K : ℝ≥0∞)^3 * riemannianHausdorffMeasure g 3 T := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hL : LipschitzOnWith K Z T := by
    intro p _ q _
    exact hZ p q
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, riemannianHausdorffMeasure] using
    euclideanHausdorffMeasure_image_le_of_lipschitzOn hL 3

/-- The image-volume estimate needed on all omitted physical points. Only the
transverse coordinates have a Lipschitz assumption. For the height, the cost is
the integral of its first derivative over the selected physical region. -/
theorem physical_height_image_le_coarea (g : SmoothRiemannianMetric I M)
    (Z : M → EuclideanSpace ℝ (Fin 3)) {K : ℝ≥0}
    (hZ : ∀ p q, edist (Z p) (Z q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {V : Set M}
    (hV : MeasurableSet V) (himg : MeasurableSet ((fun p => (Z p, h p)) '' V)) :
    (volume.prod volume) ((fun p => (Z p, h p)) '' V) ≤ (K : ℝ≥0∞)^3 *
      ∫⁻ p in V, ENNReal.ofReal (Real.sqrt (g.inner p (gradientFun g h p) (gradientFun g h p)))
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let m := riemannianHausdorffMeasure g 3
  have hc := coarea_smooth_compactSupport g hh (HasCompactSupport.of_compactSpace h)
    (w := V.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hV)
  have hf (a : ℝ) : (fun z => (z,a)) ⁻¹' ((fun p => (Z p, h p)) '' V) =
      Z '' (V ∩ {p | h p = a}) := by
    ext z
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p, ⟨hp, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
    · rintro ⟨p, ⟨hp, he⟩, rfl⟩
      exact ⟨p, hp, Prod.ext rfl he⟩
  have hm (a : ℝ) : (∫⁻ p in {p | h p = a}, V.indicator (fun _ => (1 : ℝ≥0∞)) p ∂m)
      = m (V ∩ {p | h p = a}) := by
    rw [lintegral_indicator hV, setLIntegral_one, Measure.restrict_apply hV]
  have hl := hc.2
  simp_rw [show ∀ p, ENNReal.ofReal (Real.sqrt (g.inner p (gradientFun g h p) (gradientFun g h p)))
      * V.indicator (fun _ => (1 : ℝ≥0∞)) p =
      V.indicator (fun p => ENNReal.ofReal (Real.sqrt
        (g.inner p (gradientFun g h p) (gradientFun g h p)))) p from
    fun p => by by_cases hp : p ∈ V <;> simp [hp]] at hl
  rw [lintegral_indicator hV] at hl
  rw [Measure.prod_apply_symm himg, hl, ← lintegral_const_mul' _ _
    (show (K : ℝ≥0∞)^3 ≠ ⊤ by finiteness)]
  apply lintegral_mono
  intro a
  dsimp only
  rw [hf, hm]
  exact projected_level_volume_le g Z hZ _

end BryantBlueprint.SphericalEnd
