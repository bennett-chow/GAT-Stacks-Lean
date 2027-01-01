/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.DirectionalAnnulus
import CheegerColdingNaber.Geometry.Comparison.PolarShadowGeometry

/-! The corrected smooth directional comparison of CC I AppendixA.2 (p473).
Open outer sets determine open sets of directions and measurable polar regions.
The final geometric shadow is evaluated by the measure as an outer measure;
its Borel measurability is not assumed or asserted. Transfer to Ricci limits
through the original normalized maps remains a separate open theorem. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.NormalCoordinates Integral.Measure
open scoped Manifold ContDiff _root_.Topology ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An open outer-annulus set is controlled by its actual inner
geodesic shadow, with the corrected cross-multiplied model-annulus factor. -/
theorem volume_open_set_le_radial_shadow
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {q a b c d R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hdR : d < R)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (U : Set M) (hU : IsOpen U)
    (hUsub : U ⊆ {y : M | ENNReal.ofReal c < riemannianEDist I p y ∧
      riemannianEDist I p y ≤ ENNReal.ofReal d}) :
    riemannianVolumeMeasure I M g U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
    ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
      riemannianVolumeMeasure I M g {x : M |
        ENNReal.ofReal a < riemannianEDist I p x ∧
        riemannianEDist I p x ≤ ENNReal.ofReal b ∧
        ∃ z ∈ U, riemannianEDist I p x + riemannianEDist I x z = riemannianEDist I p z} := by
  classical
  let P := normalPolarMap g hEnorm p
  let D := normalPolarDomain g hEnorm p
  let Ω := Prod.fst '' (D ∩ P ⁻¹' U)
  let C := P '' (D ∩ Prod.fst ⁻¹' Ω)
  have hP : Continuous P := normalPolarMap_continuous g hEnorm p
  have hPinj : InjOn P D := normalPolarMap_injOn_domain g hEnorm p
  have hD : IsOpen D := by
    change IsOpen ({z : Metric.sphere (0 : E) 1 × ℝ | 0 < z.2} ∩
      {z | normalFrame g p (z.2 • (z.1 : E)) ∈ SegmentInt g hEnorm p})
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_segInt g hEnorm p).preimage ((normalFrame g p).continuous.comp
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))))
  have hΩ : IsOpen Ω := isOpenMap_fst _ (hD.inter (hU.preimage hP))
  have hC : MeasurableSet C := (hD.measurableSet.inter
    (hΩ.measurableSet.preimage measurable_fst)).image_of_continuousOn_injOn
      hP.continuousOn (hPinj.mono inter_subset_left)
  have hstar : ∀ u : Metric.sphere (0 : E) 1, ∀ s ∈ normalPolarRayDomain g hEnorm p u,
      s < R → ∀ t : ℝ, 0 < t → t ≤ s → P (u, s) ∈ C → P (u, t) ∈ C := by
    intro u s hs _ t ht hts hmem
    obtain ⟨w, hw, heq⟩ := hmem
    have hw' : w = (u, s) := hPinj hw.1 hs heq
    have huΩ : u ∈ Ω := by simpa only [hw', mem_preimage, Prod.fst] using hw.2
    have htD : t ∈ normalPolarRayDomain g hEnorm p u := by
      rw [normalPolarRayDomain_eq_cutTime] at hs ⊢
      exact ⟨ht, (ENNReal.ofReal_le_ofReal hts).trans_lt hs.2⟩
    exact ⟨(u, t), ⟨htD, huΩ⟩, rfl⟩
  let A : ℝ → ℝ → Set M := fun l r => {y | ENNReal.ofReal l < riemannianEDist I p y ∧
    riemannianEDist I p y ≤ ENNReal.ofReal r}
  have hA (l r : ℝ) : MeasurableSet (A l r) := by
    have hd : Continuous (fun y : M => riemannianEDist I p y) :=
      (continuous_riemannianEDist_to (I := I) p).congr (fun _ => Manifold.riemannianEDist_comm)
    exact hd.measurable measurableSet_Ioc
  let μ := riemannianVolumeMeasure I M g
  have hpolar (S : Set M) (hS : MeasurableSet S) :
      μ S = ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t in normalPolarRayDomain g hEnorm p u,
          S.indicator (fun _ => (1 : ℝ≥0∞)) (P (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
          ∂(volume : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
    simpa only [μ, P, normalPolarMap, lintegral_indicator hS, setLIntegral_one] using
      lintegral_polarJacobian_minimizingInterior g hEnorm p
        (S.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hS)
  have houter : μ U ≤ μ (C ∩ A c d) := by
    rw [hpolar U hU.measurableSet, hpolar (C ∩ A c d) (hC.inter (hA c d))]
    apply lintegral_mono
    intro u
    apply setLIntegral_mono' (measurableSet_normalPolarRayDomain g hEnorm p u)
    intro t ht
    apply mul_le_mul' _ le_rfl
    by_cases hmem : P (u, t) ∈ U
    · have huΩ : u ∈ Ω := ⟨(u, t), ⟨ht, hmem⟩, rfl⟩
      have hc : P (u, t) ∈ C := ⟨(u, t), ⟨ht, huΩ⟩, rfl⟩
      have hCA : P (u, t) ∈ C ∩ A c d := ⟨hc, hUsub hmem⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hCA]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  have hinner : C ∩ A a b ⊆ {x : M |
      ENNReal.ofReal a < riemannianEDist I p x ∧
      riemannianEDist I p x ≤ ENNReal.ofReal b ∧
      ∃ z ∈ U, riemannianEDist I p x + riemannianEDist I x z = riemannianEDist I p z} := by
    intro x hx
    obtain ⟨⟨u, t⟩, hDΩ, hxt⟩ := hx.1
    have htD : t ∈ normalPolarRayDomain g hEnorm p u := hDΩ.1
    have huΩ : u ∈ Ω := hDΩ.2
    obtain ⟨⟨v, s⟩, hsU, hvu⟩ := huΩ
    have hvu' : v = u := hvu
    subst v
    have hsD : s ∈ normalPolarRayDomain g hEnorm p u := hsU.1
    have hsU' : P (u, s) ∈ U := hsU.2
    have hcpos : 0 ≤ c := (ha.trans hab).trans hbc
    have hc_lt_s : c < s := by
      have hh := (hUsub hsU').1
      change ENNReal.ofReal c < riemannianEDist I p (normalPolarMap g hEnorm p (u, s)) at hh
      rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u hsD] at hh
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hcpos).mp hh
    have ht_le_b : t ≤ b := by
      have hh := hx.2.2
      rw [← hxt] at hh
      change riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) ≤ ENNReal.ofReal b at hh
      rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u htD] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (ha.trans hab)).mp hh
    refine ⟨hx.2.1, hx.2.2, P (u, s), hsU', ?_⟩
    rw [← hxt]
    exact normalPolar_distance_add g hEnorm p u htD.1
      (ht_le_b.trans (hbc.trans hc_lt_s.le)) hsD
  have hcomp := volume_directional_annulus_le g hEnorm hn p hq ha hab hbc hcd hdR hRic C hC hstar
  exact (mul_le_mul' houter le_rfl).trans
    (hcomp.trans (mul_le_mul' le_rfl (measure_mono hinner)))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
