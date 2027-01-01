/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateData

/-! # A spatial radius with common support and a prescribed native error budget -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- After fixing the bounded value scale, one actual spatial radius spends any
positive additional error budget and supplies common support on an open band
neighborhood. This conclusion makes no joint-smoothness claim for the coordinate. -/
theorem exists_regularityCompactCoordinate_spatial_radius
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b m C : ℝ} (hQ : 0 < Q) (hab : a < b) (hb : b < Q) (hm : 0 < m)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hC : 0 ≤ C)
    (hunit : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hone : ∀ z ≤ (1 : ℝ), χ z = 1)
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    (u : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun s => u s y)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (u t) y) t)
    (μ : Measure (Icc a b × M)) [IsFiniteMeasure μ]
    (henergy : Integrable (fun z : Icc a b × M =>
      normGradSqFun (localSignScaledMetric hn Q hQ z.1.val) (u z.1.val) z.2) μ)
    {θ : ℝ} (hθ : 0 < θ) :
    let Y := fun t y => regularityValueTruncation m (u t y)
    let G := localSignScaledMetric hn Q hQ
    ∃ R : ℝ, 1 ≤ R ∧ ∃ (U : Set ℝ) (K : Set M),
      IsOpen U ∧ Icc a b ⊆ U ∧ IsCompact K ∧
      (∀ t ∈ U, ∀ y ∉ K, Y t y*regularitySpatialCutoff hn Q χ R t y = 0) ∧
      Integrable (fun z : Icc a b × M => unitCoordinateError G (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2) μ ∧
      (∫ z : Icc a b × M, unitCoordinateError G (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2 ∂μ) ≤
        (∫ z : Icc a b × M, unitCoordinateError G (Icc a b) Y z.1.val z.2 ∂μ)+θ := by
  intro Y G
  have hconv := integral_regularitySpatialCutoff_saturated_error_tendsto hn hdim
    hQ hab hb hm hχ hC hunit hone hzero hd u hspace hheat μ henergy
  obtain ⟨n,hindex⟩ := (hconv.eventually (gt_mem_nhds (lt_add_of_pos_right
    (∫ z : Icc a b × M, unitCoordinateError G (Icc a b) Y z.1.val z.2 ∂μ) hθ))).exists
  let R : ℝ := (n : ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let U : Set ℝ := Ioo (a-1) ((b+Q)/2)
  have htop : (b+Q)/2 < Q := by linarith
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨K,hK,hzeroK⟩ := regularitySpatialCutoff_mul_uniform_support hn hQ htop
    (lt_of_lt_of_le zero_lt_one hR) hzero Y
  obtain ⟨hres,hYe,herr⟩ := regularityCompactCoordinate_saturation_data hn hQ hab hb hm
    u hspace hheat μ henergy
  have hYs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y t) :=
    fun t ht => (regularityValueTruncation_spatial (hspace t ht) hm).1
  have hYt : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun s => Y s y) t := by
    intro t ht y
    have hd := (regularityValueTruncation_hasDerivAt hm (u t y)).comp t (hheat t ht y)
    change HasDerivAt (fun s => Y s y) _ t at hd
    exact hd.differentiableAt
  have hmeas := measurable_regularitySpatialCutoff_error hn hdim hQ hab hb hχ R
    Y hYs hYt hres
  have hcut := integrable_regularitySpatialCutoff_error hn hdim hQ hb hC hR hχ hunit hzero hd
    Y hYs hYt (fun t ht y => regularityValueTruncation_abs_le hm (u t y))
    (uniqueDiffOn_Icc hab) μ hYe herr hmeas.aestronglyMeasurable
  refine ⟨R,hR,U,K,isOpen_Ioo,?_,hK,?_,hcut,hindex.le⟩
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht y hy
    exact hzeroK t ht.2.le y hy

end RicciFlow.VolumeDichotomy
