import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.AreaChart
import DifferentialGeometry.Geometry.Comparison.Volume.SmallRadius

/-! The sharp area inequality for original dimension-matched Riemannian coordinate maps. -/

noncomputable section
open Manifold Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem euclidean_volume_apply_eq (S : Set (Euc n)) (m m' : MeasurableSpace (Euc n))
    [h : @BorelSpace (Euc n) _ m] [h' : @BorelSpace (Euc n) _ m'] :
    (@volume (Euc n) (@measureSpaceOfInnerProductSpace (Euc n) _ _ _ m h)) S =
      (@volume (Euc n) (@measureSpaceOfInnerProductSpace (Euc n) _ _ _ m' h')) S := by
  have hm : m = m' := h.measurable_eq.trans h'.measurable_eq.symm
  subst m'; rfl

/-- The comparison model's unit volume agrees with the native Euclidean
target measure used by the slicing theorem. -/
theorem euclidean_volume_unit_ball_eq_ofReal_model (n : ℕ) (hn : 0 < n) :
    volume (Metric.ball (0 : Euc n) 1) =
      ENNReal.ofReal (Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume n) := by
  let m₀ : MeasurableSpace (Euc n) := inferInstance
  have h₀ : @BorelSpace (Euc n) _ m₀ := inferInstance
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : MeasurableSpace (Euc n) := borel _
  let : BorelSpace (Euc n) := ⟨rfl⟩
  apply (euclidean_volume_apply_eq _ m₀ (borel (Euc n)) (h := h₀)).trans
  simpa only [finrank_euclideanSpace_fin] using
    Geometry.Riemannian.VolumeComparison.volume_unitBall_eq_ofReal_euclideanUnitBallVolume
      (E := Euc n)

private theorem volume_image_bound_in_one_chart (g : SmoothRiemannianMetric (𝓡 n) M)
    (F : M → Euc n) (p : M) {S : Set M} (hS : MeasurableSet S)
    (hs : S ⊆ (chartAt (Euc n) p).source) (hF : ∀ z ∈ S, MDifferentiableAt (𝓡 n) (𝓡 n) F z)
    {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ z ∈ S, ∀ i : Fin n, Real.sqrt (normGradSqFun g (fun x => F x i) z) ≤ K) :
    volume (F '' S) ≤ ENNReal.ofReal (K ^ n) * riemannianVolumeMeasure (𝓡 n) M g S := by
  let : MeasurableSpace (Euc n) := borel _
  let : BorelSpace (Euc n) := ⟨rfl⟩
  let χ := chartAt (Euc n) p
  let A := (Subtype.val : χ.target → Euc n) '' ((χ.target.domRestrict χ.symm) ⁻¹' S)
  have hCont := continuousOn_iff_continuous_domRestrict.mp χ.continuousOn_symm
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe χ.open_target.measurableSet)
    |>.measurableSet_image.mpr (hCont.measurable hS)
  have hAU : A ⊆ χ.target := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have heq : χ.symm '' A = S := by
    ext z; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
    · intro hz; refine ⟨χ z, ?_, χ.left_inv (hs hz)⟩
      refine ⟨⟨χ z, χ.map_source (hs hz)⟩, ?_, rfl⟩
      change χ.symm (χ z) ∈ S; rwa [χ.left_inv (hs hz)]
  have hzS (z : Euc n) (hz : z ∈ A) : χ.symm z ∈ S := heq ▸ mem_image_of_mem χ.symm hz
  have hψ : ContMDiffOn (𝓡 n) (𝓡 n) 1 χ.symm χ.target := contMDiffOn_chart_symm
  have H := volume_image_le_of_gradient_bound_on_parameterized_piece g χ.symm F χ.open_target
    hA hAU hψ (χ.symm.injOn.mono hAU) (fun z hz => hF _ (hzS z hz)) hK
    (fun z hz => hgrad _ (hzS z hz))
  rw [heq] at H
  exact (euclidean_volume_apply_eq _ _ _).le.trans H

/-- The image of a measurable Riemannian source set by n scalar coordinates
has Euclidean volume at most Kⁿ times the source volume if each coordinate
has gradient norm at most K. The conclusion uses the full image measure. -/
theorem volume_image_le_pow_mul_of_coordinate_gradient_bound
    (g : SmoothRiemannianMetric (𝓡 n) M) (F : M → Euc n) {U : Set M} (hU : MeasurableSet U)
    (hF : ∀ z ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) F z) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ z ∈ U, ∀ i : Fin n, Real.sqrt (normGradSqFun g (fun x => F x i) z) ≤ K) :
    volume (F '' U) ≤ ENNReal.ofReal (K ^ n) * riemannianVolumeMeasure (𝓡 n) M g U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  obtain ⟨S, hSc, hcover⟩ :
      ∃ S : Set M, S.Countable ∧ ⋃ (x : M) (_ : x ∈ S), (chartAt (Euc n) x).source = univ :=
    countable_cover_nhds_of_sigmaCompact (fun x : M => chart_source_mem_nhds (Euc n) x)
  have hS₀ : S.Nonempty := by
    have h := hcover.ge (mem_univ z)
    obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp h; exact ⟨s, hs⟩
  obtain ⟨p, hp⟩ := hSc.exists_eq_range hS₀
  let W (j : ℕ) := U ∩ (chartAt (Euc n) (p j)).source
  let P := disjointed W
  have hW (j) : MeasurableSet (W j) := hU.inter (chartAt (Euc n) (p j)).open_source.measurableSet
  have hP (j) : MeasurableSet (P j) := MeasurableSet.disjointed hW _
  have hPU (j) : P j ⊆ U := (disjointed_subset W j).trans inter_subset_left
  have hcov : ⋃ j, P j = U := by
    rw [show P = _ from rfl, iUnion_disjointed]
    ext x; constructor
    · exact fun hx => (mem_iUnion.mp hx).elim fun _ h => h.1
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover.ge (mem_univ x))
      obtain ⟨j, rfl⟩ := hp ▸ ha
      exact mem_iUnion.mpr ⟨j, hx, hxa⟩
  have hbound (j : ℕ) := volume_image_bound_in_one_chart g F (p j) (hP j)
    ((disjointed_subset W j).trans inter_subset_right) (fun z hz => hF z (hPU j hz)) hK
    (fun z hz => hgrad z (hPU j hz))
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  calc
    _ = volume (⋃ j, F '' P j) := by rw [← image_iUnion, hcov]
    _ ≤ ∑' j, volume (F '' P j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (K ^ n) * μ (P j) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (K ^ n) * μ U := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed W) hP, hcov]

end DifferentialGeometry
