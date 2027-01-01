/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSpatialInput

/-!
# Scalar curvature on smooth marked cylindrical slabs

In the geometry of BCDMZ Proposition 3.8, the small parameter multiplying distances
is the square root of the parameter multiplying the metric. Smooth convergence gives
a uniform limit for the physical scalar divided by the square of the distance scale.
This holds over the entire compact middle slab, even for moving angular centers.
-/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw
namespace BryantBlueprint.MarkedRoundCylinderConvergence
open SphericalEnd
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => RoundLink
local notation "V" => E₃ × ℝ
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} (D : MarkedRoundCylinderConvergence g)

omit [T3Space M] in
/-- On one angular chart, the marked embeddings restrict after a common finite shift
to genuine local diffeomorphisms on the whole model vector space. They agree with the
original maps on the open slab on which the Gram jets are tested. -/
theorem exists_product_charts_on_window {A : ℝ} (hA : 0 < A) (hgram : D.GramOn A)
    (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) :
    ∃ (N : ℕ) (φ : ℕ → V → M) (hφ : ∀ n, IsLocalDiffeomorph 𝓘(ℝ, V) I₄ ∞ (φ n)),
      (∀ n (z : V), z.2 ∈ Ioo (-A) A → φ n z = D.chart (n+N) (a z.1,z.2)) ∧
      ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-A) A)
        (fun n => chartGramOnE (spatialChartMetric g (D.scale (n+N)) (D.scale_pos _) (φ n)
          (hφ n)) 0 i j)
        (chartGramOnE (roundPatchMetric D.linkScale D.linkScale_pos a ha) 0 i j) := by
  obtain ⟨B, β, hB, hβ, hfix, hβB⟩ := exists_bounded_axial_reparametrization A hA.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp (D.contains_slabs B (by linarith))
  let off := fun n : ℕ => n + N
  have hoff : StrictMono off := fun _ _ h => Nat.add_lt_add_right h N
  let φ := fun n (z : V) => D.chart (off n) (a z.1, β z.2)
  have hdom (n : ℕ) (z : V) : (a z.1, β z.2) ∈ (D.chart (off n)).source :=
    hN (off n) (Nat.le_add_left _ _) ⟨mem_univ _, abs_le.mp (hβB _).le⟩
  let hφ (n : ℕ) := markedCompressedChart_local a ha β hβ (D.chart (off n)) (hdom n)
  let G n := spatialChartMetric g (D.scale (off n)) (D.scale_pos _) (φ n) (hφ n)
  let G₀ := roundPatchMetric D.linkScale D.linkScale_pos a ha
  let U := (univ : Set E₃) ×ˢ Ioo (-A) A
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hg (i j) : MapCInfConvergenceOnCompacts U (fun n => chartGramOnE (G n) 0 i j)
      (chartGramOnE G₀ 0 i j) :=
    ((hgram a ha i j).comp_tendsto_atTop hoff.tendsto_atTop).congr hU
      (fun n => markedCompressedChart_gram_eq a ha β hβ hfix _ (hdom n) _ (D.scale_pos _) i j)
      (fun _ _ => rfl)
  refine ⟨N,φ,hφ,fun n z hz => ?_,hg⟩
  change D.chart _ (a z.1,β z.2) = _
  rw [hfix (Ioo_subset_Icc_self hz)]
  rfl

omit [T3Space M] in
/-- Product charts on the defining central window of marked convergence. -/
theorem exists_product_charts_on_tail (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) :
    ∃ (N : ℕ) (φ : ℕ → V → M) (hφ : ∀ n, IsLocalDiffeomorph 𝓘(ℝ, V) I₄ ∞ (φ n)),
      (∀ n (z : V), z.2 ∈ Ioo (-3 : ℝ) 3 → φ n z = D.chart (n+N) (a z.1,z.2)) ∧
      ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
        (fun n => chartGramOnE (spatialChartMetric g (D.scale (n+N)) (D.scale_pos _) (φ n)
          (hφ n)) 0 i j)
        (chartGramOnE (roundPatchMetric D.linkScale D.linkScale_pos a ha) 0 i j) :=
  D.exists_product_charts_on_window (by norm_num) D.gram a ha

private theorem scaled_scalar_on_disk {A b : ℝ} (hA : 0 < A) (hb : b < A) (hgram : D.GramOn A)
    (a : E₃ → S) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a)
    (r : ℝ) :
    TendstoUniformlyOn (fun n (z : V) => (D.scale n ^ 2)⁻¹ *
      metricScalarAt g (D.chart n (a z.1,z.2))) (fun _ => 6 / D.linkScale) atTop
      (closedBall (0 : E₃) r ×ˢ Icc (-b) b) := by
  obtain ⟨N,φ,hφ,hfix,hg⟩ := D.exists_product_charts_on_window hA hgram a ha
  let G n := spatialChartMetric g (D.scale (n+N)) (D.scale_pos _) (φ n) (hφ n)
  let G₀ := roundPatchMetric D.linkScale D.linkScale_pos a ha
  let U := (univ : Set E₃) ×ˢ Ioo (-A) A
  let K := closedBall (0 : E₃) r ×ˢ Icc (-b) b
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : K ⊆ U := fun z hz => ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hsc := tendstoUniformlyOn_of_cPConvergence
    (((coordinate_metric_fields_converge G G₀ hU hg).2.2.1) K hK hKU 0)
  rw [Metric.tendstoUniformlyOn_iff] at hsc ⊢
  intro ε hε
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hsc ε hε)
  filter_upwards [eventually_ge_atTop (n₀ + N)] with n hn z hz
  have hp : n₀ ≤ n-N := by omega
  have hindex : n-N+N = n := by omega
  have h := hn₀ (n-N) hp z hz
  have hs : metricScalarAt (G (n-N)) z =
      (D.scale n ^ 2)⁻¹ * metricScalarAt g (D.chart n (a z.1,z.2)) := by
    change metricScalarAt (localPullMetric _ _ _) z = _
    rw [metricScalarAt_localPull,metricScalarAt_scaleMetric]
    rw [hfix _ z (by constructor <;> linarith [hz.2.1, hz.2.2]),hindex]
  have hs₀ : metricScalarAt G₀ z = 6 / D.linkScale :=
    (metricScalarAt_localPull _ _ _ z).trans (scalar_shrinking_cylinder D.linkScale_pos _)
  simpa only [hs,hs₀] using h

/-- On the full compact slab, the scalar of the rescaled metric converges uniformly
to the scalar of the round product. -/
theorem scaled_scalar_uniform_on_slab {A b : ℝ} (hA : 0 < A) (hb : b < A)
    (hgram : D.GramOn A) :
    TendstoUniformlyOn (fun n z => (D.scale n ^ 2)⁻¹ * metricScalarAt g (D.chart n z))
      (fun _ => 6 / D.linkScale) atTop (univ ×ˢ Icc (-b) b) := by
  obtain ⟨p,p',hp,hp',hpp⟩ := exists_distinct_angular_poles D.angle
  obtain ⟨a,a',ha,ha',_,_,r,_,hcover⟩ := exists_centered_angular_disks D.angle p p' hp hp' hpp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h₁ := D.scaled_scalar_on_disk hA hb hgram a ha r
  have h₂ := D.scaled_scalar_on_disk hA hb hgram a' ha' r
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h₁) ε hε,
    (Metric.tendstoUniformlyOn_iff.mp h₂) ε hε] with n hn hm z hz
  rcases hcover z.1 with ⟨u,hu,heu⟩ | ⟨u,hu,heu⟩
  · simpa only [heu,Prod.eta] using hn (u,z.2) ⟨hu,hz.2⟩
  · simpa only [heu,Prod.eta] using hm (u,z.2) ⟨hu,hz.2⟩

/-- Uniform scalar convergence on the central closed slab. -/
theorem scaled_scalar_uniform :
    TendstoUniformlyOn (fun n z => (D.scale n ^ 2)⁻¹ * metricScalarAt g (D.chart n z))
      (fun _ => 6 / D.linkScale) atTop (univ ×ˢ Icc (-1 : ℝ) 1) :=
  D.scaled_scalar_uniform_on_slab (by norm_num) (by norm_num) D.gram

/-- Physical scalar at any choice of points moving inside the middle slab tends to zero. -/
theorem scalar_tendsto_zero {z : ℕ → S × ℝ} (hz : ∀ᶠ n in atTop, z n ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
    Tendsto (fun n => metricScalarAt g (D.chart n (z n))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => (D.scale n ^ 2)⁻¹ * metricScalarAt g (D.chart n (z n))) atTop
      (𝓝 (6 / D.linkScale)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp D.scaled_scalar_uniform) ε hε,hz]
      with n hn hnz using (dist_comm _ _).trans_lt (hn _ hnz)
  have h := (D.scale_zero.pow 2).mul hc
  simp only [zero_pow two_ne_zero,zero_mul] at h
  exact h.congr fun n => by
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (D.scale_pos n).ne'),one_mul]

/-- At the marked physical centers, scalar is eventually strictly positive. -/
theorem eventually_positive_center_scalar :
    ∀ᶠ n in atTop, 0 < metricScalarAt g (D.chart n (D.angle,0)) := by
  have hsc := D.scaled_scalar_uniform.tendsto_at (x := (D.angle,0)) (by simp)
  filter_upwards [hsc.eventually_const_lt (div_pos (by norm_num : (0 : ℝ) < 6)
    D.linkScale_pos)] with n hn
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos (D.scale_pos n)))).mp hn

end BryantBlueprint.MarkedRoundCylinderConvergence
