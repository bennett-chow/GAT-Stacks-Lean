/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactMassVaryingTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Recover pointwise commutation from signed terminal tests on the common maps -/
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- The actual closed-row pairing of a physical field with a transplanted
compact test converges to its chart integral in the pulled-back probability. -/
theorem closedKernel_terminal_chart_pairing_tendsto [LocallyCompactSpace X] [T2Space X]
    (e : ℕ → X → Y) (a : X → Z) (he : ∀ i, MeasurableEmbedding (e i))
    (ha : MeasurableEmbedding a) (ν : ℕ → Measure Y) (μ : Measure Z) [IsProbabilityMeasure μ]
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (mass : ∀ C : Set X, IsCompact C →
      Tendsto (fun i => (ν i).real (e i '' C)) atTop (𝓝 (μ.real (a '' C))))
    (u : ℕ → Y → ℝ) (v ψ : X → ℝ) (smooth : ∀ᶠ i in atTop, Continuous (u i ∘ e i))
    (conv : TendstoLocallyUniformly (fun i => u i ∘ e i) v atTop)
    (hs : Continuous ψ) (compact : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ z, u i z * (e i).extend ψ 0 z ∂ν i) atTop
      (𝓝 (∫ x, v x * ψ x ∂μ.comap a)) := by
  let f i x := u i (e i x) * ψ x
  let g x := v x * ψ x
  have fixed : TendstoLocallyUniformly (fun _ : ℕ => ψ) ψ atTop :=
    fun V hV _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hV⟩
  have tr := closedKernel_varying_extended_tests_of_compact_mass e a he ha ν μ prob mass
    f g (tsupport ψ) compact (smooth.mono fun i hi => hi.mul hs)
    (.of_forall fun i x hx => by simp only [f,image_eq_zero_of_notMem_tsupport hx,mul_zero])
    (conv.mul₀ fixed (conv.continuous smooth.frequently) hs)
  have iden (i : ℕ) : (e i).extend (f i) 0 = fun z => u i z * (e i).extend ψ 0 z := by
    funext z
    by_cases hit : z ∈ range (e i)
    · obtain ⟨x,rfl⟩ := hit
      simp only [f,(he i).injective.extend_apply]
    · simp only [extend_apply' _ (0 : Y → ℝ) _ hit,Pi.zero_apply,mul_zero]
  have chartIntegral : (∫ z, a.extend g 0 z ∂μ) = ∫ x, g x ∂μ.comap a := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := range a)
      (fun z hz => extend_apply' g (0 : Z → ℝ) z hz),← ha.map_comap μ,ha.integral_map]
    simp only [ha.injective.extend_apply]
  simpa only [iden,chartIntegral,g] using tr

/-- If all smooth compact terminal pairings have vanishing signed difference,
the two locally uniform physical limits agree at every chart point. Only
compact masses on the prescribed maps and full support on the target are used. -/
theorem closedKernel_equal_chart_limits_of_terminal_test_pairings
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
    [T2Space X] [SigmaCompactSpace X]
    (e : ℕ → X → Y) (a : X → Z) (he : ∀ i, MeasurableEmbedding (e i))
    (ha : Topology.IsOpenEmbedding a) (ν : ℕ → Measure Y) (μ : Measure Z)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (mass : ∀ C : Set X, IsCompact C →
      Tendsto (fun i => (ν i).real (e i '' C)) atTop (𝓝 (μ.real (a '' C))))
    (u w : ℕ → Y → ℝ) (v q : X → ℝ)
    (su : ∀ᶠ i in atTop, Continuous (u i ∘ e i)) (sw : ∀ᶠ i in atTop, Continuous (w i ∘ e i))
    (lu : TendstoLocallyUniformly (fun i => u i ∘ e i) v atTop)
    (lw : TendstoLocallyUniformly (fun i => w i ∘ e i) q atTop)
    (weak : ∀ ψ : X → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun i => |(∫ y, u i y * (e i).extend ψ 0 y ∂ν i) -
        (∫ y, w i y * (e i).extend ψ 0 y ∂ν i)|) atTop (𝓝 0)) : v = q := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  let m := μ.comap a
  let : m.IsOpenPosMeasure := ⟨fun U op nonempty => by
    change μ.comap a U ≠ 0
    rw [ha.measurableEmbedding.comap_apply]
    exact (ha.isOpenMap _ op).measure_ne_zero μ (nonempty.image a)⟩
  have cv := lu.continuous su.frequently
  have cq := lw.continuous sw.frequently
  have hz : (fun x => v x - q x) =ᵐ[m] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (cv.sub cq).locallyIntegrable
    intro ψ smooth compact
    have first := closedKernel_terminal_chart_pairing_tendsto e a he ha.measurableEmbedding
      ν μ prob mass u v ψ su lu smooth.continuous compact
    have second := closedKernel_terminal_chart_pairing_tendsto e a he ha.measurableEmbedding
      ν μ prob mass w q ψ sw lw smooth.continuous compact
    have eq := abs_eq_zero.mp (tendsto_nhds_unique (first.sub second).abs (weak ψ smooth compact))
    have i₁ : Integrable (fun x => v x * ψ x) m :=
      (cv.mul smooth.continuous).integrable_of_hasCompactSupport compact.mul_left
    have i₂ : Integrable (fun x => q x * ψ x) m :=
      (cq.mul smooth.continuous).integrable_of_hasCompactSupport compact.mul_left
    change (∫ x, ψ x * (v x - q x) ∂m) = 0
    simp_rw [mul_comm (ψ _),sub_mul]
    rw [integral_sub i₁ i₂]
    exact eq
  funext x
  exact sub_eq_zero.mp (congrFun (Measure.eq_of_ae_eq hz (cv.sub cq) continuous_const) x)

end RicciFlow.VolumeDichotomy
