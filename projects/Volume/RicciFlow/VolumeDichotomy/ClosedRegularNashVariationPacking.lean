/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularTruncatedNashCutoffVariation
import RicciFlow.VolumeDichotomy.ClosedRegularChartFluxPacking

/-! # Packing estimate for the derivative of the physical cutoff Nash integral

Bamler III, equation `eq_fsetaefs`. The lag bounds and kernel cap fix
the constant before any chart, radius or moving pole is chosen. Only
points where the actual flux is nonzero enter the packing estimate.
-/

noncomputable section
open Set Filter Function Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- For all earlier slices in a positive compact lag band, the derivative
of the truncated entropy along the actual signed pole trajectory is bounded
by the packing of its ordinary spatial shell. The shell need not be measurable. -/
theorem closedRegularChart_nash_variation_bounded_by_slice_packing {α β M : ℝ} (hα : 0 < α) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
      (hIn : I.Nontrivial) (_ : ∀ t ∈ I, ∃ s ∈ I, s < t)
      (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
      (C : F.ChartCylinder) (B : F.RegularChart) (s : C.chart.times)
      (_ : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
      (d : B.times), C.τ₂ < d → (d : ℝ) - s ∈ Icc α β →
      ∀ (W : Opens C.chart.Carrier) (V : Opens B.Carrier) [SigmaCompactSpace W],
      (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source →
      ∀ b < C.radius, (∀ z : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
        (extChartAt (𝓡 C.chart.dim) C.center z.val) ∈ closedBall C.ballCenter b) →
      ∀ (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ),
      let f := u ∘ (Subtype.val : W → _)
      let m := (C.chart.metric s).restrictOpen W
      let μ := riemannianVolumeMeasure (𝓡 C.chart.dim) W m
      ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ f →
      RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v →
      (∀ x, laplacian (LeviCivita m) m f x = 0) →
      (∀ x, m.inner x (gradientFun m f x) (gradientFun m f x) = 1) →
      ∀ (γ : ℝ → V) {J : Set ℝ}, IsOpen J →
      IsMIntegralCurveOn γ (gradientFun ((B.metric d).restrictOpen V) (v ∘ Subtype.val)) J →
      ∀ a ∈ J, ∀ {δ : ℝ}, 0 < δ → ∀ (χ : W → ℝ) (R : W → ℝ≥0∞) (r : ℝ≥0) (D : ℝ),
      ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ χ → (∀ x, χ x ∈ Icc 0 1) →
      (∀ x, R x ≤ r → χ x = 0) → (∀ x, (2 * r : ℝ≥0) ≤ R x → χ x = 1) →
      (∀ x, Real.sqrt (normGradSqFun m χ x) ≤ D / r) →
      let k (q : ℝ) (x : W) := F.regularPartHeatKernel (B.toSpaceTime ((γ q).val, d))
        (C.chart.toSpaceTime (x.val, s))
      let c := (4 * Real.pi * ((d : ℝ) - s)) ^ 2
      let w (q : ℝ) (x : W) := closedLineTruncatedNashDensity δ c (k q x)
      ∀ K : Set W, IsCompact K → (∀ᶠ q in 𝓝 a, support (fun x => χ x * w q x) ⊆ K) →
      (∀ x ∈ K, k a x ∈ Icc 0 M) → ∀ S : Set F.regularPart,
      let ht : (s : ℝ) ∈ C.chart.openTimes :=
        ⟨s.property, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs')⟩
      (∀ x ∈ K, (r : ℝ≥0∞) < R x → R x < (2 * r : ℝ≥0) →
        C.chart.toRegularPartChart (x.val, ⟨s, ht⟩) ∈ S) →
      ∃ L : ℝ, HasDerivAt (fun q => ∫ x, χ x * w q x ∂μ) L a ∧
        ‖L‖ₑ ≤ ENNReal.ofReal (H * (D / r)) *
          (F.regularPartSpacetime hI hIn hcompat).sliceVolume s S := by
  let n (l : ℝ) := (4 * Real.pi * l) ^ 2
  obtain ⟨H, hH, bound⟩ := closedLine_uniform_truncated_nash_density_bound
    (a := n α) (b := n β) (M := M) (by dsimp [n]; positivity)
  refine ⟨H, hH, ?_⟩
  intro I F hI hIn hIl hcompat C B s hs hs' d hd age W V _ hW b hb ball u v f m μ hf comm harm unit
    γ J hJ curve a ha δ hδ χ R r D hχ range low high grad k c w K compact supp cap S ht shell
  have hpos : 0 ≤ 4 * Real.pi * α := by positivity
  have older : (s : ℝ) < d := (hs.2.trans_lt C.lt₁₂).trans hd
  have band : c ∈ Icc (n α) (n β) := by
    constructor <;> dsimp only [c, n] <;> gcongr
    · exact age.1
    · exact age.2
  have wk : Continuous (w a) := by
    have sn : C.chart.times ∈ 𝓝[I] (s : ℝ) := ht.2
    let X := B.toSpaceTime ((γ a).val, d)
    have htime := C.chart.mem_kernelTimes_of_mem_nhdsWithin hI sn
      (C.chart.times_subset s.property) X.time.property older
    have sm := ((C.chart.isConjugateHeatOn_kernelDensity X htime htime le_rfl).sliceSmooth s
      ⟨le_rfl, le_rfl⟩).comp (contMDiff_subtype_val (U := W))
    apply (closedLineTruncatedNashDensity_contDiff (c := c)
      (by dsimp [c]; exact sq_pos_of_pos (mul_pos (by positivity) (sub_pos.mpr older)))
      hδ).continuous.comp
    exact sm.continuous.congr fun x => (regularPartHeatKernel_toSpaceTime_eq hI hIl C.chart X
      ht older x.val).symm
  let flux (x : W) := w a x * m.inner x (gradientFun m f x) (gradientFun m χ x)
  have continuousFlux : Continuous flux :=
    wk.mul (WithBoundary.continuous_g_inner_gradFun_gradFun m hf hχ)
  have active (x : W) (hx : x ∈ support flux) :
      x ∈ K ∧ (r : ℝ≥0∞) < R x ∧ R x < (2 * r : ℝ≥0) := by
    have nw : w a x ≠ 0 := fun e => hx (by simp [flux, e])
    have gradne : gradientFun m χ x ≠ 0 := fun e =>
      hx (by simp only [flux, e, map_zero, mul_zero])
    have nonzero : χ x ≠ 0 := fun e => gradne (gradientFun_eq_zero_of_isLocalMin m
      (Eventually.of_forall fun y => by rw [e]; exact (range y).1) (hχ.mdifferentiable (by simp) x))
    have nonone : χ x ≠ 1 := fun e => gradne (gradientFun_eq_zero_of_isLocalMax m
      (Eventually.of_forall fun y => by rw [e]; exact (range y).2) (hχ.mdifferentiable (by simp) x))
    exact ⟨supp.self_of_nhds (mul_ne_zero nonzero nw), lt_of_not_ge fun e => nonzero (low x e),
      lt_of_not_ge fun e => nonone (high x e)⟩
  refine ⟨_, closedRegularChart_truncated_nash_cutoff_variation C B hI hIl s hs hs' d hd W V hW
    hb ball u v hf comm hδ harm γ hJ curve a ha χ hχ ⟨K, compact, supp⟩, ?_⟩
  apply closedRegularChart_flux_enorm_le_packing hI hIn hcompat C.chart ht W flux continuousFlux S
    (fun x hx => shell x (active x hx).1 (active x hx).2.1 (active x hx).2.2)
  intro x hx
  have inner := m.abs_metric_inner_le_sqrt_metric_quadratic x
    (gradientFun m f x) (gradientFun m χ x)
  rw [unit, Real.sqrt_one, one_mul] at inner
  exact (abs_mul _ _).le.trans (mul_le_mul (bound δ c _ band (cap x (active x hx).1))
    (inner.trans (grad x)) (abs_nonneg _) hH)

end RicciFlow.VolumeDichotomy
