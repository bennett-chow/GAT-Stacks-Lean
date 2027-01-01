/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarEllipticity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingJetComponents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.HeightTranslation

/-! # The true rescaled Gram operator and its local metric representatives -/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The rescaled Gram field as a continuous bilinear map in fixed Cartesian coordinates. -/
def polarGramModel (C : NormalEndChart g f) (R t : ℝ) (y : Cart) : CartesianBilinear :=
  R⁻¹ • (C.gram (logPolarMap R t y)).bilinearComp (fderiv ℝ (logPolarMap R t) y)
    (fderiv ℝ (logPolarMap R t) y)

theorem polarGramModel_apply (C : NormalEndChart g f) (R t : ℝ) (y v w : Cart) :
    polarGramModel C R t y v w = logPolarGram C R t y v w := by
  unfold logPolarGram
  rw [div_eq_mul_inv, mul_comm]
  rfl


theorem polarGramModel_pullback (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    {x : Cart} (hx : x ∈ (normalMovingChart C R t hR).source) (v w : Cart) :
    let Φ := normalMovingChart C R t hR
    (scaleMetric R⁻¹ (inv_pos.mpr hR) g).inner (Φ x)
      (mfderiv I₄ I₄ Φ x v) (mfderiv I₄ I₄ Φ x w) = polarGramModel C R t x v w := by
  dsimp only
  have hpre : logPolarMap R t x ∈ C.chart.source := hx.2
  have hnorm : 0 < ‖x‖ := (Real.exp_pos _).trans hx.1
  have hcs := C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hpre)
  have hder := hcs.mdifferentiableAt (by simp)
  have hmap := (logPolarMap_contDiffAt R t (norm_pos_iff.mp hnorm)).differentiableAt (by simp)
  have hdiff := hder.hasMFDerivAt.comp x hmap.hasFDerivAt.hasMFDerivAt_model
  rw [scaleMetric_inner]
  change R⁻¹ * g.inner _ (mfderiv I₄ I₄ (C.chart ∘ logPolarMap R t) x v)
    (mfderiv I₄ I₄ (C.chart ∘ logPolarMap R t) x w) = _
  rw [hdiff.mfderiv]
  rfl

/-- Each point in the valid moving chart has a smooth metric representative on
all Euclidean space which agrees locally with the full rescaled pullback. -/
theorem exists_polarGramModel_germ [T2Space M] (C : NormalEndChart g f) {R t : ℝ}
    (hR : 0 < R) {y : Cart} (hy : y ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖y‖)) :
    ∃ G : SmoothRiemannianMetric I₄ Cart,
      (fun x : Cart => tangentBilinearFormToModel x (G.inner x)) =ᶠ[𝓝 y] polarGramModel C R t := by
  let Φ := normalMovingChart C R t hR
  obtain ⟨G,V,hyV,hV,hG⟩ := exists_model_metric_eq_pullback_on_nhds
    (scaleMetric R⁻¹ (inv_pos.mpr hR) g) Φ (mem_normalMovingChart C hR hy hs)
  refine ⟨G,?_⟩
  filter_upwards [V.isOpen.mem_nhds hyV] with x hx
  have hxS := hV hx
  ext v w
  exact (hG x hx v w).trans (polarGramModel_pullback C hR hxS v w)

theorem polarGramModel_smoothAt [T2Space M] (C : NormalEndChart g f) {R t : ℝ}
    (hR : 0 < R) {y : Cart} (hy : y ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖y‖)) :
    ContDiffAt ℝ ∞ (polarGramModel C R t) y := by
  obtain ⟨G,hG⟩ := exists_polarGramModel_germ C hR hy hs
  exact (contDiff_metric_inner G).contDiffAt.congr_of_eventuallyEq hG.symm

/-- The inverse Gram operators are uniformly bounded whenever scale goes to infinity
and the observation point and time converge inside the punctured spacetime region. -/
theorem polarGramModel_inverse_zero (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) :
    MovingJetBound L y 0 (fun i x => (polarGramModel C (R i) (t i) x).inverse) := by
  let U := {q : ℝ × Cart | q.1 < 1 ∧ q.2 ≠ 0}
  have hU : IsOpen U := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  obtain ⟨K,hK,hpt,hKU⟩ := exists_compact_subset hU (show (T,Y) ∈ U from ⟨hT,hY⟩)
  obtain ⟨c,hc,D,_,hbound⟩ := eventually_logPolarGram_elliptic C hround hscalar K hK
    (fun _ hx => hKU hx)
  apply MovingJetBound.zero_iff.mpr
  refine ⟨c⁻¹,?_⟩
  filter_upwards [hR.eventually hbound, (ht.prodMk_nhds hy).eventually
    (mem_interior_iff_mem_nhds.mp hpt)] with i hi hki
  apply norm_inverseGram_le _ (inv_nonneg.mpr hc.le)
  intro v
  rw [polarGramModel_apply]
  calc ‖v‖^2 = c⁻¹ * (c * ‖v‖^2) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (hi _ hki v).1 (inv_nonneg.mpr hc.le)

end BryantLaw
