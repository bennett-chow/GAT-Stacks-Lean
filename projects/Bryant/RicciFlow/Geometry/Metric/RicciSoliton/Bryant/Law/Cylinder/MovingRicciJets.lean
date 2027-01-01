/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricGermRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingGramBounds

/-! # Cartesian Ricci and scalar jets in arbitrary moving metric representatives -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

omit [T3Space M] in
theorem PullbackGerm.euclideanGram_agrees (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    {A : Two} {K : Set Cart}
    (P : PullbackGerm (normalMovingChart C R t hR) (scaleMetric R⁻¹ (inv_pos.mpr hR) g) A K)
    {x : Cart} (hx : x ∈ P.region) : euclideanGram P.metric =ᶠ[𝓝 x] polarGramModel C R t := by
  filter_upwards [P.region.isOpen.mem_nhds hx] with y hy
  ext v w
  exact (P.metric_eq y hy v w).trans (polarGramModel_pullback C hR (P.inside hy) v w)

/-- With `n` orders of metric control, the Ricci coefficients have `n` bounded
spatial derivatives and scalar curvature has `n+1`. The open representatives
may be chosen independently at each scale and observation point. -/
theorem moving_ricci_scalar_jets (C : NormalEndChart g f) (hc : C.ScaledCurvatureEstimates)
    (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    {A : ι → Two} {K : ι → Set Cart}
    (P : ∀ i, PullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
      (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (A i) (K i))
    (hp : ∀ i, y i ∈ (P i).region) {n : ℕ}
    (hG : MovingJetBound L y n (fun i => polarGramModel C (R i) (t i))) :
    (∀ v w : Cart, MovingJetBound L y n (fun i x => ricciTensor (P i).metric x v w)) ∧
      MovingJetBound L y (n + 1) (fun i => metricScalarAt (P i).metric) := by
  let G := fun i => (P i).metric
  have hge := fun i => (P i).euclideanGram_agrees C (hpos i) (hp i)
  have hg : MovingJetBound L y n (fun i => euclideanGram (G i)) :=
    hG.congr (.of_forall fun i => (hge i).symm)
  have hin := polarGramModel_inverse_zero C hrd hscalar hR ht hy hT hY
  have hI : MovingJetBound L y 0 (fun i x => (euclideanGram (G i) x).inverse) :=
    hin.congr (.of_forall fun i => (hge i).symm.mono fun x hx => congrArg _ hx)
  obtain ⟨D,hD⟩ := gram_upper_of_zero (hg.mono (Nat.zero_le n))
  let a := (1-T)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hT)
  have hloc := eventually_moving_levels C hR ht hy hT hY (a := a) (b := 2-T)
    (half_lt_self (sub_pos.mpr hT)) (by linarith)
  have hbound (j : ℕ) : ∃ B S : ℝ, ∀ᶠ i in L,
      covariantJetSize (G i) (metricRicci (G i)) j (y i) ≤ B ∧
      covariantJetSize (G i) (NormalEndChart.scalarCurvatureTensor (G i)) j (y i) ≤ S := by
    obtain ⟨K₀,_,hK⟩ := eventually_rescaled_curvature C hc ha j
    let B := √((Module.finrank ℝ Cart : ℝ)^((2 + j) + 2)) * K₀
    refine ⟨B,√((Module.finrank ℝ Cart : ℝ)^((0 + j) + 2)) * B,?_⟩
    filter_upwards [hR.eventually hK,hloc] with i hi hli
    exact (P i).curvatureJetBounds j (hp i) (hi (hpos i) _ hli.2.2.2.1)
  constructor
  · intro v w
    have hval (k : ℕ) (V : Fin (2 + k) → Cart) : MovingJetBound L y 0
        (fun i => modelCovComponent (G i) (metricRicci (G i)) k V) := by
      obtain ⟨B,_,h⟩ := hbound k
      exact modelCovComponent_value (fun i => metricRicci (G i)) k V hD (h.mono fun _ hi => hi.1)
    have h := modelCovComponent_movingJets G (fun i => metricRicci (G i)) n hg hI hval
      0 (vec2 (I := I₄) (x := (0:Cart)) v w)
    exact h.congr (.of_forall fun i => .of_forall fun x => metricRicciAt_apply_eq_ricciTensor
      (G i) x v w)
  · have hval (k : ℕ) (V : Fin (0 + k) → Cart) : MovingJetBound L y 0
        (fun i => modelCovComponent (G i) (NormalEndChart.scalarCurvatureTensor (G i)) k V) := by
      obtain ⟨_,S,h⟩ := hbound k
      exact modelCovComponent_value (fun i => NormalEndChart.scalarCurvatureTensor (G i)) k V
        hD (h.mono fun _ hi => hi.2)
    have h := scalarComponent_movingJets G (fun i => NormalEndChart.scalarCurvatureTensor (G i))
      n hg hI hval
    exact h.congr (.of_forall fun i => .of_forall fun x =>
      NormalEndChart.scalarCurvatureTensor_apply (g := G i) x _)

end BryantLaw
