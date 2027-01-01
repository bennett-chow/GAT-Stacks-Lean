/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CompactJetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CylinderGram

/-! # Identification of the spatial metric jets in the explicit polar gauge -/

noncomputable section
open Manifold Filter Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Smooth convergence of spatial jets from joint convergence of the values and
all-order spatial bounds on exhausting domains. Only spatial smoothness is needed. -/
theorem spatial_jet_joint_limit_exhausting {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set (ℝ × E)} (hD : IsOpen D) (O : ℕ → Set (ℝ × E))
    (hcover : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ D → ∀ᶠ n in atTop, K ⊆ O n)
    (F₀ : ℕ → ℝ → E → F) (u : ℝ → E → F)
    (hs : ∀ n t, ContDiffOn ℝ ∞ (F₀ n t) {x | (t,x) ∈ O n})
    (hb : SpacetimeSpatialBounds D F₀)
    (hv : ∀ p ∈ D, Tendsto (fun q : ℕ × (ℝ × E) => F₀ q.1 q.2.1 q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (u p.1 p.2))) (k : ℕ) (p : ℝ × E) (hp : p ∈ D) :
    Tendsto (fun q : ℕ × (ℝ × E) => iteratedFDeriv ℝ k (F₀ q.1 q.2.1) q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (u p.1) p.2)) := by
  obtain ⟨r,hr,hKD⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hp)
  let K := closedBall p r
  let W := ball p r
  have hWK : W ⊆ K := ball_subset_closedBall
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcover K (isCompact_closedBall ..) hKD)
  let H n := if N ≤ n then F₀ n else fun _ _ => 0
  have he (n : ℕ) (hn : N ≤ n) : H n = F₀ n := by simp [H,hn]
  have hH n t : ContDiffOn ℝ ∞ (H n t) {x | (t,x) ∈ W} := by
    by_cases hn : N ≤ n
    · rw [he n hn]
      exact (hs n t).mono fun _ hx => hN n hn (hWK hx)
    · simp only [H, hn, ↓reduceIte]
      exact contDiffOn_const
  have hB : SpacetimeSpatialBounds W H := by
    intro j S hS hSW
    obtain ⟨B,h⟩ := hb j S hS (hSW.trans (hWK.trans hKD))
    refine ⟨B,?_⟩
    filter_upwards [h,eventually_ge_atTop N] with n h h'
    rwa [he n h']
  have hevent {z : ℝ × E} : ∀ᶠ q : ℕ × (ℝ × E) in atTop ×ˢ 𝓝 z, H q.1 = F₀ q.1 :=
    tendsto_fst ((eventually_ge_atTop N).mono he)
  have hV (z : ℝ × E) (hz : z ∈ W) := (hv z (hKD (hWK hz))).congr'
    (hevent.mono fun q h => congrFun (congrFun h.symm q.2.1) q.2.2)
  have hjet := spatial_jet_joint_limit isOpen_ball H u hH hB hV k p (mem_ball_self hr)
  exact hjet.congr' (hevent.mono fun q h => by rw [h])

/-- The extension by zero outside the interior cylinder gives a total representative
for differentiating its Cartesian Gram field at each nonzero spatial point. -/
def polarCylinderMetricForm (t : ℝ) (x : Cart) : CartesianBilinear :=
  if h : t < 1 ∧ x ≠ 0 then
    tangentBilinearFormToModel (⟨x,h.2⟩ : puncturedBlowdown) ((puncturedShrinkingMetric t h.1).inner
      (⟨x,h.2⟩ : puncturedBlowdown))
  else 0

theorem polarCylinderMetricForm_apply {t : ℝ} {x : Cart} (ht : t < 1) (hx : x ≠ 0) (u v : Cart) :
    polarCylinderMetricForm t x u v = logPolarCylinderGram t x u v := by
  unfold polarCylinderMetricForm
  split
  · exact puncturedShrinkingMetric_inner ht ⟨x,hx⟩ u v
  · rename_i h
    exact (h ⟨ht,hx⟩).elim

/-- On a fixed finite-dimensional tangent space, convergence tested on every
pair implies convergence in the norm of continuous bilinear forms. -/
theorem tendsto_bilinear_of_pairs {ι : Type*} {L : Filter ι} {H : ι → CartesianBilinear}
    {Q : CartesianBilinear} (h : ∀ v w : Cart, Tendsto (fun i => H i v w) L (𝓝 (Q v w))) :
    Tendsto H L (𝓝 Q) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A (j : Fin 4 × Fin 4) : CartesianBilinear →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e j.2)).comp
      (ContinuousLinearMap.apply ℝ CartesianCovector (e j.1))
  let B := ContinuousLinearMap.pi A
  have hi : B.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro V hv
    have he (i j) : V (e i) (e j) = 0 := congrFun hv (i,j)
    ext v w
    change V v w = 0
    conv_lhs => rw [← e.sum_repr' v,← e.sum_repr' w]
    simp [map_sum,map_smul,he]
  let K := B.toLinearMap.leftInverse.toContinuousLinearMap
  have he (V : CartesianBilinear) : K (B V) = V := B.toLinearMap.leftInverse_apply_of_inj hi V
  have hB : Tendsto (B ∘ H) L (𝓝 (B Q)) := tendsto_pi_nhds.mpr fun j => h _ _
  have hv := K.continuous.continuousAt.tendsto.comp hB
  rw [he] at hv
  exact hv.congr fun i => he (H i)

/-- All ordinary metric jets converge to those of the actual shrinking product,
jointly as the scale tends to infinity and the spacetime point moves. -/
theorem polarGramModel_spatial_jet_limit (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hpos : ∀ i, 0 < R i)
    (k : ℕ) (p : ℝ × Cart) (hp : p ∈ polarSpacetime) :
    Tendsto (fun q : ℕ × (ℝ × Cart) => iteratedFDeriv ℝ k (polarGramModel C (R q.1) q.2.1) q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (polarCylinderMetricForm p.1) p.2)) := by
  refine spatial_jet_joint_limit_exhausting polarSpacetime_isOpen
    (fun n => normalSpacetimeDomain C (R n)) ?_ (fun n t => polarGramModel C (R n) t)
    polarCylinderMetricForm ?_ ?_ ?_ k p hp
  · intro K hK hKD
    exact eventually_subset_normalSpacetimeDomain C hR hK fun q hq =>
      ⟨(hKD hq).1.2,(hKD hq).2⟩
  · intro n t y hy
    exact (polarGramModel_smoothAt C (hpos n) hy.1 hy.2).contDiffWithinAt
  · exact rescaled_metric_compact_jet_bounds C hs hc hrd ha hscalar hR
  · intro q hq
    apply tendsto_bilinear_of_pairs
    intro v w
    simp_rw [polarGramModel_apply,polarCylinderMetricForm_apply hq.1.2 hq.2]
    exact tendsto_logPolarGram C hrd hscalar (hR.comp tendsto_fst)
      (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
      (continuous_snd.continuousAt.tendsto.comp tendsto_snd) tendsto_const_nhds tendsto_const_nhds
      hq.1.2 hq.2

end BryantLaw
