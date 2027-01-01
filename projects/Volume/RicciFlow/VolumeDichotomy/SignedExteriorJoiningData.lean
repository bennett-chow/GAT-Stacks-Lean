/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorLowerCone
import RicciFlow.VolumeDichotomy.SignedOrderedFrame
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # Uniform scalar, trace and lower-cone estimates for the two exterior weights -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
open DifferentialGeometry.Analysis.Convex
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The radial trace error tends to zero for each fixed coefficient at infinity. -/
theorem eventually_signedBandError_mul_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ F : ℝ in atTop, C * signedBandError F ≤ η := by
  have hs : Tendsto (fun t : ℝ => 1+t) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)
  have hh := (tendsto_const_nhds (x := C)).mul h
  exact (hh.eventually (gt_mem_nhds (show C*0 < η by simpa using hη))).mono fun _ hu => hu.le

/-- In the actual ordered principal frame the eigenvalue floor works for every tolerance.
Only the exterior threshold depends on the tolerance. These are the estimates used for
joining the two curvature weights, before any eigenvalue evolution equation is needed. -/
theorem original_signed_join_spectral_data_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ m : ℝ, 0 < m ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ m ≤ metricScalarAt g x / 2 ∧
        m ≤ μ 0 ∧ μ 0 ≤ 5 ∧ |metricScalarAt g x / 2 - (μ 0+(μ 1+μ 2))| ≤ η ∧
        -η < μ 1+μ 2 ∧ μ 2-μ 1 < μ 1+μ 2+η := by
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨Fo,ho,hframe⟩ := ordered_horizontal_top_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  obtain ⟨Ft,C,ht,hC,htrace⟩ := original_signed_projection_trace_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  refine ⟨m/7,by positivity,?_⟩
  intro η hη hη1
  obtain ⟨Fc,hc,hcone⟩ := original_signed_lower_cone_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hη
  obtain ⟨Fe,he⟩ := eventually_atTop.1 (eventually_signedBandError_mul_le C hη)
  let F := max (max Fo Ft) (max Fc Fe)
  refine ⟨F,ho.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x hx hS
  have h₁ : Fo ≤ f x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h₂ : Ft ≤ f x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have h₃ : Fc ≤ f x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have h₄ : Fe ≤ f x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  obtain ⟨b,μ,hb,hON,hd,hu,hz,hw⟩ := hframe x h₁ hS
  obtain ⟨_,hl,hc'⟩ := hcone x h₃ hS b μ hb hON hd
  have ht' := (htrace x h₂ hS b hON hb).trans (he _ h₄)
  rw [hd,Matrix.trace_diagonal,Fin.sum_univ_three,add_assoc] at ht'
  refine ⟨b,μ,hb,hON,hd,hu,hz,by linarith [hfloor x],hw,?_,ht',hl,hc'⟩
  linarith only [(abs_le.mp ht').1,hl,hη1,hS]

end RicciFlow.VolumeDichotomy
