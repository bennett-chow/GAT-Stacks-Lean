/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUniformRegularCharacteristicLifespan
import RicciFlow.VolumeDichotomy.ClosedTimeBandCharacteristicSuspension

/-! # Uniform physical lifespans without extending the chart field past its time window -/
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- Near an interior chart point, choose a common duration before the nearby
starting time and spatial point. The produced curves solve the original
time-dependent field throughout that common duration in each direction. -/
theorem closedRegularChart_uniform_ode_interval
    (V : ℝ → (x : M) → TangentSpace I x) {l u t : ℝ} (ht : t ∈ Ioo l u) (x : M)
    (smooth : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2,V p.1 p.2⟩ : TangentBundle I M)) (Ioo l u ×ˢ univ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℝ × M in 𝓝 (t,x),
      Ioo (p.1-δ) (p.1+δ) ⊆ Ioo l u ∧ ∃ γ : ℝ → M, γ p.1 = p.2 ∧
        ∀ q ∈ Ioo (p.1-δ) (p.1+δ), HasMFDerivAt 𝓘(ℝ) I γ q
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V q (γ q))) := by
  let δ₀ := min (t-l) (u-t) / 4
  have hp : 0 < δ₀ := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have L : l < t-2*δ₀ := by dsimp only [δ₀]; linarith only [min_le_left (t-l) (u-t),ht.1]
  have U : t+2*δ₀ < u := by dsimp only [δ₀]; linarith only [min_le_right (t-l) (u-t),ht.2]
  obtain ⟨Z,clock,vel,reg,_⟩ := smooth_characteristic_suspension_on_time_band V L
    (show t-2*δ₀ ≤ t+2*δ₀ by linarith) U smooth
  have one := reg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨h,hpos,near⟩ := closedCharacteristic_uniform_lifespan_near_regular_point Z one (t,x)
  let δ := min h δ₀
  have dp : 0 < δ := lt_min hpos hp
  have du : δ ≤ δ₀ := min_le_right _ _
  have dh : δ ≤ h := min_le_left _ _
  have times : Ioo (t-δ₀) (t+δ₀) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨δ,dp,?_⟩
  filter_upwards [near,continuous_fst.continuousAt (x := (t,x)) times] with p lifespan hp'
  have band {q : ℝ} (hq : q ∈ Ioo (p.1-δ) (p.1+δ)) : q ∈ Icc (t-2*δ₀) (t+2*δ₀) := by
    constructor <;> linarith only [hp'.1,hp'.2,hq.1,hq.2,du]
  let γ (r : ℝ) := (maximalIntegralCurve Z p (r-p.1)).2
  refine ⟨fun q hq => ⟨L.trans_le (band hq).1,(band hq).2.trans_lt U⟩,γ,?_,?_⟩
  · dsimp only [γ]
    rw [sub_self,maximalIntegralCurve_zero (lifespan ⟨by linarith, hpos.le⟩)]
  · intro q hq
    have existsTime : q-p.1 ∈ maximalIntegralCurveInterval Z p :=
      lifespan ⟨by linarith only [hq.1,dh],by linarith only [hq.2,dh]⟩
    have solve := (closedPhysicalTrajectory_maximal_velocity Z reg clock p.1 q p.2 existsTime).2
    simpa only [vel q (band hq)] using solve

end RicciFlow.VolumeDichotomy
