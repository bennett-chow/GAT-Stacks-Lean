import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.ClippedGerm

/-! Value, slope and Hessian bounds of the marked radial cut in arbitrary body charts. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A single choice of constants at each harmonic chart radius applies to every actual marked
round shell and every clipping function furnished by the source construction. On the entire
middle strip a source Euclidean direction has slope precisely one half. -/
theorem exists_original_clipped_chart_jet_bounds (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (Q : RoundSphereQuotient V 3) (g : SmoothRiemannianMetric (𝓡 4) M) (p o : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) {ε : ℝ},
      IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e → ε ≤ 1 / 64 →
      ∀ (u : M → ℝ), IsBoundaryRadius Q g p e u → ∀ φ : OpenPartialHomeomorph V M,
      ∀ r : ℝ, r₀ ≤ r → IsChart g o r φ → ∀ x ∈ ball (0 : V) r,
      ‖u (φ x)‖ ≤ A ∧ ‖fderiv ℝ (u ∘ φ) x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (u ∘ φ)) x‖ ≤ C ∧
      (u (φ x) ∈ Ioo (11 / 8 : ℝ) (13 / 8) → ∃ v : V, ‖v‖ ≤ 1 ∧
        fderiv ℝ (u ∘ φ) x v = 1 / 2) := by
  obtain ⟨a,b,c,ha,hb,hc,K⟩ := exists_clipped_cartesian_jet_bounds
  let D := 54 * max (64 * ((1 / 1000 : ℝ) / r₀)) (1 / 64)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max 2 a,b*2,b*D+c*2^2,(by positivity),(by positivity),(by positivity),?_⟩
  intro M _ _ _ _ _ _ Q g p o e ε H hε u R φ r hr hφ x hx
  rcases R.chart_germ H hε hφ hx with ⟨k,hk,he⟩ | ⟨F,hFx,hsm,he,hL,hsur,hDD⟩
  · have hv : u (φ x) = k := he.self_of_nhds
    have hfst : fderiv ℝ (u ∘ φ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq,fderiv_const_apply]
    have hsnd := hfst.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at hsnd
    rw [hv,hfst.self_of_nhds,hsnd,norm_zero,norm_zero]
    have htwo : ‖k‖ ≤ 2 := by rcases hk with hk | hk <;> rcases hk with rfl <;> norm_num
    refine ⟨htwo.trans (le_max_left ..),by positivity,by positivity,?_⟩
    rintro ⟨hlo,hhi⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · norm_num at hlo
    · norm_num at hhi
  · have hK := K (F x) (mem_closedBall_zero_iff.mpr hFx.2.le)
    have hv : u (φ x) = collarRadiusProfile ‖F x‖ := he.self_of_nhds
    have hDb : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ D := hDD.trans (by
      dsimp [D]
      gcongr)
    have hg := scalar_jet_bounds_of_coordinate_germ (hsm.of_le (by simp))
      (contDiff_clipped_cartesian_radius.contDiffAt.of_le (by simp)) he
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 2) (fun v => (hL v).1))
      hDb hK.2.1 hK.2.2
    refine ⟨hv ▸ hK.1.trans (le_max_right ..),hg.1,hg.2,fun ht => ?_⟩
    have hr := (collarRadiusProfile_compare ht ‖F x‖).2.mp hv.symm
    obtain ⟨w,hw,hd⟩ := exists_unit_slope_clipped_cartesian_radius (hr.symm ▸ ht)
    exact unit_slope_of_coordinate_germ (hsm.differentiableAt (by simp))
      (contDiff_clipped_cartesian_radius.differentiable (by simp) _) he hsur
      (fun v => (hL v).2) hw hd

end DifferentialGeometry.FourManifold
