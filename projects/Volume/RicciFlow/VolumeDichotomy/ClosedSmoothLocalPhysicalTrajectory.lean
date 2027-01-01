/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricGerms
import RicciFlow.VolumeDichotomy.ClosedTimeBandCharacteristicSuspension

/-! # Smooth local trajectories through prescribed physical regular points -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A maximal suspended curve is smooth in physical time and has exactly the
spatial component of its velocity, evaluated at that physical time. -/
theorem closedPhysicalTrajectory_maximal_velocity
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1) (s q : ℝ) (x : M)
    (survives : q - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    let γ (r : ℝ) := (maximalIntegralCurve Z (s, x) (r-s)).2
    ContMDiffAt 𝓘(ℝ) I ∞ γ q ∧ HasMFDerivAt 𝓘(ℝ) I γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (q,γ q)).2) := by
  intro γ
  have localSmooth := characteristic_maximal_map_contMDiffAt Z smooth s q x survives
  refine ⟨localSmooth.comp (f := fun r : ℝ => (r,x)) q (contMDiffAt_id.prodMk contMDiffAt_const),?_⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  let c := maximalIntegralCurve Z (s, x)
  have first : (c (q-s)).1 = q := by
    rw [maximal_suspended_characteristic_time Z h1 clock (s, x) survives]
    change s+(q-s)=q
    ring
  have eqn : (q,γ q) = c (q-s) := Prod.ext first.symm rfl
  have hd := (isMIntegralCurveOn_maximalIntegralCurve h1 (x := (s, x)) (q-s) survives).hasMFDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds survives)
  have shift := ((hasDerivAt_id q).sub_const s).hasFDerivAt.hasMFDerivAt
  have md := ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (c (q-s))).comp (q-s) hd).comp q shift
  apply md.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  change ((show ℝ from z)*1) • (Z (c (q-s))).2 = (show ℝ from z) • (Z (q,γ q)).2
  rw [mul_one,eqn]

/-- Every point at an interior time of a smooth time-dependent regular field
lies on an actual smooth trajectory on an open interval around that time. -/
theorem closedPhysicalTrajectory_exists_smooth_on_open_window
    (V : ℝ → (x : M) → TangentSpace I x) {D : Set ℝ} (oD : IsOpen D) {s : ℝ} (hs : s ∈ D)
    (smooth : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2,V p.1 p.2⟩ : TangentBundle I M)) (D ×ˢ univ)) (x : M) :
    ∃ (U : Set ℝ) (γ : ℝ → M), IsOpen U ∧ s ∈ U ∧ U ⊆ D ∧ γ s = x ∧
      ContMDiffOn 𝓘(ℝ) I ∞ γ U ∧ ∀ q ∈ U,
      HasMFDerivAt 𝓘(ℝ) I γ q ((1 : ℝ →L[ℝ] ℝ).smulRight (V q (γ q))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨l,u,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (oD.mem_nhds hs)
  obtain ⟨a,la,as'⟩ := exists_between mem.1
  obtain ⟨b,sb,bu⟩ := exists_between mem.2
  obtain ⟨Z,clock,velocity,sm,_,_⟩ := smooth_characteristic_suspension_on_time_band V la
    (as'.trans sb).le bu (smooth.mono (Set.prod_mono sub Subset.rfl))
  let γ (r : ℝ) := (maximalIntegralCurve Z (s, x) (r-s)).2
  let U := Ioo a b ∩ (fun r : ℝ => r-s) ⁻¹' maximalIntegralCurveInterval Z (s, x)
  have op : IsOpen U := isOpen_Ioo.inter
    (isOpen_maximalIntegralCurveInterval.preimage (continuous_id.sub continuous_const))
  have zero := zero_mem_maximalIntegralCurveInterval (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    (s, x))
  have init : γ s = x := by simp only [γ,sub_self,maximalIntegralCurve_zero zero]
  have prop (q : ℝ) (hq : q ∈ U) := closedPhysicalTrajectory_maximal_velocity Z sm clock s q x hq.2
  refine ⟨U,γ,op,⟨⟨as',sb⟩,by simpa only [Set.mem_preimage,sub_self] using zero⟩,
    fun q hq => sub ⟨la.trans hq.1.1,hq.1.2.trans bu⟩,init,
    fun q hq => (prop q hq).1.contMDiffWithinAt,?_⟩
  intro q hq
  have vel := (prop q hq).2
  dsimp only at vel
  rw [velocity q (Ioo_subset_Icc_self hq.1)] at vel
  exact vel

end RicciFlow.VolumeDichotomy
