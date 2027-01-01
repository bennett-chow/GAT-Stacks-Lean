import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.RelativeSmoothing
import RicciFlow.CheegerNaber2015.ConeExclusion.SardSlice

/-! A chart on the annular collar suffices to construct an actual compact joint filling. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E F H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [TopologicalSpace Z] [CompactSpace Z]

/-- A closed annular coordinate collar, a uniformly accurate coarse extension of its
projection, and compact confinement at low height construct the regular filling obstruction. -/
theorem not_projectivePlane_of_coarse_collared_filling
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 3) (μ : Measure F) [μ.IsAddHaarMeasure]
    {P Q : M → F × ℝ} {ψ : (F × ℝ) × Z → M} {c : F × ℝ} {r s ε : ℝ}
    (hε : 0 < ε) (hεs : ε < s) (hsr : s ≤ r)
    (hψ : ContinuousOn ψ (closedBall c r ×ˢ univ)) (hinj : InjOn ψ (closedBall c r ×ˢ univ))
    (hproj : ∀ a ∈ closedBall c r ×ˢ (univ : Set Z), Q (ψ a) = a.1)
    {U : Set M} (hU : IsOpen U) (hin : ψ '' (closedBall c r ×ˢ (univ : Set Z)) ⊆ U)
    (hQ : ContMDiffOn I 𝓘(ℝ, F × ℝ) ∞ Q U) (hQP : ∀ x ∈ U, dist (Q x) (P x) < ε)
    (hP : ∀ x, ∀ᶠ y in 𝓝 x, dist (P x) (P y) < ε)
    (hwindow : P ⁻¹' ball c s ⊆ ψ '' (closedBall c r ×ˢ (univ : Set Z)))
    {K : Set M} (hK : IsCompact K)
    (hbound : ∀ x, dist (P x).1 c.1 ≤ s → (P x).2 ≤ c.2 + s → x ∈ K) :
    ¬ Nonempty (Z ≃ₜ Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let D := closedBall c r ×ˢ (univ : Set Z)
  have hD : IsCompact D := (isCompact_closedBall c r).prod isCompact_univ
  obtain ⟨f, hf, heq, happ⟩ := exists_smooth_approximation_prescribing_on_closed
    (hD.image_of_continuousOn hψ).isClosed hU hin hQ hQP hP
  have hf₁ := (ContinuousLinearMap.fst ℝ F ℝ).contMDiff.comp hf
  have hf₂ := (ContinuousLinearMap.snd ℝ F ℝ).contMDiff.comp hf
  have hAE := ae_joint_slice_not_homeomorphic_projectivePlane hdim μ hf₁ hf₂
  obtain ⟨t, ht, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos (μ.prod volume) c (sub_pos.mpr hεs)).ne' (ae_restrict_of_ae hAE)
  have ht' := mem_ball.mp ht
  have htc : t ∈ closedBall c r := mem_closedBall.mpr (by linarith)
  let S := {x : M | (f x).1 = t.1 ∧ (f x).2 ≤ t.2}
  have hSC : IsCompact S := by
    apply hK.of_isClosed_subset
      ((isClosed_eq hf.continuous.fst continuous_const).inter
        (isClosed_le hf.continuous.snd continuous_const))
    intro x hx
    have h₁ : dist (P x).1 (f x).1 ≤ dist (P x) (f x) := le_max_left _ _
    have h₂ : dist (P x).2 (f x).2 ≤ dist (P x) (f x) := le_max_right _ _
    have ha := happ x
    rw [dist_comm] at ha
    have hb : dist t.1 c.1 ≤ dist t c := le_max_left _ _
    have hd : dist t.2 c.2 ≤ dist t c := le_max_right _ _
    change (f x).1 = t.1 ∧ (f x).2 ≤ t.2 at hx
    apply hbound x
    · rw [hx.1] at h₁
      linarith [dist_triangle (P x).1 t.1 c.1]
    · rw [Real.dist_eq] at h₂ hd
      linarith [hx.2, le_abs_self ((P x).2 - (f x).2), le_abs_self (t.2 - c.2)]
  let T := {x : M | (f x).1 = t.1 ∧ (f x).2 = t.2}
  have hmap (a : (F × ℝ) × Z) (ha : a ∈ D) : f (ψ a) = a.1 :=
    (heq ⟨a, ha, rfl⟩).trans (hproj a ha)
  let push (z : Z) : T := ⟨ψ (t, z), Prod.ext_iff.mp (hmap (t,z) ⟨htc, mem_univ z⟩)⟩
  have hi : Function.Injective push := by
    intro z w h
    exact congrArg Prod.snd (hinj ⟨htc, mem_univ z⟩ ⟨htc, mem_univ w⟩ (congrArg Subtype.val h))
  have hs : Function.Surjective push := by
    rintro ⟨x, hx⟩
    have hft : f x = t := Prod.ext hx.1 hx.2
    have ha := happ x
    rw [hft, dist_comm] at ha
    have hdist := dist_triangle (P x) t c
    obtain ⟨⟨s,z⟩, hsz, he⟩ := hwindow (show P x ∈ ball c s from
      mem_ball.mpr (by linarith))
    have hst : s = t := (hmap (s,z) hsz).symm.trans (he ▸ hft)
    subst s
    exact ⟨z, Subtype.ext he⟩
  have hpush : Continuous push := (hψ.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨htc, mem_univ z⟩)).subtype_mk _
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective push ⟨hi,hs⟩) hpush
  rintro ⟨hZ⟩
  exact hgood hSC ⟨e.symm.trans hZ⟩

end DifferentialGeometry
