/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceSmallBudget
import RicciFlow.Bamler.Structure.PotentialDifferenceWeightedBudget
import RicciFlow.Analysis.Heat.Evolving.WeightedEnergyInterpolation

/-! # Uniform weighted smallness for an original potential-difference family -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure
universe u v w z
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- One uniform accuracy cutoff gives actual weighted smallness on the original family. -/
theorem exists_original_family_potentialDifference_weighted_small_budget
    (n : ℕ) (hn : 0 < n) (Y D θ L «ω» : ℝ)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (_hlength : θ ≤ L) (_hω : 0 < «ω») :
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀
    ∃ (δbar : ℝ) (hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10)),
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      ∀ {ι : Type z} {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * θ)
        (hsmall : δ ≤ δbar)
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans hδbar.2
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      ∀ (α : ℝ), α ∈ Icc (0 : ℝ) (α₀ / 4) → ∀ i,
      let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      let F := fun t => ∫ x,
        ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ «ω» := by
  let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
  let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀
  obtain ⟨δE, hδE, hbase⟩ :=
    exists_continuous_original_family_potentialDifference_small_budget.{u, v, w, z} n hn
  obtain ⟨B, hB, hlarge⟩ :=
    exists_kernelPotentialDifference_weighted_budget_bound.{u, v, w} n hn Y D θ L hθ _hlength
  let ζ := («ω» / (1 + Real.sqrt B)) ^ 2
  have hden : 0 < 1 + Real.sqrt B := by positivity
  have hζ : 0 < ζ := sq_pos_of_pos (div_pos _hω hden)
  let ρ := potentialDifferenceExplicitSmallBudgetErrorTolerance n θ L ζ
  have hρ := potentialDifferenceExplicitSmallBudgetErrorTolerance_spec n θ L hζ
  let BR := (((n : ℝ) / (2 * θ)) + 1) / 2
  let κs := potentialDifferenceRicciGapCutoff 1 BR ρ
  let e := potentialDifferenceStaticTolerance θ L 1 ρ
  let η := twoPoleInnerBand θ L 1
  let capS := min (potentialDifferenceTransferThreshold n Y (2 * D) 1 θ L)
    (min e (twoPoleAlmostStaticThreshold n Y (2 * D) κs e))
  let capW := min (splittingWeightedComparisonThreshold n Y D θ L (α₀ / 2) α₀) (η / 2)
  let capE := δE ⟨(Y, 2 * D, 1, θ, L, ρ), zero_lt_one, hθ.1, hρ.1⟩
  have hκs : 0 < κs := (potentialDifferenceRicciGapCutoff_spec zero_lt_one hρ.1 BR).1
  have he : 0 < e := (potentialDifferenceStaticTolerance_spec hθ.1 hρ.1 L 1).1.1
  have hη := twoPoleInnerBand_spec hθ.1 L 1
  have hcapS : 0 < capS := lt_min
    (potentialDifferenceTransferThreshold_pos n Y (2 * D) L zero_lt_one hθ.1)
    (lt_min he (twoPoleAlmostStaticThreshold_pos n Y (2 * D) hκs he))
  have hcapW : 0 < capW := lt_min
    (splittingWeightedComparisonThreshold_pos n Y D L (α₀ / 2) α₀ hθ.1)
    (half_pos hη.1.1)
  have hcapE : 0 < capE :=
    (hδE ⟨(Y, 2 * D, 1, θ, L, ρ), zero_lt_one, hθ.1, hρ.1⟩).1
  let δbar := min (1 / 10 : ℝ) (min capE (min capS capW))
  have hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10) :=
    ⟨lt_min (by norm_num) (lt_min hcapE (lt_min hcapS hcapW)), min_le_left _ _⟩
  have hscalar : Real.sqrt ζ * Real.sqrt B ≤ «ω» := by
    rw [show Real.sqrt ζ = «ω» / (1 + Real.sqrt B) from
      Real.sqrt_sq (div_pos _hω hden).le]
    have hfrac : Real.sqrt B / (1 + Real.sqrt B) ≤ 1 :=
      (div_le_one hden).mpr (by linarith only [Real.sqrt_nonneg B])
    calc
      _ = «ω» * (Real.sqrt B / (1 + Real.sqrt B)) := by ring
      _ ≤ «ω» * 1 := mul_le_mul_of_nonneg_left hfrac _hω.le
      _ = «ω» := mul_one _
  refine ⟨δbar, hδbar, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  dsimp only
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans hδbar.2
  have hcE : δ ≤ capE := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcS : δ ≤ capS := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcW : δ ≤ capW := hsmall.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsep (i : ι) : |U i₀ - U i| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (horder i)), neg_sub]
    have hk := (splittingWeightedComparisonGap_spec n (α₀ / 2) α₀).2.1
    have hm := mul_le_mul_of_nonneg_right hk hθ.1.le
    linarith only [hgap i, hm, hθ.2]
  obtain ⟨_, hbc, hzero⟩ := hbase hdim S hinterval hregular hflow θ L ζ hθ.1 _hlength hζ
    U p i₀ h horder hsep hδ10 hcS hcE hanchor hD
  refine ⟨hbc, ?_⟩
  intro α hα i
  let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
  let g := S.base.metric
  let T := U i₀
  let a := splittingStart T δ 1
  let s := T - L
  let d := T - θ
  let band := Icc s d
  let ν := fun t => conjugateKernelMeasure g K T (p i₀) t
  let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
  let H₂ := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let wa := fun t x => Real.exp (α * kernelPotential g K t T (p i₀) x)
  change IntegrableOn (fun t => ∫ x,
      ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| + H₂ t x) * wa t x ∂ν t)
      (Icc s d) ∧ (∫ t in s..d, ∫ x,
      ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| + H₂ t x) * wa t x ∂ν t) ≤ «ω»
  have hsd : s ≤ d := sub_le_sub_left _hlength T
  rcases hsd.eq_or_lt with heq | hsd'
  · simp only [heq, Icc_self, intervalIntegral.integral_same]
    exact ⟨integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top), _hω.le⟩
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (j : ι) : splittingStart (U j) δ 1 < U j := sub_lt_self (U j)
    (mul_pos (inv_pos.mpr (h j).epsilon_pos) (sq_pos_of_pos (h j).radius_pos))
  have hslab (j : ι) : Icc a (U j) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h j).time_domain ⟨(haU j).le, le_rfl⟩)
  have hKs (j : ι) := isEvolvingHeatKernelOn_intervalHeatKernel g hinterval
    hflow.metric_local_extension a (U j) (haT.trans_le (horder j)) (hslab j)
  have hav : a ≤ T - 10 := by
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
  have haw : a ≤ T - 1 := hav.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hvT : T - 10 ≤ T := by linarith
  have hD0 : (riemannianWassersteinOne (g (T - 1))
      (conjugateKernelProbability g K (hKs i) haw hwT (horder i) (p i₀))
      (conjugateKernelProbability g K (hKs i) hav hvT (horder i) (p i₀))).toReal ≤ D := hD i₀
  have hS := hflow.isSolutionOn_of_ordConnected hinterval haT (hslab i₀)
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn
    hflow.metric_local_extension (hslab i)
  have hreg : Ioo a (U i) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans (hslab i))).trans hregular
  have hlargei := hlarge hdim S (h i₀) (h i) hS (hKs i) hg hreg (hslab i) le_rfl
    (horder i) le_rfl (horder i) (hgap i) hcW hα (hanchor i₀) (hanchor i) hD0 (hD i)
  have hδη : δ ≤ η / 2 := hcW.trans (min_le_right _ _)
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hband := (two_pole_long_band_subset_inner_bands (T := T) (U := T) (L := L)
    hθ.1 le_rfl (by simp : T - T ≤ (1 : ℝ))).1
  have hastart : a ≤ splittingStart T η 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T
  have has : a ≤ s := hastart.trans (hband (left_mem_Icc.mpr hsd)).1
  have hdT : d < T := sub_lt_self T hθ.1
  have hdU : d < U i := hdT.trans_le (horder i)
  have htime : band ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (band ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn (hKs i) (horder i) le_rfl 1 (p i₀) (p i)).mono
      (fun z hz => ⟨⟨has.trans hz.1.1,
        lt_min (hz.1.2.trans_lt hdT) (hz.1.2.trans_lt hdU)⟩, hz.2⟩)
  have hfc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential g K z.1 T (p i₀) z.2) (band ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier (hKs i) (horder i) (p i₀)).mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hwac : ContinuousOn (Function.uncurry wa) (band ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hfc.continuousOn.const_mul α)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl (horder i))) Subset.rfl)
  have hHc : ContinuousOn (Function.uncurry H₂) (band ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hbc) u hu
  let du := fun t x => derivWithin (fun r => u r x) band t
  let F := fun t x => (Real.sqrt (T - t))⁻¹ * |du t x| + H₂ t x
  have hduc : ContinuousOn (Function.uncurry du) (band ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hrootc : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
      (band ×ˢ univ) := (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
    (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
  have hFc : ContinuousOn (Function.uncurry F) (band ×ˢ univ) :=
    (hrootc.mul hduc.abs).add hHc
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _))
      (normSq0S_nonneg _ _ _ _)
  obtain ⟨hinterpI, hinterp⟩ := weighted_product_time_integrable_and_le_sqrt_energies
    (hKs i) hg has hsd hdT (horder i) (p i₀) F wa hFc hwac
    (fun t _ x => hF0 t x) (fun _ _ _ => (Real.exp_pos _).le)
  have heq : (fun t => ∫ x, F t x * wa t x ∂ν t) =ᵐ[volume.restrict band]
      (fun t => ∫ x, ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| + H₂ t x) *
        wa t x ∂ν t) := by
    filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u s d]
      with t ht
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F, du, band]
    rw [← ht x]
  refine ⟨hinterpI.congr heq, ?_⟩
  have heq0 := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
    (fun t x y => (Real.sqrt (T - t))⁻¹ * |y| + H₂ t x)
  have heq1 := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
    (fun t x y => ((Real.sqrt (T - t))⁻¹ * |y| + H₂ t x) * wa t x)
  have heq2 := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
    (fun t x y => ((Real.sqrt (T - t))⁻¹ * |y| + H₂ t x) * wa t x ^ 2)
  change (∫ t in s..d, ∫ x, F t x ∂ν t) = _ at heq0
  change (∫ t in s..d, ∫ x, F t x * wa t x ∂ν t) = _ at heq1
  change (∫ t in s..d, ∫ x, F t x * wa t x ^ 2 ∂ν t) = _ at heq2
  have h0 : (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ ζ := heq0.le.trans (hzero i)
  have h2 : (∫ t in s..d, ∫ x, F t x * wa t x ^ 2 ∂ν t) ≤ B := by
    rw [heq2]
    convert hlargei.2 using 1
    apply intervalIntegral.integral_congr
    intro t _
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [wa, H₂, ν, u, g, K]
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  rw [← heq1]
  exact hinterp.trans ((mul_le_mul (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hscalar)

end RicciFlow.Bamler.Structure
