/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonEnergySeparation
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Original finite-family gradient-energy separation on the fixed base band -/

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

/-- Original mixed transport and pairwise separation force genuine base-band energy separation. -/
theorem exists_original_family_potentialDifference_gradient_energy_separation :
    ∀ (n : ℕ) (hn : 0 < n) (Y D ℓ : ℝ) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1),
    let κ := potentialSeparationPoleGap n
    ∃ δbar : ℝ, ∃ hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10),
      ∀ (D₀ : ℝ) (_hDsep : potentialSeparationDistanceThreshold n Y ≤ D₀),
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
      ∀ {ι : Type z} [Fintype ι] {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * ℓ ^ 2)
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
      let hρ : ℓ ^ 2 ∈ Ioc (0 : ℝ) 1 :=
        ⟨sq_pos_of_pos hℓ.1, by nlinarith [hℓ.1, hℓ.2]⟩
      let havρ : a ≤ T - 2 * ℓ ^ 2 := hav.trans (by linarith only [hρ.2])
      let hvρT : T - 2 * ℓ ^ 2 ≤ T := by linarith only [hρ.1]
      (∀ i j, i ≠ j → D₀ * ℓ ≤
        (riemannianWassersteinOne (S.base.metric (T - 2 * ℓ ^ 2))
          (conjugateKernelProbability S.base.metric K (hKs i)
            havρ (hvρT.trans (horder i)) le_rfl (p i))
          (conjugateKernelProbability S.base.metric K (hKs j)
            havρ (hvρT.trans (horder j)) le_rfl (p j))).toReal) →
      Icc (T - 2) (T - 1) ⊆ J.carrier ∧
      ∀ i j, i ≠ j →
      let g := S.base.metric
      let u := fun k => kernelPotentialDifference g K T (U k) 1 (p i₀) (p k)
      let F := fun t => ∫ x, normGradSqFun (g t) (fun y => u i t y - u j t y) x
        ∂conjugateKernelMeasure g K T (p i₀) t
      IntegrableOn F (Icc (T - 2) (T - 1)) ∧
        ℓ ^ 2 ≤ ∫ t in (T - 2)..(T - 1), F t := by
  classical
  intro n hn Y D ℓ hℓ κ
  dsimp only
  let δbar := potentialSeparationCommonThreshold n Y (2 * D) 1 (ℓ ^ 2)
  have hρ : ℓ ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hℓ.1, (sq_le_one_iff₀ hℓ.1.le).mpr hℓ.2⟩
  have hδbar : δbar ∈ Ioc (0 : ℝ) (1 / 10) := by
    refine ⟨potentialSeparationCommonThreshold_pos n Y (2 * D) zero_lt_one hρ.1, ?_⟩
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  refine ⟨δbar, hδbar, ?_⟩
  intro D₀ hDsep E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  intro J S hinterval hregular hflow ι _ δ U p i₀ h horder hgap hsmall hanchor hD hsep
  let g := S.base.metric
  let K := intervalHeatKernel g hinterval hflow.metric_local_extension
  let T := U i₀
  let a := splittingStart T δ 1
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ 1 < U i := sub_lt_self (U i)
    (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval haT (hslab i₀)
  have hav : a ≤ T - 10 := by
    have hδ10 : δ ≤ 1 / 10 := hsmall.trans hδbar.2
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
  have has : a ≤ T - 2 := hav.trans (by linarith)
  have hsd : T - 2 ≤ T - 1 := by linarith
  have hdT : T - 1 < T := by linarith
  have hband : Icc (T - 2) (T - 1) ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  refine ⟨hband.trans (hslab i₀), ?_⟩
  intro i j hij
  let b := max (U i) (U j)
  have hUb : U i ≤ b := le_max_left _ _
  have hVb : U j ≤ b := le_max_right _ _
  have hTb : T ≤ b := (horder i).trans hUb
  have hab : a < b := haT.trans_le hTb
  have hbmem : b ∈ J.carrier := by
    rcases le_total (U i) (U j) with hij' | hji'
    · simpa only [b, max_eq_right hij'] using
        (h j).time_domain ⟨(haU j).le, le_rfl⟩
    · simpa only [b, max_eq_left hji'] using
        (h i).time_domain ⟨(haU i).le, le_rfl⟩
  have hcarrier : Icc a b ⊆ J.carrier :=
    hinterval.out ((h i₀).time_domain ⟨le_rfl, haT.le⟩) hbmem
  have hreg : Ioo a b ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  have hK : IsEvolvingHeatKernel g a b K :=
    isEvolvingHeatKernelOn_intervalHeatKernel g hinterval hflow.metric_local_extension
      a b hab hcarrier
  have hg : MetricFamilyLocallySmoothOn g a b :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hcarrier
  have hav1 : a ≤ T - 10 * (1 : ℝ) ^ 2 := by simpa only [one_pow, mul_one] using hav
  have hDi := splitting_common_time_wasserstein_le_of_source_bounds hK hav1 (horder i)
    hTb hUb (p i₀) (p i)
    (by simpa only [one_pow, mul_one, conjugateKernelProbability] using hD i₀)
    (by simpa only [one_pow, mul_one, conjugateKernelProbability] using hD i)
  have hDj := splitting_common_time_wasserstein_le_of_source_bounds hK hav1 (horder j)
    hTb hVb (p i₀) (p j)
    (by simpa only [one_pow, mul_one, conjugateKernelProbability] using hD i₀)
    (by simpa only [one_pow, mul_one, conjugateKernelProbability] using hD j)
  have hsmall' : δ ≤
      potentialSeparationCommonThreshold (Module.finrank ℝ E) Y (2 * D) 1 (ℓ ^ 2) := by
    simpa only [hdim] using hsmall
  have hDsep' : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀ := by
    simpa only [hdim] using hDsep
  have hgap' (k : ι) : U k - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ℓ ^ 2 := by
    simpa only [hdim] using hgap k
  have henergy := (h i₀).kernelPotentialDifference_gradient_energy_ge_of_common_transport
    (h i) (h j) hS hK hg hreg hcarrier le_rfl hTb hUb hVb
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1) hρ (horder i) (horder j)
    hDsep' hsmall' (hanchor i₀) (hanchor i) (hanchor j) (hgap' i) (hgap' j)
    (show T - 1 ∈ Icc (T - (1 : ℝ)⁻¹) T by norm_num)
    (by simpa only [one_pow, mul_one] using hDi)
    (by simpa only [one_pow, mul_one] using hDj)
    (by simpa only [Real.sqrt_sq hℓ.1.le, conjugateKernelProbability] using hsep i j hij)
  let u := fun k => kernelPotentialDifference g K T (U k) 1 (p i₀) (p k)
  have hu (k : ι) (hkb : U k ≤ b) :
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u k))
        (Icc (T - 2) (T - 1) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK hTb hkb 1 (p i₀) (p k)).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le (horder k))⟩)
        Subset.rfl)
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (hband.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hc := gradient_norm_sq_continuousOn_family g hmetric
    (fun t x => u i t x - u j t x) ((hu i hUb).sub (hu j hVb))
  have hi := (hK.continuousOn_conjugate_moving_integral hg haT hTb (p i₀) hband
    (fun t x => normGradSqFun (g t) (fun y => u i t y - u j t y) x) hc).integrableOn_Icc
      (μ := volume)
  exact ⟨hi, henergy⟩

end RicciFlow.Bamler.Structure
