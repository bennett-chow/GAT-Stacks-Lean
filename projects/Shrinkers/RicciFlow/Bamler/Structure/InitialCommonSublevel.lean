/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelCommonSublevel
import RicciFlow.Bamler.Entropy.ZeroDimension
import RicciFlow.Bamler.Structure.ShortHeatOverlap
import RicciFlow.Bamler.Structure.HeatOverlapToKernel
import RicciFlow.Bamler.Structure.DistanceExpansionTimes
import RicciFlow.Bamler.Structure.DistanceExpansionBudgets
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # Positive-volume common potential sublevels near a selfsimilar pole

Bamler III arXiv2009.03243v2, unnumbered Claim in Section9 at source2766–2768.
The proof uses actual kernel overlap and density truncation. It does not invoke
any distance-expansion conclusion or impose the source's auxiliary center ball.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem density_scale_eq (n : ℕ) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    (η * r ^ 2) ^ ((n : ℝ) / 2) = η ^ ((n : ℝ) / 2) * r ^ n := by
  rw [Real.mul_rpow hη.le (sq_nonneg r)]
  congr 1
  rw [← Real.rpow_natCast_mul hr.le 2]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring, Real.rpow_natCast]

private theorem IsAlmostSelfsimilar.initial_common_potential_sublevel
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y η A s u w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ η / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (haw : a ≤ w) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁) (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc (splittingStart T η r) (splittingEnd T η r))
    (hσ : u - s = η * r ^ 2) (hΔ : w - u = η * r ^ 2)
    (hshort : v - s ≤ T - v) (hA : (T - u) / (u - s) ≤ A)
    (hgap₁ : η * r ^ 2 ≤ T₁ - v)
    (D L : ℝ≥0) (hL₀ : T - w ≤ L * (w - u)) (hL₁ : T₁ - w ≤ L * (w - u))
    (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤
        D * Real.sqrt (w - u)) :
    let n := Module.finrank ℝ E
    let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
    let c := shortHeatOverlapLower n Y η A D L / C
    let U := shortHeatFirstKernelCoefficient n Y η L
    let V := shortHeatSecondKernelCoefficient n Y η D L
    let B := Real.log (DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDensityPrefactor n 1 /
      (c / 4))
    let cv := c * η ^ ((n : ℝ) / 2) / (2 * U * V)
    ∃ G : Set M, MeasurableSet G ∧
      (∀ x ∈ G, kernelPotential S.base.metric K u T p x ≤ B ∧
        kernelPotential S.base.metric K u T₁ q x ≤ B) ∧
      0 < cv ∧ cv * r ^ n ≤ (sliceVolume S.base.metric u).real G := by
  intro n C c U V B cv
  let d := (η * r ^ 2) ^ ((n : ℝ) / 2)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη.1 hr2
  have hd : 0 < d := Real.rpow_pos_of_pos hm _
  have hsu : s < u := sub_pos.mp (hσ ▸ hm)
  have hgap₀ : η * r ^ 2 ≤ T - u := by linarith only [hσ, hshort, huv]
  have hgap₁u : η * r ^ 2 ≤ T₁ - u := hgap₁.trans (sub_le_sub_left huv T₁)
  have huT : u < T := sub_pos.mp (hm.trans_le hgap₀)
  have huT₁ : u < T₁ := sub_pos.mp (hm.trans_le hgap₁u)
  have hα : 1 ≤ (T - u) / (u - s) :=
    (one_le_div (sub_pos.mpr hsu)).mpr (by linarith only [hσ, hgap₀])
  have hApos : 0 < A := zero_lt_one.trans_le (hα.trans hA)
  have hC : 0 < C := selfsimilarHeatTestConstant_pos n hApos
  have hc : 0 < c := div_pos (shortHeatOverlapLower_pos n Y η A D L) hC
  have hkb := kernelBound_pos (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
    (mul_nonneg hη.1.le (by positivity : 0 ≤ 1 + (L : ℝ)))
  have hU : 0 < U := mul_pos hkb (Real.exp_pos _)
  have hV : 0 < V := mul_pos hkb (Real.exp_pos _)
  have hcv : 0 < cv := div_pos (mul_pos hc (Real.rpow_pos_of_pos hη.1 _))
    (mul_pos (mul_pos (by norm_num) hU) hV)
  obtain ⟨hP, hUbound, hVbound⟩ := h.initial_heat_overlap_and_kernel_bounds hS hK hg
    hflow hcarrier ha hTb h₁b hη hsmall hanchor haw hw₀ hw₁ huv hsub hσ hΔ
    hshort hA hgap₁ D L hL₀ hL₁ q hD
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hδη : δ ≤ η := hsmall.trans (by linarith only [hη.1])
  have hstart : splittingStart T δ r ≤ splittingStart T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδη) hr2.le) T
  have hau : a ≤ u := ha.trans (hstart.trans (hsub hu).1)
  have hflow₀ : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrier₀ : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have hf (x : M) : -weightedPotentialLowerConstant n (Y + 1) ≤
      kernelPotential S.base.metric K u T p x :=
    h.kernelPotential_ge hS hK hg ha hTb hflow₀ hcarrier₀ hη hsmall hanchor (hsub hu) x
  have hri : r ^ 2 ≤ T - a := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi hr2.le
    dsimp only [splittingStart] at ha
    nlinarith only [hh, ha]
  have hW := pointedNashEntropy_nonpos S hS hK hg hTb hflow₀ hcarrier₀ ⟨hr2, hri⟩ p
  have hcore := kernel_overlap_ge_of_heatTest hK hau huT hTb huT₁ h₁b hsu hα hA
    (show 0 ≤ weightedPotentialLowerConstant n (Y + 1) from le_max_left _ _)
    hW p q hf hP
  have hoverlap : c / d ≤ ∫ x, K p T x u * K q T₁ x u ∂sliceVolume S.base.metric u := by
    convert hcore using 1
    dsimp only [c, d, C, n]
    ring
  obtain ⟨G, hG, hfG, _, hvol⟩ :=
    common_kernel_potential_sublevel_scaled hK hau hTb h₁b
      hm hgap₀ hgap₁u hU hV hc p q (hUbound u hu) (hVbound u hu) hoverlap
  refine ⟨G, hG, hfG, hcv, ?_⟩
  convert hvol using 1
  dsimp only [cv]
  rw [density_scale_eq n hη.1 h.radius_pos]
  ring

private def positiveCommonPotentialBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  let η := β / 4
  let A := (distanceExpansionTerminalBudget β : ℝ) + 1
  let D' := distanceExpansionTransportBudget D β
  let L := distanceExpansionTerminalBudget β
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let c := shortHeatOverlapLower n Y η A D' L / C
  Real.log (DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDensityPrefactor n 1 / (c / 4))

private def positiveCommonVolumeCoefficient (n : ℕ) (Y D β : ℝ) : ℝ :=
  let η := β / 4
  let A := (distanceExpansionTerminalBudget β : ℝ) + 1
  let D' := distanceExpansionTransportBudget D β
  let L := distanceExpansionTerminalBudget β
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let c := shortHeatOverlapLower n Y η A D' L / C
  c * η ^ ((n : ℝ) / 2) /
    (2 * shortHeatFirstKernelCoefficient n Y η L * shortHeatSecondKernelCoefficient n Y η D' L)

private theorem IsAlmostSelfsimilar.exists_common_potential_sublevel_at_quarter_time_of_pos
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : 0 < β) (hsmall : δ ≤ β / 8)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hsmall ha hsep hw
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2.le h₁b q)).toReal ≤ D * r →
    let u := w - β * r ^ 2 / 4
    let B := positiveCommonPotentialBound (Module.finrank ℝ E) Y D β
    let c := positiveCommonVolumeCoefficient (Module.finrank ℝ E) Y D β
    ∃ G : Set M, MeasurableSet G ∧
      (∀ x ∈ G, kernelPotential S.base.metric K u T p x ≤ B ∧
        kernelPotential S.base.metric K u T₁ q x ≤ B) ∧
      0 < c ∧ c * r ^ (Module.finrank ℝ E) ≤ (sliceVolume S.base.metric u).real G := by
  intro hw' hD u B c
  have hβ1 : β ∈ Ioc (0 : ℝ) 1 :=
    ⟨hβ, distanceExpansion_beta_le_one hβ h.radius_pos hw⟩
  let η := β / 4
  let A := (distanceExpansionTerminalBudget β : ℝ) + 1
  let D' := distanceExpansionTransportBudget D β
  let L := distanceExpansionTerminalBudget β
  let s := w - β * r ^ 2 / 2
  have hgap := distanceExpansion_terminal_gap_bounds hβ hsep hw
  have hshort : w - w ≤ β * r ^ 2 / 2 := by
    rw [sub_self]
    positivity
  obtain ⟨hη, _, huv, hσ, hΔ, hsub, hshort', _, hA, hL₀, _, _⟩ :=
    distanceExpansion_shifted_time_bounds hβ1 h.radius_pos (le_rfl : w ≤ w)
      hshort hgap.1.1 hgap.1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hL₁, _, _⟩ :=
    distanceExpansion_shifted_time_bounds hβ1 h.radius_pos (le_rfl : w ≤ w)
      hshort hgap.2.1 hgap.2.2
  have hgap₁ : η * r ^ 2 ≤ T₁ - w := by
    have hh : η ≤ β := by dsimp only [η]; linarith only [hβ]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg r)).trans hgap.2.1
  have hD' : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2.le h₁b q)).toReal ≤
      D' * Real.sqrt (w - u) := by
    rw [hΔ]
    exact hD.trans (distanceExpansion_transport_rescaling D hβ h.radius_pos.le)
  have hsmall' : δ ≤ η / 2 := by
    convert hsmall using 1
    dsimp only [η]
    ring
  exact h.initial_common_potential_sublevel hS hK hg hflow hcarrier ha hTb h₁b
    hη hsmall' hanchor hw'.1 hw'.2.1.le hw'.2.2.le huv hsub hσ hΔ hshort' hA
    hgap₁ D' L hL₀ hL₁ q hD'

private theorem positiveCommonVolumeCoefficient_pos (n : ℕ) (hn : 0 < n)
    (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < positiveCommonVolumeCoefficient n Y D β := by
  let η := β / 4
  let A := (distanceExpansionTerminalBudget β : ℝ) + 1
  let D' := distanceExpansionTransportBudget D β
  let L := distanceExpansionTerminalBudget β
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 < C := selfsimilarHeatTestConstant_pos n hA
  have hc : 0 < shortHeatOverlapLower n Y η A D' L / C :=
    div_pos (shortHeatOverlapLower_pos n Y η A D' L) hC
  have hk := kernelBound_pos hn (mul_nonneg hη.le (by positivity : 0 ≤ 1 + (L : ℝ)))
  have hU : 0 < shortHeatFirstKernelCoefficient n Y η L := mul_pos hk (Real.exp_pos _)
  have hV : 0 < shortHeatSecondKernelCoefficient n Y η D' L := mul_pos hk (Real.exp_pos _)
  exact div_pos (mul_pos hc (Real.rpow_pos_of_pos hη _))
    (mul_pos (mul_pos (by norm_num) hU) hV)


/-- Uniform common potential bound, with the exact zero-dimensional value. -/
def commonPotentialSublevelBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  if n = 0 then 0 else positiveCommonPotentialBound n Y D β
/-- Uniform positive volume coefficient, with exact value1 in dimension zero. -/
def commonPotentialSublevelVolumeCoefficient (n : ℕ) (Y D β : ℝ) : ℝ :=
  if n = 0 then 1 else positiveCommonVolumeCoefficient n Y D β
/-- The volume coefficient is positive before any geometry or scale is chosen. -/
theorem commonPotentialSublevelVolumeCoefficient_pos (n : ℕ) (Y D : ℝ)
    {β : ℝ} (hβ : 0 < β) : 0 < commonPotentialSublevelVolumeCoefficient n Y D β := by
  by_cases hn : n = 0
  · simp [commonPotentialSublevelVolumeCoefficient, hn]
  · simpa only [commonPotentialSublevelVolumeCoefficient, ite_eq_right hn] using
      positiveCommonVolumeCoefficient_pos n (Nat.pos_of_ne_zero hn) Y D hβ

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The common-sublevel Claim on an admitted slab, at the actual earlier quarter
time and every positive radius, in every dimension. -/
theorem IsAlmostSelfsimilar.exists_common_potential_sublevel_at_quarter_time
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : 0 < β) (hsmall : δ ≤ β / 8)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    letI : PreconnectedSpace M := hK.preconnectedSpace
      (ha.trans_lt ((sub_lt_self T
        (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))).trans_le hTb))
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hsmall ha hsep hw
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2.le h₁b q)).toReal ≤ D * r →
    let u := w - β * r ^ 2 / 4
    let B := commonPotentialSublevelBound (Module.finrank ℝ E) Y D β
    let c := commonPotentialSublevelVolumeCoefficient (Module.finrank ℝ E) Y D β
    ∃ G : Set M, MeasurableSet G ∧
      (∀ x ∈ G, kernelPotential S.base.metric K u T p x ≤ B ∧
        kernelPotential S.base.metric K u T₁ q x ≤ B) ∧
      0 < c ∧ c * r ^ (Module.finrank ℝ E) ≤ (sliceVolume S.base.metric u).real G := by
  intro hw' hD u B c
  have haT : splittingStart T δ r < T :=
    sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
  let : PreconnectedSpace M := hK.preconnectedSpace (ha.trans_lt (haT.trans_le hTb))
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  by_cases hn : Module.finrank ℝ E = 0
  · have hβ1 : β ∈ Ioc (0 : ℝ) 1 :=
      ⟨hβ, distanceExpansion_beta_le_one hβ h.radius_pos hw⟩
    let η := β / 4
    have hgap := distanceExpansion_terminal_gap_bounds hβ hsep hw
    have hshort : w - w ≤ β * r ^ 2 / 2 := by rw [sub_self]; positivity
    obtain ⟨hη, _, huw, _, hΔ, hsub, _, _, _, _, _, _⟩ :=
      distanceExpansion_shifted_time_bounds hβ1 h.radius_pos (le_rfl : w ≤ w)
        hshort hgap.1.1 hgap.1.2
    have hδη : δ ≤ η := by dsimp only [η]; linarith only [hsmall, hβ]
    have hstart : splittingStart T δ r ≤ splittingStart T η r :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδη)
        (sq_nonneg r)) T
    have hu : u ∈ Icc u w := ⟨le_rfl, huw⟩
    have hau : a ≤ u := ha.trans (hstart.trans (hsub hu).1)
    have huT : u < T := huw.trans_lt hw'.2.1
    have huT₁ : u < T₁ := huw.trans_lt hw'.2.2
    have hB : B = 0 := by simp [B, commonPotentialSublevelBound, hn]
    have hc : c = 1 := by simp [c, commonPotentialSublevelVolumeCoefficient, hn]
    refine ⟨univ, MeasurableSet.univ, ?_, hc ▸ zero_lt_one, ?_⟩
    · intro x _
      rw [kernelPotential_eq_zero_of_finrank_eq_zero hn hK hau huT hTb,
        kernelPotential_eq_zero_of_finrank_eq_zero hn hK hau huT₁ h₁b, hB]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hc, hn, pow_zero, mul_one]
      rw [sliceVolume,
        DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero
          hn (S.base.metric u) p]
      simp
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    simpa only [B, c, commonPotentialSublevelBound, commonPotentialSublevelVolumeCoefficient,
      ite_eq_right hn] using h.exists_common_potential_sublevel_at_quarter_time_of_pos
        hS hK hg hflow hcarrier ha hTb h₁b hβ hsmall hanchor hsep hw q hD

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- Bamler III Section9 common-sublevel Claim on the original interval. The full
kernel derives connectedness; neither an enlarged slab nor overlap/potential
bounds are supplied. Constants depend only on n,Y,D,beta and volume scales as r^n. -/
theorem IsAlmostSelfsimilar.exists_common_potential_sublevel_on_interval
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T T₁ δ r Y D β w : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hT₁ : T₁ ∈ J.carrier) (hβ : 0 < β)
    (hsmall : δ ≤ β / 8)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    let hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
        rcases le_total T T₁ with hh | hh
        · simpa only [max_eq_right hh] using hT₁
        · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
    let hKslab := hK (splittingStart T δ r) (max T T₁) (haT.trans_le (le_max_left _ _)) hslab
    letI : PreconnectedSpace M := hKslab.preconnectedSpace (haT.trans_le (le_max_left _ _))
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hsmall le_rfl hsep hw
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.1.le (le_max_left _ _) p)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.2.le
        (le_max_right _ _) q)).toReal
        ≤ D * r →
    let u := w - β * r ^ 2 / 4
    let B := commonPotentialSublevelBound (Module.finrank ℝ E) Y D β
    let c := commonPotentialSublevelVolumeCoefficient (Module.finrank ℝ E) Y D β
    ∃ G : Set M, MeasurableSet G ∧
      (∀ x ∈ G, kernelPotential S.base.metric K u T p x ≤ B ∧
        kernelPotential S.base.metric K u T₁ q x ≤ B) ∧
      0 < c ∧ c * r ^ (Module.finrank ℝ E) ≤ (sliceVolume S.base.metric u).real G := by
  dsimp only
  intro hD
  have haT : splittingStart T δ r < T :=
    sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
  have hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
    hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
      rcases le_total T T₁ with hh | hh
      · simpa only [max_eq_right hh] using hT₁
      · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
  have hab := haT.trans_le (le_max_left T T₁)
  have hKslab := hK (splittingStart T δ r) (max T T₁) hab hslab
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) (max T T₁) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo (splittingStart T δ r) (max T T₁) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace hab
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact h.exists_common_potential_sublevel_at_quarter_time hS hKslab hg hreg hslab le_rfl
    (le_max_left _ _) (le_max_right _ _) hβ hsmall hanchor hsep hw q hD


end RicciFlow.Bamler.Structure
