import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

noncomputable section

namespace IndexTheory.Index.CoefficientRelocalization

open MeasureTheory Set Filter Topology
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal ContDiff

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- A fixed source cutoff may be inserted before pullback because it is one
on the image of the support of the fixed target multiplier. -/
theorem buffered_transport_eq {Φ : E → E} {A η : E → ℝ}
    (hone : ∀ y ∈ Φ '' tsupport A, η y = 1) (u : E → ℝ) :
    (fun x => A x * (η (Φ x) * u (Φ x))) = fun x => A x * u (Φ x) := by
  funext x
  by_cases hx : x ∈ tsupport A
  · rw [hone _ ⟨x, hx, rfl⟩, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- Finite-order scalar overlap transport with one fixed source buffer. The
constant is chosen before the section and its support need not lie in Ω'. -/
theorem exists_buffered_transport_bound
    {kmax : ℕ} {Ω Ω' : Set E} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    {A η : E → ℝ} (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A)
    (hAs : tsupport A ⊆ Ω) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω') (hone : ∀ y ∈ Φ.toFun '' tsupport A, η y = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      MemWkp k 2 (fun x => A x * u (Φ.toFun x)) univ ∧
      iteratedWeakSobolevNorm k 2 (fun x => A x * u (Φ.toFun x)) univ ≤
        ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u univ := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  obtain ⟨CA, hCA, hAb⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hA hAc k
  obtain ⟨Cη, hCη, hηb⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hη hηc k
  obtain ⟨KA, hKA, hKAb⟩ := wkpNorm_smul_smooth_bounded_le k hp hpt hΩ hA hCA
    (fun j hj x _ => hAb x j hj)
  obtain ⟨Kη, hKη, hKηb⟩ := wkpNorm_smul_smooth_bounded_le k hp hpt isOpen_univ hη hCη
    (fun j hj x _ => hηb x j hj)
  let KΦ := max (Φ.wkpCompositionConstant k 2) 1
  have hKΦ : 0 < KΦ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨KA * KΦ * Kη, mul_pos (mul_pos hKA hKΦ) hKη, ?_⟩
  intro u hu huc
  let v : E → ℝ := fun y => η y * u y
  have hv : ContDiff ℝ ∞ v := hη.mul hu
  have hvc : HasCompactSupport v := hηc.mul_right
  have hvs : tsupport v ⊆ Ω' := (tsupport_mul_subset_left (f := η) (g := u)).trans hηs
  have hvW : MemWkp k 2 v Ω' := MemWkp_of_smooth_compactSupport hΩ' hv hvc hvs hp k
  have hvcW : MemWkp k 2 (fun x => v (Φ.toFun x)) Ω :=
    hvW.comp_smoothDiffeoBoundedAtOrder k hk hp hpt hΩ hΩ' Φ hvc hvs
  have huW : MemWkp k 2 u univ :=
    MemWkp_of_smooth_compactSupport isOpen_univ hu huc (subset_univ _) hp k
  have hvWfull : MemWkp k 2 v univ :=
    MemWkp_of_smooth_compactSupport isOpen_univ hv hvc (subset_univ _) hp k
  have heq := buffered_transport_eq hone u
  have houtput : ContDiff ℝ ∞ (fun x => A x * u (Φ.toFun x)) :=
    hA.mul (hu.comp Φ.toFun_smooth)
  have houtc : HasCompactSupport (fun x => A x * u (Φ.toFun x)) := hAc.mul_right
  have houts : tsupport (fun x => A x * u (Φ.toFun x)) ⊆ Ω :=
    (tsupport_mul_subset_left (f := A) (g := fun x => u (Φ.toFun x))).trans hAs
  have houtW : MemWkp k 2 (fun x => A x * u (Φ.toFun x)) Ω :=
    MemWkp_of_smooth_compactSupport hΩ houtput houtc houts hp k
  refine ⟨MemWkp_of_smooth_compactSupport isOpen_univ houtput houtc (subset_univ _) hp k, ?_⟩
  rw [wkpNorm_extend_zero hp hΩ isOpen_univ (subset_univ _) houtW houts houtc]
  have hmul : iteratedWeakSobolevNorm k 2 (fun x => A x * u (Φ.toFun x)) Ω ≤
      ENNReal.ofReal KA * iteratedWeakSobolevNorm k 2 (fun x => v (Φ.toFun x)) Ω := by
    rw [← heq]
    exact hKAb hvcW
  have hcomp : iteratedWeakSobolevNorm k 2 (fun x => v (Φ.toFun x)) Ω ≤
      ENNReal.ofReal KΦ * iteratedWeakSobolevNorm k 2 v Ω' :=
    (Φ.wkpNorm_comp_smooth_le hp hpt hΩ hΩ' k hk hv hvc hvs).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (zero_le))
  calc
    iteratedWeakSobolevNorm k 2 (fun x => A x * u (Φ.toFun x)) Ω
        ≤ ENNReal.ofReal KA * iteratedWeakSobolevNorm k 2 (fun x => v (Φ.toFun x)) Ω := hmul
    _ ≤ ENNReal.ofReal KA * (ENNReal.ofReal KΦ * iteratedWeakSobolevNorm k 2 v Ω') :=
      mul_le_mul_of_nonneg_left hcomp (zero_le)
    _ ≤ ENNReal.ofReal KA * (ENNReal.ofReal KΦ * iteratedWeakSobolevNorm k 2 v univ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (wkpNorm_mono_set hp hΩ' (subset_univ _) hvWfull) (zero_le)) (zero_le)
    _ ≤ ENNReal.ofReal KA * (ENNReal.ofReal KΦ *
          (ENNReal.ofReal Kη * iteratedWeakSobolevNorm k 2 u univ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKηb huW) (zero_le)) (zero_le)
    _ = ENNReal.ofReal (KA * KΦ * Kη) * iteratedWeakSobolevNorm k 2 u univ := by
      rw [ENNReal.ofReal_mul (mul_pos hKA hKΦ).le, ENNReal.ofReal_mul hKA.le]
      ring

/-- The source buffer and all constants are constructed from fixed overlap
geometry and the target multiplier, before an input section is chosen. -/
theorem exists_supported_transport_bound
    {kmax : ℕ} {Ω Ω' : Set E} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    {A : E → ℝ} (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A)
    (hAs : tsupport A ⊆ Ω) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω' ∧
      (∀ y ∈ Φ.toFun '' tsupport A, η y = 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        MemWkp k 2 (fun x => A x * u (Φ.toFun x)) univ ∧
        iteratedWeakSobolevNorm k 2 (fun x => A x * u (Φ.toFun x)) univ ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u univ := by
  have hK := hAc.image Φ.continuous_toFun
  have hKs : Φ.toFun '' tsupport A ⊆ Ω' := by
    rintro y ⟨x, hx, rfl⟩
    exact Φ.mapsTo_toFun (hAs hx)
  obtain ⟨δ, η, _hδ, _hδs, hη, hηc, _hηrange, hηone, hηs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hΩ' hKs
  have hone : ∀ y ∈ Φ.toFun '' tsupport A, η y = 1 := fun y hy =>
    hηone y (Metric.self_subset_cthickening _ hy)
  exact ⟨η, hη, hηc, hηs, hone, exists_buffered_transport_bound hΩ hΩ' Φ k hk
    hA hAc hAs hη hηc hηs hone⟩

/-- One source cutoff and one constant work for a fixed finite family of
matrix entries, all supported in the same compact target buffer. -/
theorem exists_uniform_supported_transport_bound
    {κ : Type*} [Fintype κ] {kmax : ℕ} {Ω Ω' L : Set E}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (hk : k ≤ kmax)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω) (A : κ → E → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hAs : ∀ i, tsupport (A i) ⊆ L) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω' ∧
      (∀ y ∈ Φ.toFun '' L, η y = 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i (u : E → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        MemWkp k 2 (fun x => A i x * u (Φ.toFun x)) univ ∧
        iteratedWeakSobolevNorm k 2 (fun x => A i x * u (Φ.toFun x)) univ ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u univ := by
  classical
  have himage := hL.image Φ.continuous_toFun
  have himages : Φ.toFun '' L ⊆ Ω' := by
    rintro y ⟨x, hx, rfl⟩
    exact Φ.mapsTo_toFun (hLΩ hx)
  obtain ⟨δ, η, _hδ, _hδs, hη, hηc, _hηrange, hηone, hηs⟩ :=
    exists_smooth_cutoff_with_neighborhood himage hΩ' himages
  have hone : ∀ y ∈ Φ.toFun '' L, η y = 1 := fun y hy =>
    hηone y (Metric.self_subset_cthickening _ hy)
  have hbounds : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ),
      ContDiff ℝ ∞ u → HasCompactSupport u →
      MemWkp k 2 (fun x => A i x * u (Φ.toFun x)) univ ∧
      iteratedWeakSobolevNorm k 2 (fun x => A i x * u (Φ.toFun x)) univ ≤
        ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u univ := by
    intro i
    exact exists_buffered_transport_bound hΩ hΩ' Φ k hk (hA i)
      (hL.of_isClosed_subset (isClosed_tsupport _) (hAs i)) ((hAs i).trans hLΩ)
      hη hηc hηs (fun y hy => hone y ((image_mono (hAs i)) hy))
  choose C hC hb using hbounds
  let K : ℝ := 1 + ∑ i, C i
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨η, hη, hηc, hηs, hone, K, hK, ?_⟩
  intro i u hu huc
  have hi : C i ≤ K := by
    have hle : C i ≤ ∑ j, C j := Finset.single_le_sum
      (fun j _ => (hC j).le) (Finset.mem_univ i)
    dsimp [K]
    linarith
  exact ⟨(hb i u hu huc).1, (hb i u hu huc).2.trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hi) (zero_le))⟩

end IndexTheory.Index.CoefficientRelocalization
