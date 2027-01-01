/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.LipschitzDistortion
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import Mathlib.Analysis.InnerProductSpace.Adjoint
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Localization
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual Sobolev pullback under a source diffeomorphism

C1 source changes with bounded derivative and Lipschitz inverse act on actual
H1 witnesses with the adjoint chain rule. Compactly supported changes preserve
an open source and give compact zero-trace differences. The same local witness
has the integrable inverse-Jacobian energy formula on that source.

This supplies the genuine competitors used in domain first variation without
postulating the transformed weak gradient or an energy identity.
-/

section
section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem source_homeomorph_map_le (Φ : E ≃ₜ E) {K : ℝ≥0}
    (hK : LipschitzWith K Φ.symm) :
    (volume : Measure E).map Φ ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E • (volume : Measure E) := by
  have ha : AntilipschitzWith K Φ := by
    intro x y
    simpa only [Φ.symm_apply_apply] using hK (Φ x) (Φ y)
  exact ha.map_addHaar_le (volume : Measure E) Φ.continuous.measurable

private theorem source_memLp_comp (Φ : E ≃ₜ E) {K : ℝ≥0}
    (hK : LipschitzWith K Φ.symm) {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E)) :
    MemLp (fun x => f (Φ x)) 2 (volume : Measure E) := by
  exact (hf.of_measure_le_smul (by finiteness)
    (source_homeomorph_map_le Φ hK)).comp_of_map Φ.continuous.aemeasurable

private theorem source_tendsto_comp (Φ : E ≃ₜ E) {K : ℝ≥0}
    (hK : LipschitzWith K Φ.symm) {f : ℕ → E → ℝ} {u : E → ℝ}
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 (volume : Measure E))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n (Φ x) - u (Φ x)) 2 (volume : Measure E))
      atTop (𝓝 0) := by
  let C : ℝ≥0∞ := (K : ℝ≥0∞) ^ Module.finrank ℝ E
  have hC : C ≠ ∞ := by dsimp only [C]; finiteness
  have hfac : C ^ ((1 / (2 : ℝ≥0∞)).toReal) ≠ ∞ := by finiteness
  have hmajor := ENNReal.Tendsto.const_mul
    (a := C ^ ((1 / (2 : ℝ≥0∞)).toReal)) hlim (Or.inr hfac)
  simp only [mul_zero] at hmajor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ => zero_le)
  intro n
  have h := eLpNorm_le_of_measure_le_smul (source_homeomorph_map_le Φ hK)
    (f := fun x => f n x - u x) (p := 2)
  rw [Φ.measurableEmbedding.eLpNorm_map_measure] at h
  exact h

private theorem source_tendsto_weighted {w : E → ℝ}
    (hw : MemLp w ∞ (volume : Measure E)) {f : ℕ → E → ℝ} {u : E → ℝ}
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 (volume : Measure E))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => w x * f n x - w x * u x) 2 (volume : Measure E))
      atTop (𝓝 0) := by
  have hmajor := ENNReal.Tendsto.const_mul
    (a := eLpNorm w ∞ (volume : Measure E)) hlim (Or.inr hw.eLpNorm_ne_top)
  simp only [mul_zero] at hmajor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ => zero_le)
  intro n
  have heq : (fun x => w x * f n x - w x * u x) = w • (f n - u) := by
    funext x
    exact (mul_sub (w x) (f n x) (u x)).symm
  change eLpNorm (fun x => w x * f n x - w x * u x) 2 (volume : Measure E) ≤
    eLpNorm w ∞ (volume : Measure E) * eLpNorm (fun x => f n x - u x) 2 (volume : Measure E)
  rw [heq]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hw.aestronglyMeasurable

private theorem source_clm_apply_sum (T : E →L[ℝ] ℝ) (v : E) :
    T v = ∑ l : Fin d, v l * T (EuclideanSpace.single l 1) := by
  have hv : (∑ l : Fin d, v l • EuclideanSpace.single l 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg T hv).symm

private theorem source_adjoint_coordinate (A : E →L[ℝ] E) (g : E) (j : Fin d) :
    (A.adjoint g) j = ∑ l : Fin d, (A (EuclideanSpace.single j 1)) l * g l := by
  calc
    (A.adjoint g) j = inner ℝ (A.adjoint g) (EuclideanSpace.single j 1) := by
      simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    _ = inner ℝ g (A (EuclideanSpace.single j 1)) :=
      A.adjoint_inner_left (EuclideanSpace.single j 1) g
    _ = _ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.star_apply, star_trivial]

private theorem source_coefficient_memLp (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ)
    {B : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (j l : Fin d) :
    MemLp (fun x => (fderiv ℝ Φ x (EuclideanSpace.single j 1)) l) ∞ (volume : Measure E) := by
  have hc : Continuous (fun x => (fderiv ℝ Φ x (EuclideanSpace.single j 1)) l) :=
    (EuclideanSpace.proj l).continuous.comp
      ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  apply memLp_top_of_bound hc.aestronglyMeasurable (B : ℝ)
  filter_upwards [] with x
  calc
    ‖(fderiv ℝ Φ x (EuclideanSpace.single j 1)) l‖
        ≤ ‖fderiv ℝ Φ x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖fderiv ℝ Φ x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
      (fderiv ℝ Φ x).le_opNorm _
    _ = ‖fderiv ℝ Φ x‖ := by simp
    _ ≤ B := hB x

private theorem source_adjoint_memLp (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ)
    {B K : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (hK : LipschitzWith K Φ.symm)
    {g : E → E} (hg : ∀ l, MemLp (fun x => g x l) 2 (volume : Measure E)) (j : Fin d) :
    MemLp (fun x => ((fderiv ℝ Φ x).adjoint (g (Φ x))) j) 2 (volume : Measure E) := by
  simp_rw [source_adjoint_coordinate]
  apply memLp_finsetSum Finset.univ
  intro l _
  exact (source_coefficient_memLp Φ hΦ hB j l).fun_mul
    (source_memLp_comp Φ hK (hg l))

private theorem source_tendsto_derivative (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ)
    {B K : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (hK : LipschitzWith K Φ.symm)
    {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ 1 (f n)) {g : E → E}
    (hlim : ∀ l, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (f n) x (EuclideanSpace.single l 1) - g x l) 2 (volume : Measure E))
        atTop (𝓝 0)) (j : Fin d) :
    Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (f n ∘ Φ) x (EuclideanSpace.single j 1) -
        ((fderiv ℝ Φ x).adjoint (g (Φ x))) j) 2 (volume : Measure E)) atTop (𝓝 0) := by
  have hweighted (l : Fin d) := source_tendsto_weighted
    (source_coefficient_memLp Φ hΦ hB j l) (source_tendsto_comp Φ hK (hlim l))
  have hsum := tendsto_finsetSum Finset.univ (fun l _ => hweighted l)
  simp only [Finset.sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro n
  have heq : (fun x => fderiv ℝ (f n ∘ Φ) x (EuclideanSpace.single j 1) -
      ((fderiv ℝ Φ x).adjoint (g (Φ x))) j) =
      ∑ l : Fin d, fun x =>
        (fderiv ℝ Φ x (EuclideanSpace.single j 1)) l *
          fderiv ℝ (f n) (Φ x) (EuclideanSpace.single l 1) -
        (fderiv ℝ Φ x (EuclideanSpace.single j 1)) l * g (Φ x) l := by
    funext x
    rw [fderiv_comp x ((hf n).differentiable one_ne_zero (Φ x))
      (hΦ.differentiable one_ne_zero x)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [source_clm_apply_sum (fderiv ℝ (f n) (Φ x))
      (fderiv ℝ Φ x (EuclideanSpace.single j 1))]
    simp only [source_adjoint_coordinate, Finset.sum_apply, Finset.sum_sub_distrib]
  change eLpNorm (fun x => fderiv ℝ (f n ∘ Φ) x (EuclideanSpace.single j 1) -
    ((fderiv ℝ Φ x).adjoint (g (Φ x))) j) 2 (volume : Measure E) ≤ _
  rw [heq]
  exact eLpNorm_sum_le (by norm_num)

/-- Pull back an actual global H1 witness by a C1 homeomorphism with bounded
first derivative and Lipschitz inverse. The retained gradient is the adjoint
of the actual derivative applied to the original gradient at the image point. -/
def MemW1pWitness.compC1Homeomorph {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ) {B K : ℝ≥0}
    (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (hK : LipschitzWith K Φ.symm) :
    MemW1pWitness 2 (u ∘ Φ) univ := by
  have hum : MemLp u 2 (volume : Measure E) := by simpa only [Measure.restrict_univ] using hu.memLp
  have hgm (l : Fin d) : MemLp (fun x => hu.weakGrad x l) 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp l
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let f (n : ℕ) : E → ℝ := mollifyEps (d := d) (hε n) u
  have hfc (n : ℕ) : ContDiff ℝ 1 (f n) :=
    (mollifyEps_contDiff (hε n) (hum.locallyIntegrable (by norm_num))).of_le (by simp)
  have hfm (n : ℕ) : MemLp (f n) 2 (volume : Measure E) := by
    exact (eLpNorm_mollifyEps_le (hε n) hum).trans_lt hum.eLpNorm_lt_top
  have hfdm (n : ℕ) (l : Fin d) :
      MemLp (fun x => fderiv ℝ (f n) x (EuclideanSpace.single l 1)) 2 (volume : Measure E) := by
    exact (eLpNorm_partial_mollifyEps_le_of_weakPartial_univ (hε n)
      (hum.locallyIntegrable (by norm_num)) (hgm l) (hu.isWeakGrad l)).trans_lt
        (hgm l).eLpNorm_lt_top
  have hcompm (n : ℕ) : MemLp (f n ∘ Φ) 2 (volume : Measure E) := source_memLp_comp Φ hK (hfm n)
  have hcompdm (n : ℕ) (j : Fin d) :
      MemLp (fun x => fderiv ℝ (f n ∘ Φ) x (EuclideanSpace.single j 1)) 2 (volume : Measure E) := by
    have heq : (fun x => fderiv ℝ (f n ∘ Φ) x (EuclideanSpace.single j 1)) =
        fun x => ∑ l : Fin d, (fderiv ℝ Φ x (EuclideanSpace.single j 1)) l *
          fderiv ℝ (f n) (Φ x) (EuclideanSpace.single l 1) := by
      funext x
      rw [fderiv_comp x ((hfc n).differentiable one_ne_zero (Φ x))
        (hΦ.differentiable one_ne_zero x)]
      simp only [ContinuousLinearMap.comp_apply]
      exact source_clm_apply_sum (fderiv ℝ (f n) (Φ x))
        (fderiv ℝ Φ x (EuclideanSpace.single j 1))
    rw [heq]
    apply memLp_finsetSum Finset.univ
    intro l _
    exact (source_coefficient_memLp Φ hΦ hB j l).fun_mul
      (source_memLp_comp Φ hK (hfdm n l))
  refine {
    memLp := by
      simpa only [Measure.restrict_univ, Function.comp_def] using source_memLp_comp Φ hK hum
    weakGrad := fun x => (fderiv ℝ Φ x).adjoint (hu.weakGrad (Φ x))
    weakGrad_component_memLp := fun j => by
      simpa only [Measure.restrict_univ] using source_adjoint_memLp Φ hΦ hB hK hgm j
    isWeakGrad := ?_ }
  intro j
  apply hasWeakPartialDeriv_of_tendsto_eLpNorm (by norm_num) j
    (fun n => (hcompm n).restrict univ) (fun n => (hcompdm n j).restrict univ)
    ((source_memLp_comp Φ hK hum).restrict univ)
    ((source_adjoint_memLp Φ hΦ hB hK hgm j).restrict univ)
  · intro n
    exact hasWeakPartialDeriv_of_contDiffOn isOpen_univ ((hfc n).comp hΦ).contDiffOn j
  · simpa only [Measure.restrict_univ, f, Function.comp_def] using source_tendsto_comp Φ hK
      (tendsto_eLpNorm_mollifyEps_sub_of_memLp hum hε hε0)
  · simpa only [Measure.restrict_univ] using source_tendsto_derivative Φ hΦ hB hK hfc
      (fun l => tendsto_eLpNorm_partial_mollifyEps_sub_weakGrad hu hε hε0 l) j

/-- The source pullback carries exactly the adjoint-transformed old gradient. -/
theorem MemW1pWitness.compC1Homeomorph_weakGrad {u : E → ℝ}
    (hu : MemW1pWitness 2 u univ) (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ)
    {B K : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (hK : LipschitzWith K Φ.symm) :
    (hu.compC1Homeomorph Φ hΦ hB hK).weakGrad =
      fun x => (fderiv ℝ Φ x).adjoint (hu.weakGrad (Φ x)) := rfl

/-- A C1 diffeomorphism with finite bounds on both actual first derivatives
preserves global H1. Bounds on zeroth or higher derivatives are unnecessary. -/
def MemW1pWitness.compC1Diffeomorph {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ) (hΦinv : ContDiff ℝ 1 Φ.symm)
    {B K : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B)
    (hK : ∀ x, ‖fderiv ℝ Φ.symm x‖ ≤ K) : MemW1pWitness 2 (u ∘ Φ) univ :=
  hu.compC1Homeomorph Φ hΦ hB
    (lipschitzWith_of_nnnorm_fderiv_le (hΦinv.differentiable one_ne_zero)
      (fun x => by exact_mod_cast hK x))

end DeGiorgi
end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem sourceLocal_mem_compact_iff (Φ : E ≃ₜ E) {C : Set E}
    (hfix : ∀ x ∉ C, Φ x = x) (x : E) : Φ x ∈ C ↔ x ∈ C := by
  constructor
  · intro hx
    by_contra hxc
    exact hxc (hfix x hxc ▸ hx)
  · intro hx
    by_contra hΦx
    have heq : Φ x = x := Φ.injective (hfix (Φ x) hΦx)
    exact hΦx (heq.symm ▸ hx)

private theorem sourceLocal_source_image (Φ : E ≃ₜ E) {C Ω : Set E}
    (hCΩ : C ⊆ Ω) (hfix : ∀ x ∉ C, Φ x = x) : Φ '' Ω = Ω := by
  have hpres (x : E) : Φ x ∈ Ω ↔ x ∈ Ω := by
    by_cases hx : x ∈ C
    · exact iff_of_true (hCΩ ((sourceLocal_mem_compact_iff Φ hfix x).2 hx)) (hCΩ hx)
    · rw [hfix x hx]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hpres x).2 hx
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    exact (hpres (Φ.symm y)).1 (by simpa only [Φ.apply_symm_apply] using hy)

private theorem sourceLocal_fderiv_eq_id (Φ : E ≃ₜ E) {C : Set E}
    (hC : IsClosed C) (hfix : ∀ x ∉ C, Φ x = x) {x : E} (hx : x ∉ C) :
    fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
  have heq : (Φ : E → E) =ᶠ[𝓝 x] id := by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    exact hfix y hy
  exact heq.fderiv_eq.trans (hasFDerivAt_id x).fderiv

private theorem sourceLocal_derivative_bound (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ)
    {C : Set E} (hC : IsCompact C) (hfix : ∀ x ∉ C, Φ x = x) :
    ∃ B : ℝ≥0, ∀ x, ‖fderiv ℝ Φ x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
    (hΦ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max M 1, zero_le_one.trans (le_max_right _ _)⟩, ?_⟩
  intro x
  by_cases hx : x ∈ C
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [sourceLocal_fderiv_eq_id Φ hC.isClosed hfix hx]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

/-- An actual C1 homeomorphism supported compactly inside an open source
preserves local H1. The witness retains the adjoint-transformed original
weak gradient on the source, and the actual difference has zero trace.
Only inverse Lipschitzness is assumed: the forward derivative bound is
obtained from the compact deformation set. -/
theorem MemW1pWitness.exists_compC1Homeomorph_compact [NeZero d]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ) {K : ℝ≥0} (hK : LipschitzWith K Φ.symm)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω)
    (hfix : ∀ x ∉ C, Φ x = x) :
    Φ '' Ω = Ω ∧
      ∃ hv : MemW1pWitness 2 (u ∘ Φ) Ω,
        EqOn hv.weakGrad
          (fun x => (fderiv ℝ Φ x).adjoint (hu.weakGrad (Φ x))) Ω ∧
        HasCompactSupport (fun x => u (Φ x) - u x) ∧
        tsupport (fun x => u (Φ x) - u x) ⊆ C ∧
        MemW01p 2 (fun x => u (Φ x) - u x) Ω := by
  obtain ⟨B, hB⟩ := sourceLocal_derivative_bound Φ hΦ hC hfix
  obtain ⟨U, hU, _, _, hUeq, hGeq⟩ :=
    hu.exists_compactly_supported_extension (by norm_num) hΩ hC hCΩ
  let hUP : MemW1pWitness 2 (U ∘ Φ) univ := hU.compC1Homeomorph Φ hΦ hB hK
  let hw0 : MemW1pWitness 2 (fun x => U (Φ x) + (-1 : ℝ) * U x) univ :=
    hUP.add (hU.smul (-1))
  have hweq (x : E) : U (Φ x) + (-1 : ℝ) * U x = u (Φ x) - u x := by
    by_cases hx : x ∈ C
    · rw [hUeq ((sourceLocal_mem_compact_iff Φ hfix x).2 hx), hUeq hx]
      ring
    · rw [hfix x hx]
      ring
  let hw : MemW1pWitness 2 (fun x => u (Φ x) - u x) univ :=
    hw0.congr (Filter.Eventually.of_forall hweq)
  have hwformula (x : E) : hw.weakGrad x =
      (fderiv ℝ Φ x).adjoint (hU.weakGrad (Φ x)) + (-1 : ℝ) • hU.weakGrad x := rfl
  let hwΩ : MemW1pWitness 2 (fun x => u (Φ x) - u x) Ω :=
    hw.restrict hΩ (subset_univ Ω)
  let hv0 := hu.add hwΩ
  have hveq : (fun x => u x + (u (Φ x) - u x)) =ᵐ[volume.restrict Ω] (u ∘ Φ) := by
    filter_upwards [] with x
    dsimp only [Function.comp_def]
    ring
  let hv : MemW1pWitness 2 (u ∘ Φ) Ω := hv0.congr hveq
  have hsupport : Function.support (fun x => u (Φ x) - u x) ⊆ C := by
    intro x hx
    by_contra hxc
    exact hx (by
      change u (Φ x) - u x = 0
      rw [hfix x hxc, sub_self])
  have hts : tsupport (fun x => u (Φ x) - u x) ⊆ C :=
    closure_minimal hsupport hC.isClosed
  have hcpt : HasCompactSupport (fun x => u (Φ x) - u x) :=
    hC.of_isClosed_subset (isClosed_tsupport _) hts
  refine ⟨sourceLocal_source_image Φ hCΩ hfix, hv, ?_, hcpt, hts, ?_⟩
  · intro x _
    change hu.weakGrad x + hw.weakGrad x =
      (fderiv ℝ Φ x).adjoint (hu.weakGrad (Φ x))
    rw [hwformula]
    by_cases hx : x ∈ C
    · rw [hGeq ((sourceLocal_mem_compact_iff Φ hfix x).2 hx), hGeq hx]
      simp only [neg_one_smul]
      abel
    · rw [hfix x hx, sourceLocal_fderiv_eq_id Φ hC.isClosed hfix hx]
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_one_smul]
      abel
  · have hz := memW01p_of_memW1p_of_tsupport_subset hΩ (by norm_num : (1 : ℝ) < 2)
      (by simpa only [ENNReal.ofReal_ofNat] using hwΩ.memW1p) hcpt (hts.trans hCΩ)
    simpa only [ENNReal.ofReal_ofNat] using hz

end DeGiorgi
end

end

section

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual energy of a pulled-back H1 witness equals the integrable density
transported by the inverse Jacobian and the same original weak gradient. -/
theorem MemW1pWitness.energy_compC1Diffeomorph {u : E → ℝ}
    (hu : MemW1pWitness 2 u univ) (Φ : E ≃ₜ E)
    (hΦ : ContDiff ℝ 1 Φ) (hΦinv : ContDiff ℝ 1 Φ.symm)
    {B K : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B)
    (hK : ∀ x, ‖fderiv ℝ Φ.symm x‖ ≤ K) :
    Integrable (fun y => |(fderiv ℝ Φ.symm y).det| *
      ‖(fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y)‖ ^ 2) (volume : Measure E) ∧
      (∫ x : E, ‖(hu.compC1Diffeomorph Φ hΦ hΦinv hB hK).weakGrad x‖ ^ 2) =
        ∫ y : E, |(fderiv ℝ Φ.symm y).det| *
          ‖(fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y)‖ ^ 2 := by
  let hv := hu.compC1Diffeomorph Φ hΦ hΦinv hB hK
  have hgradient (y : E) : hv.weakGrad (Φ.symm y) =
      (fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y) := by
    change (fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad (Φ (Φ.symm y))) = _
    rw [Φ.apply_symm_apply]
  have himage : Φ.symm '' (univ : Set E) = univ :=
    Set.image_univ.trans Φ.symm.surjective.range_eq
  have hderiv (x : E) (_hx : x ∈ (univ : Set E)) :
      HasFDerivWithinAt Φ.symm (fderiv ℝ Φ.symm x) univ x :=
    (hΦinv.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hi : Integrable (fun x : E => ‖hv.weakGrad x‖ ^ 2) (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hv.weakGrad_memLp.norm.integrable_sq
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure E) MeasurableSet.univ hderiv Φ.symm.injective.injOn
      (fun x : E => ‖hv.weakGrad x‖ ^ 2)
  have heq := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure E) MeasurableSet.univ hderiv Φ.symm.injective.injOn
      (fun x : E => ‖hv.weakGrad x‖ ^ 2)
  rw [himage] at hiff heq
  simp only [IntegrableOn, Measure.restrict_univ, smul_eq_mul, hgradient] at hiff heq
  exact ⟨hiff.mp hi, heq⟩

end DeGiorgi
end

end

end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compactly supported C1 source diffeomorphism preserves the open source and
produces a local H1 competitor with zero-trace difference. The energy of that
same witness equals its genuinely integrable inverse-Jacobian density. -/
theorem MemW1pWitness.exists_compC1Diffeomorph_compact_energy [NeZero d]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : E ≃ₜ E) (hΦ : ContDiff ℝ 1 Φ) (hΦinv : ContDiff ℝ 1 Φ.symm)
    {K : ℝ≥0} (hK : LipschitzWith K Φ.symm)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω)
    (hfix : ∀ x ∉ C, Φ x = x) :
    Φ '' Ω = Ω ∧ Φ ⁻¹' Ω = Ω ∧ Φ.symm '' Ω = Ω ∧
      ∃ hv : MemW1pWitness 2 (u ∘ Φ) Ω,
        EqOn hv.weakGrad
          (fun x => (fderiv ℝ Φ x).adjoint (hu.weakGrad (Φ x))) Ω ∧
        HasCompactSupport (fun x => u (Φ x) - u x) ∧
        tsupport (fun x => u (Φ x) - u x) ⊆ C ∧
        MemW01p 2 (fun x => u (Φ x) - u x) Ω ∧
        IntegrableOn (fun y => |(fderiv ℝ Φ.symm y).det| *
          ‖(fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y)‖ ^ 2) Ω
            (volume : Measure E) ∧
        (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) =
          ∫ y in Ω, |(fderiv ℝ Φ.symm y).det| *
            ‖(fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y)‖ ^ 2 := by
  obtain ⟨himage, hv, hgrad, hcpt, hsupport, hzero⟩ :=
    hu.exists_compC1Homeomorph_compact hΩ Φ hΦ hK hC hCΩ hfix
  have hpre : Φ ⁻¹' Ω = Ω := by
    calc
      Φ ⁻¹' Ω = Φ ⁻¹' (Φ '' Ω) := congrArg (fun S => Φ ⁻¹' S) himage.symm
      _ = Ω := Set.preimage_image_eq Ω Φ.injective
  have hsymm : Φ.symm '' Ω = Ω := by
    calc
      Φ.symm '' Ω = Φ.symm '' (Φ '' Ω) :=
        congrArg (fun S => Φ.symm '' S) himage.symm
      _ = Ω := Φ.toEquiv.symm_image_image Ω
  have hsymmMem (y : E) (hy : y ∈ Ω) : Φ.symm y ∈ Ω := by
    have hm : Φ.symm y ∈ Φ.symm '' Ω := ⟨y, hy, rfl⟩
    simpa only [hsymm] using hm
  have hgradient (y : E) (hy : y ∈ Ω) : hv.weakGrad (Φ.symm y) =
      (fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y) := by
    have hg := hgrad (hsymmMem y hy)
    change hv.weakGrad (Φ.symm y) =
      (fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad (Φ (Φ.symm y))) at hg
    simpa only [Φ.apply_symm_apply] using hg
  have hderiv (y : E) (_hy : y ∈ Ω) :
      HasFDerivWithinAt Φ.symm (fderiv ℝ Φ.symm y) Ω y :=
    (hΦinv.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
  have hi : IntegrableOn (fun x : E => ‖hv.weakGrad x‖ ^ 2) Ω
      (volume : Measure E) := hv.weakGrad_memLp.norm.integrable_sq
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure E) hΩ.measurableSet hderiv Φ.symm.injective.injOn
      (fun x : E => ‖hv.weakGrad x‖ ^ 2)
  have heq := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure E) hΩ.measurableSet hderiv Φ.symm.injective.injOn
      (fun x : E => ‖hv.weakGrad x‖ ^ 2)
  rw [hsymm] at hiff heq
  have hAe : (fun y : E => |(fderiv ℝ Φ.symm y).det| •
      ‖hv.weakGrad (Φ.symm y)‖ ^ 2) =ᵐ[volume.restrict Ω]
      (fun y : E => |(fderiv ℝ Φ.symm y).det| *
        ‖(fderiv ℝ Φ (Φ.symm y)).adjoint (hu.weakGrad y)‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [hgradient y hy]
    exact smul_eq_mul _ _
  exact ⟨himage, hpre, hsymm, hv, hgrad, hcpt, hsupport, hzero,
    (hiff.mp hi).congr hAe, heq.trans (integral_congr_ae hAe)⟩

end DeGiorgi
end

end
