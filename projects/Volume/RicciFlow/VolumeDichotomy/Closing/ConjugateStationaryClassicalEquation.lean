/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryClassicalPairing
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialDistribution

/-! # The classical equation supplies the actual local distributional equation -/

noncomputable section
open Set MeasureTheory DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "I" => Fin (Module.finrank ℝ E)
local notation "𝔪" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

private theorem integrable_supported_product {Ω : Set X} (op : IsOpen Ω)
    {u h : X → ℝ} (hu : ContinuousOn u Ω) (hh : Continuous h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ Ω) :
    Integrable (fun x => u x * h x) 𝔪 :=
  ((hu.mul hh.continuousOn).continuous_of_tsupport_subset op
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

/-- Classical smooth solutions supply the literal full-potential weak equation
on their actual open smooth domain, before any singular-set cutoff is removed. -/
theorem stationaryPotentialDistributionalEquation_of_classical
    {Ω : Set X} (op : IsOpen Ω)
    {A : X → Matrix I I ℝ} {β : X → I → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (su : ContDiffOn ℝ ∞ u Ω)
    (equation : ∀ z ∈ Ω,
      -(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
        (0, chartModelBasis E i) (0, chartModelBasis E j)) +
      (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis E i)) +
      fderiv ℝ u z (1, 0) + c z * u z = 0) :
    StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω := by
  have du := su.fderiv_of_isOpen op (m := ∞) (by simp)
  have ddu := du.fderiv_of_isOpen op (m := ∞) (by simp)
  have localInt : LocallyIntegrableOn u Ω 𝔪 := by
    apply (locallyIntegrableOn_iff op.isLocallyClosed).mpr
    intro K sub compact
    exact (su.continuousOn.mono sub).integrableOn_compact compact
  refine ⟨localInt, ?_⟩
  intro φ sφ compact sub
  let a i j z := A z i j * φ z
  let b i z := β z i * φ z
  have sa i j : ContDiff ℝ ∞ (a i j) :=
    ((sA i j).mul sφ.contDiffOn).contDiff_of_tsupport_subset op
      (tsupport_mul_subset_right.trans sub)
  have sb i : ContDiff ℝ ∞ (b i) :=
    ((sB i).mul sφ.contDiffOn).contDiff_of_tsupport_subset op
      (tsupport_mul_subset_right.trans sub)
  have ia i j : Integrable (fun z => u z * fderiv ℝ (fderiv ℝ (a i j)) z
      (0, chartModelBasis E j) (0, chartModelBasis E i)) 𝔪 := by
    apply integrable_supported_product op su.continuousOn
      (((sa i j).fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)
        |>.clm_apply continuous_const |>.clm_apply continuous_const)
      (((compact.mul_left.fderiv ℝ).fderiv_apply ℝ _).comp_left
        (g := fun L : X →L[ℝ] ℝ => L (0, chartModelBasis E i)) rfl)
    exact (tsupport_comp_subset (g := fun L : X →L[ℝ] ℝ =>
      L (0, chartModelBasis E i)) rfl _).trans
      ((tsupport_fderiv_apply_subset ℝ _).trans
        ((tsupport_fderiv_subset ℝ).trans (tsupport_mul_subset_right.trans sub)))
  have ib i : Integrable (fun z => u z * fderiv ℝ (b i) z
      (0, chartModelBasis E i)) 𝔪 :=
    integrable_supported_product op su.continuousOn
      ((sb i).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      (compact.mul_left.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_mul_subset_right.trans sub))
  have it : Integrable (fun z => u z * fderiv ℝ φ z (1, 0)) 𝔪 :=
    integrable_supported_product op su.continuousOn
      (sφ.continuous_fderiv (by simp) |>.clm_apply continuous_const)
      (compact.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans sub)
  have ic : Integrable (fun z => c z * u z * φ z) 𝔪 :=
    integrable_supported_product op (sc.continuousOn.mul su.continuousOn)
      sφ.continuous compact sub
  have second (i j : I) :
      (∫ z, u z * fderiv ℝ (fderiv ℝ (a i j)) z
        (0, chartModelBasis E j) (0, chartModelBasis E i) ∂𝔪) =
      ∫ z, A z i j * fderiv ℝ (fderiv ℝ u) z
        (0, chartModelBasis E i) (0, chartModelBasis E j) * φ z ∂𝔪 :=
    integral_compact_second_order_adjoint (μ := 𝔪) op su (sA i j)
      sφ compact sub (0, chartModelBasis E i) (0, chartModelBasis E j)
  have first (i : I) :
      (∫ z, u z * fderiv ℝ (b i) z (0, chartModelBasis E i) ∂𝔪) =
      -(∫ z, β z i * fderiv ℝ u z (0, chartModelBasis E i) * φ z ∂𝔪) :=
    integral_compact_first_order_adjoint (μ := 𝔪) op su (sB i)
      sφ compact sub (0, chartModelBasis E i)
  have time := integral_compact_first_order_adjoint (μ := 𝔪) op su
    (contDiffOn_const (c := (1 : ℝ))) sφ compact sub (1, 0)
  simp only [one_mul] at time
  have iap i j : Integrable (fun z => A z i j *
      fderiv ℝ (fderiv ℝ u) z (0, chartModelBasis E i)
        (0, chartModelBasis E j) * φ z) 𝔪 :=
    integrable_supported_product op
      ((sA i j).continuousOn.mul
        ((ddu.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const))
      sφ.continuous compact sub
  have ibp i : Integrable (fun z => β z i *
      fderiv ℝ u z (0, chartModelBasis E i) * φ z) 𝔪 :=
    integrable_supported_product op
      ((sB i).continuousOn.mul (du.continuousOn.clm_apply continuousOn_const))
      sφ.continuous compact sub
  have itp : Integrable (fun z => fderiv ℝ u z (1, 0) * φ z) 𝔪 :=
    integrable_supported_product op (du.continuousOn.clm_apply continuousOn_const)
      sφ.continuous compact sub
  have ias := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => ia i j))
  have ibs := integrable_finsetSum Finset.univ (fun i _ => ib i)
  have iaps := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => iap i j))
  have ibps := integrable_finsetSum Finset.univ (fun i _ => ibp i)
  have normalized : (fun z => u z * stationaryPotentialAdjoint A β c φ z) =
      fun z => -(∑ i, ∑ j, u z * fderiv ℝ (fderiv ℝ (a i j)) z
        (0, chartModelBasis E j) (0, chartModelBasis E i)) -
      (∑ i, u z * fderiv ℝ (b i) z (0, chartModelBasis E i)) -
      u z * fderiv ℝ φ z (1, 0) + c z * u z * φ z := by
    funext z
    simp only [stationaryPotentialAdjoint, positiveSourceIshiiEuclideanAdjoint,
      mul_add, mul_sub, mul_neg, Finset.mul_sum, a, b]
    ring
  have expandAdd := integral_add ((ias.neg.sub ibs).sub it) ic
  have expandSub := integral_sub (ias.neg.sub ibs) it
  have expandInner := integral_sub ias.neg ibs
  simp only [Pi.sub_apply, Pi.neg_apply] at expandAdd expandSub expandInner
  rw [normalized, expandAdd, expandSub, expandInner, integral_neg]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ia i j)),
    integral_finsetSum _ (fun j _ => ia _ j),
    integral_finsetSum _ (fun i _ => ib i)]
  simp_rw [second, first, time]
  have zero : (∫ z, (-(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
      (0, chartModelBasis E i) (0, chartModelBasis E j)) +
      (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis E i)) +
      fderiv ℝ u z (1, 0) + c z * u z) * φ z ∂𝔪) = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun z => by
      change (-(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
        (0, chartModelBasis E i) (0, chartModelBasis E j)) +
        (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis E i)) +
        fderiv ℝ u z (1, 0) + c z * u z) * φ z = 0
      by_cases hz : z ∈ Ω
      · rw [equation z hz, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (sub h)), mul_zero]
  simp only [add_mul, neg_mul, Finset.sum_mul] at zero
  have primalAdd := integral_add ((iaps.neg.add ibps).add itp) ic
  have primalTime := integral_add (iaps.neg.add ibps) itp
  have primalInner := integral_add iaps.neg ibps
  simp only [Pi.add_apply, Pi.neg_apply] at primalAdd primalTime
  simp only [Pi.neg_apply] at primalInner
  rw [primalAdd, primalTime, primalInner, integral_neg,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => iap i j))] at zero
  simp_rw [integral_finsetSum _ (fun j _ => iap _ j),
    integral_finsetSum _ (fun i _ => ibp i)] at zero
  simpa only [Finset.sum_neg_distrib, sub_neg_eq_add] using zero

end RicciFlow.VolumeDichotomy.Closing
