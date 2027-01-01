/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeAffine
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeClassical
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Smooth representatives of all-order product weak jets -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin (n + 1))
local notation "P" => ℝ × E

private def splitCoordinates : X ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, WithLp.toLp 2 (fun i => x i.succ))
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2)
      left_inv := by
        intro x
        ext i
        cases i using Fin.cases <;> rfl
      right_inv := by
        intro p
        ext i <;> rfl
      map_add' := by
        intro x y
        ext i <;> rfl
      map_smul' := by
        intro a x
        ext i <;> rfl }

private theorem splitCoordinates_measurePreserving :
    MeasurePreserving (splitCoordinates (n := n)) volume
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (n + 1))))
  have heq : (Prod.map id (WithLp.toLp 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ∘ WithLp.ofLp) =
      splitCoordinates (n := n) := by
    funext x
    apply Prod.ext
    · rfl
    · ext i
      change x (Fin.succAbove 0 i) = x i.succ
      simp
  rwa [heq] at h

private theorem splitCoordinates_single (i : Fin (n + 1)) :
    splitCoordinates (EuclideanSpace.single i 1) =
      jetDirection (Fin.cases none some i) := by
  cases i using Fin.cases with
  | zero => ext i <;> simp [splitCoordinates, jetDirection]
  | succ i => ext j <;> simp [splitCoordinates, jetDirection]

private theorem splitCoordinates_restrict_measurePreserving (I : Set ℝ) (O : Set E) :
    MeasurePreserving (splitCoordinates (n := n))
      (volume.restrict (splitCoordinates ⁻¹' (I ×ˢ O)))
      ((volume.restrict I).prod (volume.restrict O)) := by
  have h := splitCoordinates_measurePreserving.restrict_preimage_emb
    (splitCoordinates (n := n)).toHomeomorph.isClosedEmbedding.measurableEmbedding (I ×ˢ O)
  rwa [← Measure.prod_restrict] at h

private theorem productCylinder_measure (c d : ℝ) (O : Set E) :
    (volume.restrict (Icc c d)).prod (volume.restrict O) =
      (volume.prod (volume : Measure E)).restrict (Ioo c d ×ˢ O) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]

private theorem weakPartial_splitCoordinates {c d : ℝ} {O : Set E}
    {U V : P → ℝ} (i : Fin (n + 1))
    (h : HasProductWeakDerivative ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) V U (Fin.cases none some i)) :
    _root_.DeGiorgi.HasWeakPartialDeriv i (fun x => V (splitCoordinates x))
      (fun x => U (splitCoordinates x)) (splitCoordinates ⁻¹' (Ioo c d ×ˢ O)) := by
  apply weak_deriv_comp_affineEquiv (splitCoordinates (n := n)).toContinuousAffineEquiv
    (μ := volume) (ν := (volume : Measure ℝ).prod (volume : Measure E))
    (EuclideanSpace.single i 1)
  intro φ hφ hφc hφs
  have hlinear : (splitCoordinates (n := n)).toContinuousAffineEquiv.toAffineEquiv.linear
      (EuclideanSpace.single i 1) = splitCoordinates (EuclideanSpace.single i 1) := rfl
  rw [hlinear, splitCoordinates_single, ← productCylinder_measure]
  exact (h φ (hφ.of_le (by simp)) hφc hφs).2.2

private theorem memWkp_of_productWeakJet {c d : ℝ} {O : Set E}
    (hO : IsOpen O) {m : ℕ} {u : P → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2
      ((volume.restrict (Icc c d)).prod (volume.restrict O))}
    (hJ : HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) u J) :
    MemWkp m 2 (fun x => u (splitCoordinates x))
      (splitCoordinates ⁻¹' (Ioo c d ×ˢ O)) := by
  let e := splitCoordinates (n := n)
  have hΩ : IsOpen (e ⁻¹' (Ioo c d ×ˢ O)) := (isOpen_Ioo.prod hO).preimage e.continuous
  have hν : MeasurePreserving e (volume.restrict (e ⁻¹' (Ioo c d ×ˢ O)))
      ((volume.restrict (Icc c d)).prod (volume.restrict O)) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using
      splitCoordinates_restrict_measurePreserving (n := n) (Ioo c d) O
  have hmem (w) : MemLp (fun x => J w (e x)) 2
      (volume.restrict (e ⁻¹' (Ioo c d ×ˢ O))) := (Lp.memLp (J w)).comp_measurePreserving hν
  have hnode : ∀ r w, w.length + r ≤ m →
      MemWkp r 2 (fun x => J w (e x)) (e ⁻¹' (Ioo c d ×ˢ O)) := by
    intro r
    induction r with
    | zero => intro w hw; exact hmem w
    | succ r ih =>
      intro w hw
      apply memWkp_succ_of_hasWeakPartialDeriv (by norm_num) hΩ (hmem w)
        (g := fun i x => J (Fin.cases none some i :: w) (e x))
      · intro i
        apply ih
        simp only [List.length_cons]
        omega
      · intro i
        exact weakPartial_splitCoordinates i (hJ.2 w (by omega) (Fin.cases none some i))
  exact (MemWkp_congr_ae (by norm_num) hΩ (hν.quasiMeasurePreserving.ae hJ.1)).mp
    (hnode m [] (by simp))

private theorem representative_of_productWeakJets {c d : ℝ} {O : Set E}
    (hO : IsOpen O) {u : P → ℝ}
    (h : ∀ m : ℕ, ∃ J : List (JetDirection n) → Lp ℝ 2
      ((volume.restrict (Icc c d)).prod (volume.restrict O)),
      HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
        (Ioo c d ×ˢ O) u J) :
    ∃ v : P → ℝ, ContDiffOn ℝ ∞ v (Ioo c d ×ˢ O) ∧
      u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] v := by
  let e := splitCoordinates (n := n)
  have hΩ : IsOpen (e ⁻¹' (Ioo c d ×ˢ O)) := (isOpen_Ioo.prod hO).preimage e.continuous
  have hν : MeasurePreserving e (volume.restrict (e ⁻¹' (Ioo c d ×ˢ O)))
      ((volume.restrict (Icc c d)).prod (volume.restrict O)) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using
      splitCoordinates_restrict_measurePreserving (n := n) (Ioo c d) O
  have hsob (m : ℕ) : MemWkp m 2 (fun x => u (e x)) (e ⁻¹' (Ioo c d ×ˢ O)) := by
    obtain ⟨J, hJ⟩ := h m
    exact memWkp_of_productWeakJet hO hJ
  obtain ⟨v, hv, huv⟩ := EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two
    hΩ hsob
  refine ⟨fun p => v (e.symm p), ?_, ?_⟩
  · exact hv.comp e.symm.contDiff.contDiffOn (fun p hp => by
      change e (e.symm p) ∈ Ioo c d ×ˢ O
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp)
  · have hνsymm := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv hν
    filter_upwards [hνsymm.quasiMeasurePreserving.ae huv] with p hp
    change u (e (e.symm p)) = v (e.symm p) at hp
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp

private theorem smooth_coefficientJet {Ω : Set P} (hΩ : IsOpen Ω) {f : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (w : List (JetDirection n)) :
    ContDiffOn ℝ ∞ (coefficientJet f w) Ω := by
  induction w with
  | nil => exact hf
  | cons d w ih =>
      exact (ih.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem productDerivative_identification {c d : ℝ} {O : Set E}
    (hO : IsOpen O) {u f : P → ℝ}
    (v : Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (hf : ContDiffOn ℝ ∞ f (Ioo c d ×ˢ O))
    (he : u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] f)
    (j : JetDirection n)
    (hv : HasProductWeakDerivative ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) v u j) :
    v =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
      fun p => fderiv ℝ f p (jetDirection j) := by
  have hloc : LocallyIntegrableOn (fun p => v p) (Ioo c d ×ˢ O)
      (volume.prod (volume : Measure E)) := by
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    rw [← productCylinder_measure]
    exact (Lp.memLp v).locallyIntegrable (by norm_num)
  have hh := ae_eq_fderiv_of_weak_deriv_of_contDiffOn
    (μ := volume.prod (volume : Measure E))
    (isOpen_Ioo.prod hO) (jetDirection j) (hf.of_le (by simp)) hloc
    (fun φ hφ hc hs => by
      rw [← productCylinder_measure]
      exact (integral_congr_ae (he.symm.mul EventuallyEq.rfl)).trans
        (hv φ (hφ.of_le (by simp)) hc hs).2.2)
  rwa [← productCylinder_measure] at hh

private theorem productJet_identification {m : ℕ} {c d : ℝ} {O : Set E}
    (hO : IsOpen O) {u f : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo c d ×ˢ O))
    (he : u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] f)
    (J : List (JetDirection n) → Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (hJ : HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) u J)
    (w : List (JetDirection n)) (hw : w.length ≤ m) :
    J w =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] coefficientJet f w := by
  induction w with
  | nil => exact hJ.1.trans he
  | cons j w ih =>
      have hl : w.length < m := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
      exact productDerivative_identification hO (J (j :: w))
        (smooth_coefficientJet (isOpen_Ioo.prod hO) hf w)
        (ih (Nat.le_of_lt hl)) j (hJ.2 w hl j)

/-- All finite product weak jets give one smooth representative on the original open
cylinder, uniquely among continuous representatives. Every competing finite jet family
agrees almost everywhere with its classical derivative words. No compactness, positive
spatial dimension or inter-family coherence is assumed. -/
theorem exists_smoothRepresentative_of_productWeakJets (c d : ℝ) (O : Set E)
    (hO : IsOpen O) (u : P → ℝ)
    (h : ∀ m : ℕ, ∃ J : List (JetDirection n) → Lp ℝ 2
      ((volume.restrict (Icc c d)).prod (volume.restrict O)),
      HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
        (Ioo c d ×ˢ O) u J) :
    ∃ v : P → ℝ, ContDiffOn ℝ ∞ v (Ioo c d ×ˢ O) ∧
      u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] v ∧
      (∀ z : P → ℝ, ContinuousOn z (Ioo c d ×ˢ O) →
        z =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] u →
        EqOn z v (Ioo c d ×ˢ O)) ∧
      (∀ (m : ℕ) (J : List (JetDirection n) → Lp ℝ 2
          ((volume.restrict (Icc c d)).prod (volume.restrict O))),
        HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
          (Ioo c d ×ˢ O) u J →
        ∀ w, w.length ≤ m →
          J w =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] coefficientJet v w) := by
  obtain ⟨v, hv, huv⟩ := representative_of_productWeakJets hO h
  refine ⟨v, hv, huv, ?_, ?_⟩
  · intro z hz hzu
    have hzv := hzu.trans huv
    rw [productCylinder_measure] at hzv
    exact Measure.eqOn_open_of_ae_eq hzv (isOpen_Ioo.prod hO) hz hv.continuousOn
  · intro m J hJ w hw
    exact productJet_identification hO hv huv J hJ w hw

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
