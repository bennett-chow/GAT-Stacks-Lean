/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.LocalRegularity

/-! # A local differentiable Hölder class in coordinate directions -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ

def jetDir (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

def HasHolderJet (α : ℝ≥0) (U : Set E) : ℕ → (E → ℝ) → Prop
  | 0, f => LocallyHolderOn α f U
  | k + 1, f => HasHolderJet α U k f ∧ DifferentiableOn ℝ f U ∧
      ∀ v, HasHolderJet α U k (jetDir v f)

variable {α : ℝ≥0} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}

theorem HasHolderJet.prev (h : HasHolderJet α U (k + 1) f) : HasHolderJet α U k f := h.1

theorem HasHolderJet.differentiableOn (h : HasHolderJet α U (k + 1) f) : DifferentiableOn ℝ f U :=
  h.2.1

theorem HasHolderJet.direction (h : HasHolderJet α U (k + 1) f) (v : E) :
    HasHolderJet α U k (jetDir v f) := h.2.2 v

theorem HasHolderJet.holder (h : HasHolderJet α U k f) : LocallyHolderOn α f U := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.prev

theorem HasHolderJet.congr (hU : IsOpen U) (h : HasHolderJet α U k f) (he : EqOn f g U) :
    HasHolderJet α U k g := by
  induction k generalizing f g with
  | zero => exact LocallyHolderOn.congr hU h he
  | succ k ih =>
    refine ⟨ih h.1 he, h.2.1.congr he.symm, fun v => ih (h.2.2 v) ?_⟩
    intro x hx
    exact congrArg (fun p : E →L[ℝ] ℝ => p v) (eqOn_fderiv_of_open hU he hx)

theorem hasHolderJet_const (hU : IsOpen U) (a : ℝ) : HasHolderJet α U k (fun _ => a) := by
  induction k generalizing a with
  | zero => exact locallyHolderOn_const a
  | succ k ih =>
    refine ⟨ih a, differentiableOn_const _, fun v => (ih 0).congr hU ?_⟩
    exact fun x _ => by simp [jetDir]

theorem HasHolderJet.add (hU : IsOpen U) (hf : HasHolderJet α U k f) (hg : HasHolderJet α U k g) :
    HasHolderJet α U k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact LocallyHolderOn.add hf hg
  | succ k ih =>
    refine ⟨ih hf.1 hg.1, hf.2.1.add hg.2.1, fun v =>
      (ih (hf.2.2 v) (hg.2.2 v)).congr hU ?_⟩
    intro x hx
    simp only [jetDir, fderiv_fun_add (hf.2.1.differentiableAt (hU.mem_nhds hx))
      (hg.2.1.differentiableAt (hU.mem_nhds hx)), add_apply]

theorem HasHolderJet.neg (hU : IsOpen U) (hf : HasHolderJet α U k f) :
    HasHolderJet α U k (fun x => -f x) := by
  induction k generalizing f with
  | zero => exact LocallyHolderOn.neg hf
  | succ k ih =>
    refine ⟨ih hf.1, hf.2.1.neg, fun v => (ih (hf.2.2 v)).congr hU ?_⟩
    exact fun x _ => by simp [jetDir, fderiv_fun_neg]

theorem HasHolderJet.sub (hU : IsOpen U) (hf : HasHolderJet α U k f) (hg : HasHolderJet α U k g) :
    HasHolderJet α U k (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hU (hg.neg hU)

theorem HasHolderJet.mul (hU : IsOpen U) (hα : 0 < α) (hf : HasHolderJet α U k f)
    (hg : HasHolderJet α U k g) : HasHolderJet α U k (fun x => f x * g x) := by
  induction k generalizing f g with
  | zero => exact LocallyHolderOn.smul hα hf hg
  | succ k ih =>
    refine ⟨ih hf.1 hg.1, hf.2.1.mul hg.2.1, fun v =>
      ((ih hf.1 (hg.2.2 v)).add hU (ih hg.1 (hf.2.2 v))).congr hU ?_⟩
    intro x hx
    simp only [jetDir, fderiv_fun_mul (hf.2.1.differentiableAt (hU.mem_nhds hx))
      (hg.2.1.differentiableAt (hU.mem_nhds hx)), add_apply,
      smul_apply, smul_eq_mul]

theorem hasHolderJet_sum (hU : IsOpen U) {ι : Type*} [Fintype ι] {F : ι → E → ℝ}
    (h : ∀ i, HasHolderJet α U k (F i)) : HasHolderJet α U k (fun x => ∑ i, F i x) := by
  classical
  have hh (s : Finset ι) : HasHolderJet α U k (fun x => ∑ i ∈ s, F i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasHolderJet_const (k := k) (α := α) hU 0)
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hU ih
  exact hh _

theorem fderiv_eq_basis_sum (f : E → ℝ) (x : E) :
    fderiv ℝ f x = ∑ i, jetDir (b i) f x • EuclideanSpace.proj i := by
  ext v
  conv_lhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [jetDir, sum_apply, EuclideanSpace.basisFun_repr, mul_comm]

theorem HasHolderJet.holder_fderiv (hα : 0 < α) (h : HasHolderJet α U (k + 1) f) :
    LocallyHolderOn α (fderiv ℝ f) U := by
  have H := locallyHolderOn_sum fun i : Fin n =>
    ((h.direction (b i)).holder).smul hα (locallyHolderOn_const (EuclideanSpace.proj (𝕜 := ℝ) i))
  simpa only [← fderiv_eq_basis_sum] using H

theorem HasHolderJet.contDiffOn (hU : IsOpen U) (hα : 0 < α) (h : HasHolderJet α U k f) :
    ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr (h.holder.continuousOn hα)
  | succ k ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    refine ⟨h.differentiableOn, by simp, ?_⟩
    have H : ContDiffOn ℝ k (fun x => ∑ i, jetDir (b i) f x • EuclideanSpace.proj i) U :=
      ContDiffOn.sum fun i _ => (ih (h.direction (b i))).smul
        (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i))
    exact H.congr fun x _ => fderiv_eq_basis_sum f x

theorem hasHolderJet_one_of_contDiffOn (hU : IsOpen U) (hα : α ≤ 1) (hf : ContDiffOn ℝ 1 f U)
    (hD : LocallyHolderOn α (fderiv ℝ f) U) : HasHolderJet α U 1 f :=
  ⟨locallyHolderOn_of_contDiffOn_one hU hf hα, hf.differentiableOn one_ne_zero,
    fun v => hD.clm (ContinuousLinearMap.apply ℝ ℝ v)⟩

end DifferentialGeometry.HarmonicRadius
