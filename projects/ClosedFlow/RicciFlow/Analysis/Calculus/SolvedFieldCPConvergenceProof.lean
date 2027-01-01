/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.SolvedFieldCPConvergence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Separation.Regular

/-! # Proof of `SolvedFieldCPConvergenceStatement`

Generic finite-dimensional linear algebra and `C^∞` convergence.

* `posDefForms V` is the set of positive definite continuous bilinear forms on `V`; it is open
  (`isOpen_posDefForms`) and every member is the flat map of a continuous linear equivalence
  `V ≃L[ℝ] V →L[ℝ] ℝ` (`exists_equiv_of_mem_posDefForms`).
* `formOf h q` and `covecOf h q` rebuild the bilinear (linear) form of `h` at `q` from its
  values on the finite basis `Module.finBasis ℝ V`; they inherit smoothness and `C^∞`
  convergence from `h` (`contDiffOn_formEntries`, `cInf_formEntries`).
* `solvedField_core` proves the statement when the smoothness and the equation hold for every
  `k`; `solvedFieldCPConvergence` reduces to it by shifting the sequence.

The solution is `X_k = -(G_k)^{-1} β_k` on a neighbourhood `U₀` of `L` with compact closure,
on which `G_k` is eventually positive definite; `C^∞` convergence of `G_k^{-1}` follows from
composition with the smooth inversion on the open set `posDefForms V`, and the bilinear
estimate `MapCPConvergenceOn.bilinear` gives `X_k → 0` in `C^p` on `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open DifferentialGeometry.CheegerGromovCompactness

namespace RicciFlow.Analysis.Calculus

universe uV

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- Positive definite continuous bilinear forms on `V`. -/
def posDefForms : Set (V →L[ℝ] V →L[ℝ] ℝ) := {A | ∀ v : V, v ≠ 0 → 0 < A v v}

/-- A positive definite form on a finite-dimensional space is coercive. -/
theorem exists_coercive_of_mem_posDefForms {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hA : A ∈ posDefForms V) : ∃ m : ℝ, 0 < m ∧ ∀ v : V, m * ‖v‖ ^ 2 ≤ A v v := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
  have hcpt : IsCompact (sphere (0 : V) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : ContinuousOn (fun v : V => A v v) (sphere 0 1) :=
    (by fun_prop : Continuous fun v : V => A v v).continuousOn
  obtain ⟨u, hu, hmin⟩ := hcpt.exists_isMinOn hne hcont
  refine ⟨A u u, hA u (ne_of_mem_sphere hu one_ne_zero), fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hle : A u u ≤ A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := isMinOn_iff.mp hmin _ hw
  have hkey : A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 = A v v := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    field_simp
  calc A u u * ‖v‖ ^ 2 ≤ A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = A v v := hkey

/-- Positive definite forms form an open set. -/
theorem isOpen_posDefForms : IsOpen (posDefForms V) := by
  rw [Metric.isOpen_iff]
  intro A hA
  obtain ⟨m, hm, hmA⟩ := exists_coercive_of_mem_posDefForms hA
  refine ⟨m, hm, fun A' hA' v hv => ?_⟩
  have hd : ‖A' - A‖ < m := by rwa [mem_ball, dist_eq_norm] at hA'
  have hb := (A' - A).le_opNorm₂ v v
  have habs : -(‖A' - A‖ * ‖v‖ * ‖v‖) ≤ (A' - A) v v := by
    have := neg_abs_le ((A' - A) v v)
    rw [← Real.norm_eq_abs] at this
    linarith
  have hsub : (A' - A) v v = A' v v - A v v := by simp
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have hmv := hmA v
  nlinarith [mul_pos (sub_pos.mpr hd) hv2]

/-- A positive definite form is the flat map of a continuous linear equivalence. -/
theorem exists_equiv_of_mem_posDefForms {A : V →L[ℝ] V →L[ℝ] ℝ} (hA : A ∈ posDefForms V) :
    ∃ e : V ≃L[ℝ] (V →L[ℝ] ℝ), (e : V →L[ℝ] V →L[ℝ] ℝ) = A := by
  have hinj : Function.Injective (A : V →ₗ[ℝ] V →L[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h := hA v hne
    have h0 : A v = 0 := hv
    rw [h0] at h
    simp at h
  have hrank : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ))]
    exact Subspace.dual_finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  refine ⟨(LinearEquiv.ofBijective (A : V →ₗ[ℝ] V →L[ℝ] ℝ)
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v w
  rfl

/-- Inversion is smooth on the positive definite forms. -/
theorem contDiffOn_inverse_posDefForms :
    ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse :
      (V →L[ℝ] V →L[ℝ] ℝ) → (V →L[ℝ] ℝ) →L[ℝ] V) (posDefForms V) := by
  intro A hA
  obtain ⟨e, rfl⟩ := exists_equiv_of_mem_posDefForms hA
  exact (contDiffAt_map_inverse e).contDiffWithinAt

/-- The linear combination `a ↦ ∑ i, a i • w i`. -/
def finComb {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → Y) : (ι → ℝ) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ∑ i, a i • w i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }

theorem finComb_apply {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → Y) (a : ι → ℝ) : finComb w a = ∑ i, a i • w i := rfl

/-- The coordinate functionals of `Module.finBasis ℝ V`. -/
def coordCLM (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i)

theorem coordCLM_apply (i : Fin (Module.finrank ℝ V)) (u : V) :
    coordCLM i u = (Module.finBasis ℝ V).repr u i := by
  simp [coordCLM]

/-- A continuous linear form is determined by its values on the basis. -/
theorem sum_basis_linear (ℓ : V →L[ℝ] ℝ) (u : V) :
    ∑ i, ℓ (Module.finBasis ℝ V i) * coordCLM i u = ℓ u := by
  calc ∑ i, ℓ (Module.finBasis ℝ V i) * coordCLM i u
      = ℓ (∑ i, (Module.finBasis ℝ V).repr u i • Module.finBasis ℝ V i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, coordCLM_apply, mul_comm]
    _ = ℓ u := by rw [(Module.finBasis ℝ V).sum_repr]

/-- A continuous bilinear form is determined by its values on the basis. -/
theorem sum_basis_bilinear (A : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    ∑ ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V),
      A (Module.finBasis ℝ V ij.1) (Module.finBasis ℝ V ij.2) *
        (coordCLM ij.1 u * coordCLM ij.2 v) = A u v := by
  set e := Module.finBasis ℝ V
  calc ∑ ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V),
      A (e ij.1) (e ij.2) * (coordCLM ij.1 u * coordCLM ij.2 v)
      = ∑ i, ∑ j, e.repr u i * (e.repr v j * A (e i) (e j)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [coordCLM_apply, e]
        ring
    _ = A (∑ i, e.repr u i • e i) (∑ j, e.repr v j • e j) := by
        simp only [map_sum, map_smul, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = A u v := by rw [e.sum_repr, e.sum_repr]

/-- The product of two coordinate functionals, as a bilinear form. -/
def basisForm (i j : Fin (Module.finrank ℝ V)) : V →L[ℝ] V →L[ℝ] ℝ :=
  (coordCLM i).smulRight (coordCLM j)

/-- The values of `h` at `q` on pairs of basis vectors. -/
def formEntries (h : ℝ × V × V × V → ℝ) (q : ℝ × V) :
    Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) → ℝ :=
  fun ij => h (q.1, q.2, Module.finBasis ℝ V ij.1, Module.finBasis ℝ V ij.2)

/-- The bilinear form at `q` rebuilt from the basis values of `h`. -/
def formOf (h : ℝ × V × V × V → ℝ) (q : ℝ × V) : V →L[ℝ] V →L[ℝ] ℝ :=
  finComb (fun ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) =>
    basisForm ij.1 ij.2) (formEntries h q)

/-- The values of `h` at `q` on basis vectors. -/
def covecEntries (h : ℝ × V × V → ℝ) (q : ℝ × V) : Fin (Module.finrank ℝ V) → ℝ :=
  fun i => h (q.1, q.2, Module.finBasis ℝ V i)

/-- The linear form at `q` rebuilt from the basis values of `h`. -/
def covecOf (h : ℝ × V × V → ℝ) (q : ℝ × V) : V →L[ℝ] ℝ :=
  finComb coordCLM (covecEntries h q)

theorem formOf_apply (h : ℝ × V × V × V → ℝ) (q : ℝ × V) (u v : V) :
    formOf h q u v = ∑ ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V),
      h (q.1, q.2, Module.finBasis ℝ V ij.1, Module.finBasis ℝ V ij.2) *
        (coordCLM ij.1 u * coordCLM ij.2 v) := by
  simp only [formOf, finComb_apply, _root_.sum_apply,
    _root_.smul_apply, basisForm, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, formEntries]

theorem formOf_eq {h : ℝ × V × V × V → ℝ} {q : ℝ × V}
    (hrep : ∃ A : V →L[ℝ] V →L[ℝ] ℝ, ∀ u v, h (q.1, q.2, u, v) = A u v) (u v : V) :
    formOf h q u v = h (q.1, q.2, u, v) := by
  obtain ⟨A, hA⟩ := hrep
  rw [formOf_apply]
  simp only [hA]
  exact sum_basis_bilinear A u v

theorem covecOf_eq {h : ℝ × V × V → ℝ} {q : ℝ × V}
    (hrep : ∃ ℓ : V →L[ℝ] ℝ, ∀ u, h (q.1, q.2, u) = ℓ u) (u : V) :
    covecOf h q u = h (q.1, q.2, u) := by
  obtain ⟨ℓ, hℓ⟩ := hrep
  simp only [covecOf, finComb_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, covecEntries, hℓ]
  exact sum_basis_linear ℓ u

theorem covecOf_zero : covecOf (V := V) (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext q
  ext u
  simp [covecOf, finComb_apply, covecEntries]

theorem contDiffOn_formEntries {O : Set (ℝ × V)} {h : ℝ × V × V × V → ℝ}
    (hh : ContDiffOn ℝ ∞ h {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O}) :
    ContDiffOn ℝ ∞ (formEntries h) O := by
  refine contDiffOn_pi.mpr fun ij => ?_
  have hf : ContDiff ℝ ∞ (fun q : ℝ × V =>
      (q.1, q.2, Module.finBasis ℝ V ij.1, Module.finBasis ℝ V ij.2)) := by fun_prop
  exact hh.comp hf.contDiffOn (fun q hq => by simpa using hq)

theorem contDiffOn_covecEntries {O : Set (ℝ × V)} {h : ℝ × V × V → ℝ}
    (hh : ContDiffOn ℝ ∞ h {x : ℝ × V × V | (x.1, x.2.1) ∈ O}) :
    ContDiffOn ℝ ∞ (covecEntries h) O := by
  refine contDiffOn_pi.mpr fun i => ?_
  have hf : ContDiff ℝ ∞ (fun q : ℝ × V => (q.1, q.2, Module.finBasis ℝ V i)) := by fun_prop
  exact hh.comp hf.contDiffOn (fun q hq => by simpa using hq)

theorem cInf_formEntries {O : Set (ℝ × V)} (hO : IsOpen O)
    {g : ℕ → ℝ × V × V × V → ℝ} {gInf : ℝ × V × V × V → ℝ}
    (hg : MapCInfConvergenceOnCompacts {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} g gInf)
    (hgc : ∀ k, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O})
    (hgi : ContDiffOn ℝ ∞ gInf {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O}) :
    MapCInfConvergenceOnCompacts O (fun k => formEntries (g k)) (formEntries gInf) := by
  have hS : IsOpen {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} :=
    hO.preimage (by fun_prop)
  refine mapCInfConvergence_pi hO (fun ij => ?_) (fun ij k => ?_) (fun ij => ?_)
  · have hf : ContDiff ℝ ∞ (fun q : ℝ × V =>
        (q.1, q.2, Module.finBasis ℝ V ij.1, Module.finBasis ℝ V ij.2)) := by fun_prop
    exact hg.precomp hO hS hf.contDiffOn (fun q hq => by simpa using hq) hgc hgi
  · exact contDiffOn_pi.mp (contDiffOn_formEntries (hgc k)) ij
  · exact contDiffOn_pi.mp (contDiffOn_formEntries hgi) ij

theorem cInf_covecEntries {O : Set (ℝ × V)} (hO : IsOpen O)
    {g : ℕ → ℝ × V × V → ℝ} {gInf : ℝ × V × V → ℝ}
    (hg : MapCInfConvergenceOnCompacts {x : ℝ × V × V | (x.1, x.2.1) ∈ O} g gInf)
    (hgc : ∀ k, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V | (x.1, x.2.1) ∈ O})
    (hgi : ContDiffOn ℝ ∞ gInf {x : ℝ × V × V | (x.1, x.2.1) ∈ O}) :
    MapCInfConvergenceOnCompacts O (fun k => covecEntries (g k)) (covecEntries gInf) := by
  have hS : IsOpen {x : ℝ × V × V | (x.1, x.2.1) ∈ O} :=
    hO.preimage (by fun_prop)
  refine mapCInfConvergence_pi hO (fun i => ?_) (fun i k => ?_) (fun i => ?_)
  · have hf : ContDiff ℝ ∞ (fun q : ℝ × V => (q.1, q.2, Module.finBasis ℝ V i)) := by
      fun_prop
    exact hg.precomp hO hS hf.contDiffOn (fun q hq => by simpa using hq) hgc hgi
  · exact contDiffOn_pi.mp (contDiffOn_covecEntries (hgc k)) i
  · exact contDiffOn_pi.mp (contDiffOn_covecEntries hgi) i

/-- The basis-combination map for bilinear forms. -/
abbrev formComb : (Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) → ℝ) →L[ℝ]
    (V →L[ℝ] V →L[ℝ] ℝ) :=
  finComb (fun ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) =>
    basisForm ij.1 ij.2)

theorem contDiffOn_formOf {O : Set (ℝ × V)} {h : ℝ × V × V × V → ℝ}
    (hh : ContDiffOn ℝ ∞ h {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O}) :
    ContDiffOn ℝ ∞ (formOf h) O :=
  (formComb (V := V)).contDiff.comp_contDiffOn (contDiffOn_formEntries hh)

theorem contDiffOn_covecOf {O : Set (ℝ × V)} {h : ℝ × V × V → ℝ}
    (hh : ContDiffOn ℝ ∞ h {x : ℝ × V × V | (x.1, x.2.1) ∈ O}) :
    ContDiffOn ℝ ∞ (covecOf h) O :=
  (finComb (coordCLM (V := V))).contDiff.comp_contDiffOn (contDiffOn_covecEntries hh)

theorem cInf_formOf {O : Set (ℝ × V)} (hO : IsOpen O)
    {g : ℕ → ℝ × V × V × V → ℝ} {gInf : ℝ × V × V × V → ℝ}
    (hg : MapCInfConvergenceOnCompacts {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} g gInf)
    (hgc : ∀ k, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O})
    (hgi : ContDiffOn ℝ ∞ gInf {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O}) :
    MapCInfConvergenceOnCompacts O (fun k => formOf (g k)) (formOf gInf) :=
  mapCInfConvergence_clm hO (formComb (V := V)) (cInf_formEntries hO hg hgc hgi)
    (fun k => contDiffOn_formEntries (hgc k)) (contDiffOn_formEntries hgi)

theorem cInf_covecOf {O : Set (ℝ × V)} (hO : IsOpen O)
    {g : ℕ → ℝ × V × V → ℝ} {gInf : ℝ × V × V → ℝ}
    (hg : MapCInfConvergenceOnCompacts {x : ℝ × V × V | (x.1, x.2.1) ∈ O} g gInf)
    (hgc : ∀ k, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V | (x.1, x.2.1) ∈ O})
    (hgi : ContDiffOn ℝ ∞ gInf {x : ℝ × V × V | (x.1, x.2.1) ∈ O}) :
    MapCInfConvergenceOnCompacts O (fun k => covecOf (g k)) (covecOf gInf) :=
  mapCInfConvergence_clm hO (finComb (coordCLM (V := V))) (cInf_covecEntries hO hg hgc hgi)
    (fun k => contDiffOn_covecEntries (hgc k)) (contDiffOn_covecEntries hgi)

omit [FiniteDimensional ℝ V] in
theorem contDiffAt_of_contDiffOn_of_subset {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ × V → Y} {U L : Set (ℝ × V)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hLU : L ⊆ U) (p : ℕ) : ∀ x ∈ L, ContDiffAt ℝ p f x :=
  fun x hx => (hf.contDiffAt (hU.mem_nhds (hLU hx))).of_le (by exact_mod_cast le_top)

end Forms

section Core

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The statement when smoothness and the equation hold for every `k`. -/
theorem solvedField_core (O : Set (ℝ × V)) (g : ℕ → ℝ × V × V × V → ℝ)
    (gInf : ℝ × V × V × V → ℝ) (b : ℕ → ℝ × V × V → ℝ) (X : ℕ → ℝ × V → V)
    (hO : IsOpen O)
    (hgA : ∀ k (q : ℝ × V), ∃ A : V →L[ℝ] V →L[ℝ] ℝ, ∀ u v, g k (q.1, q.2, u, v) = A u v)
    (hbA : ∀ k (q : ℝ × V), ∃ ℓ : V →L[ℝ] ℝ, ∀ u, b k (q.1, q.2, u) = ℓ u)
    (hg : MapCInfConvergenceOnCompacts {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} g gInf)
    (hb : MapCInfConvergenceOnCompacts {x : ℝ × V × V | (x.1, x.2.1) ∈ O} b (fun _ => 0))
    (hgInf : ContDiffOn ℝ ∞ gInf {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O})
    (hpos : ∀ q ∈ O, ∀ v : V, v ≠ 0 → 0 < gInf (q.1, q.2, v, v))
    (hk : ∀ k, ContDiffOn ℝ ∞ (g k) {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} ∧
      ContDiffOn ℝ ∞ (b k) {x : ℝ × V × V | (x.1, x.2.1) ∈ O} ∧
      ∀ q ∈ O, (∀ v : V, v ≠ 0 → 0 < g k (q.1, q.2, v, v)) →
        ∀ u, g k (q.1, q.2, X k q, u) = -b k (q.1, q.2, u))
    (L : Set (ℝ × V)) (hLO : L ⊆ O) (hL : IsCompact L) (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ W : Set (ℝ × V), IsOpen W ∧ L ⊆ W ∧ ContDiffOn ℝ ∞ (X k) W ∧
      (∀ q ∈ W, ∀ v : V, v ≠ 0 → 0 < g k (q.1, q.2, v, v)) ∧
      ∀ q ∈ L, ∀ r : ℕ, r ≤ p → ‖iteratedFDeriv ℝ r (X k) q‖ ≤ ε := by
  have hb0 : ContDiffOn ℝ ∞ (fun _ : ℝ × V × V => (0 : ℝ))
      {x : ℝ × V × V | (x.1, x.2.1) ∈ O} := contDiffOn_const
  -- the coefficient forms
  have hFc : ∀ k, ContDiffOn ℝ ∞ (formOf (g k)) O := fun k => contDiffOn_formOf (hk k).1
  have hFinfc : ContDiffOn ℝ ∞ (formOf gInf) O := contDiffOn_formOf hgInf
  have hβc : ∀ k, ContDiffOn ℝ ∞ (covecOf (b k)) O := fun k => contDiffOn_covecOf (hk k).2.1
  have hβinfc : ContDiffOn ℝ ∞ (covecOf (V := V) (fun _ => 0)) O := contDiffOn_covecOf hb0
  have hFconv : MapCInfConvergenceOnCompacts O (fun k => formOf (g k)) (formOf gInf) :=
    cInf_formOf hO hg (fun k => (hk k).1) hgInf
  have hβconv : MapCInfConvergenceOnCompacts O (fun k => covecOf (b k))
      (covecOf (fun _ => 0)) :=
    cInf_covecOf hO hb (fun k => (hk k).2.1) hb0
  have hFeq : ∀ k q u v, formOf (g k) q u v = g k (q.1, q.2, u, v) := fun k q u v =>
    formOf_eq (hgA k q) u v
  have hβeq : ∀ k q u, covecOf (b k) q u = b k (q.1, q.2, u) := fun k q u =>
    covecOf_eq (hbA k q) u
  have hFinfeq : ∀ q ∈ O, ∀ u v, formOf gInf q u v = gInf (q.1, q.2, u, v) := by
    intro q hq u v
    have h1 : Tendsto (fun k => g k (q.1, q.2, u, v)) atTop (𝓝 (gInf (q.1, q.2, u, v))) :=
      tendsto_of_cInf hg (show (q.1, q.2, u, v) ∈ {x : ℝ × V × V × V | (x.1, x.2.1) ∈ O} by
        simpa using hq)
    have h2 : Tendsto (fun k => formOf (g k) q) atTop (𝓝 (formOf gInf q)) :=
      tendsto_of_cInf hFconv hq
    have hcont : Continuous fun A : V →L[ℝ] V →L[ℝ] ℝ => A u v := by fun_prop
    have h3 := (hcont.tendsto _).comp h2
    simp only [Function.comp_def, hFeq] at h3
    exact tendsto_nhds_unique h3 h1
  have hFinfpos : ∀ q ∈ O, formOf gInf q ∈ posDefForms V := by
    intro q hq v hv
    rw [hFinfeq q hq]
    exact hpos q hq v hv
  -- a neighbourhood of `L` with compact closure
  obtain ⟨U₀, hU₀, hLU₀, hclU₀, hcpt⟩ := exists_open_between_and_isCompact_closure hL hO hLO
  have hU₀O : U₀ ⊆ O := subset_closure.trans hclU₀
  have hmaps : ∀ᶠ k in atTop, MapsTo (formOf (g k)) (closure U₀) (posDefForms V) :=
    hFconv.eventually_mapsTo hcpt hclU₀ (hFinfc.continuousOn.mono hclU₀) isOpen_posDefForms
      (fun q hq => hFinfpos q (hclU₀ hq))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmaps
  have hNU : ∀ k, N ≤ k → ∀ q ∈ U₀, formOf (g k) q ∈ posDefForms V := fun k hk q hq =>
    hN k hk (subset_closure hq)
  have hFconv' : MapCInfConvergenceOnCompacts U₀ (fun k => formOf (g (k + N)))
      (formOf gInf) := fun K hK hKU =>
    hFconv.comp_tendsto_atTop (tendsto_add_atTop_nat N) K hK (hKU.trans hU₀O)
  have hβconv' : MapCInfConvergenceOnCompacts O (fun k => covecOf (b (k + N)))
      (covecOf (fun _ => 0)) :=
    hβconv.comp_tendsto_atTop (tendsto_add_atTop_nat N)
  -- the inverses
  have hMconv : MapCInfConvergenceOnCompacts U₀
      (fun k q => ContinuousLinearMap.inverse (formOf (g (k + N)) q))
      (fun q => ContinuousLinearMap.inverse (formOf gInf q)) :=
    hFconv'.comp hU₀ isOpen_posDefForms (mapCInfConvergence_const _)
      (fun k => (hFc _).mono hU₀O) (hFinfc.mono hU₀O) (fun _ => contDiffOn_inverse_posDefForms)
      contDiffOn_inverse_posDefForms (fun q hq => hFinfpos q (hU₀O hq))
      (fun k q hq => hNU (k + N) (by omega) q hq)
  have hMc : ∀ k, ContDiffOn ℝ ∞
      (fun q => ContinuousLinearMap.inverse (formOf (g (k + N)) q)) U₀ := fun k =>
    contDiffOn_inverse_posDefForms.comp ((hFc _).mono hU₀O)
      (fun q hq => hNU (k + N) (by omega) q hq)
  have hMinfc : ContDiffOn ℝ ∞ (fun q => ContinuousLinearMap.inverse (formOf gInf q)) U₀ :=
    contDiffOn_inverse_posDefForms.comp (hFinfc.mono hU₀O) (fun q hq => hFinfpos q (hU₀O hq))
  let Bap : ((V →L[ℝ] ℝ) →L[ℝ] V) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] V :=
    -ContinuousLinearMap.id ℝ ((V →L[ℝ] ℝ) →L[ℝ] V)
  have hY := MapCPConvergenceOn.bilinear Bap hL (hMconv L hL hLU₀ p) (hβconv' L hL hLO p)
    (contDiffAt_of_contDiffOn_of_subset hU₀ hMinfc hLU₀ p)
    (contDiffAt_of_contDiffOn_of_subset hO hβinfc hLO p)
    (Eventually.of_forall fun k => contDiffAt_of_contDiffOn_of_subset hU₀ (hMc k) hLU₀ p)
    (Eventually.of_forall fun k => contDiffAt_of_contDiffOn_of_subset hO (hβc (k + N)) hLO p)
  obtain ⟨k0, hk0⟩ := hY ε hε
  refine eventually_atTop.mpr ⟨k0 + N, fun k hkk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + N := ⟨k - N, by omega⟩
  have hposU : ∀ q ∈ U₀, ∀ v : V, v ≠ 0 → 0 < g (j + N) (q.1, q.2, v, v) := by
    intro q hq v hv
    rw [← hFeq]
    exact hNU (j + N) (by omega) q hq v hv
  have heqOn : EqOn (X (j + N)) (fun q => Bap (ContinuousLinearMap.inverse
      (formOf (g (j + N)) q)) (covecOf (b (j + N)) q)) U₀ := by
    intro q hq
    have heq := (hk (j + N)).2.2 q (hU₀O hq) (hposU q hq)
    obtain ⟨e, he⟩ := exists_equiv_of_mem_posDefForms (hNU (j + N) (by omega) q hq)
    have hFX : e (X (j + N) q) = -covecOf (b (j + N)) q := by
      ext u
      have h1 : e (X (j + N) q) u = formOf (g (j + N)) q (X (j + N) q) u := by rw [← he]; rfl
      rw [h1, hFeq, heq, _root_.neg_apply, hβeq]
    have hinv : ContinuousLinearMap.inverse (formOf (g (j + N)) q) =
        (e.symm : (V →L[ℝ] ℝ) →L[ℝ] V) := by
      rw [← he, ContinuousLinearMap.inverse_equiv]
    simp only [Bap, hinv, _root_.neg_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    calc X (j + N) q = e.symm (e (X (j + N) q)) := (e.symm_apply_apply _).symm
      _ = e.symm (-covecOf (b (j + N)) q) := by rw [hFX]
      _ = -e.symm (covecOf (b (j + N)) q) := map_neg _ _
  refine ⟨U₀, hU₀, hLU₀, ?_, hposU, ?_⟩
  · refine ContDiffOn.congr ?_ heqOn
    exact (Bap.contDiff.comp_contDiffOn (hMc j)).clm_apply ((hβc (j + N)).mono hU₀O)
  · intro q hq r hr
    have hev : X (j + N) =ᶠ[𝓝 q] fun q => Bap (ContinuousLinearMap.inverse
        (formOf (g (j + N)) q)) (covecOf (b (j + N)) q) :=
      eventuallyEq_of_mem (hU₀.mem_nhds (hLU₀ hq)) heqOn
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
    have h := hk0 j (by omega) r hr q hq
    simpa only [mapDerivNorm, covecOf_zero, map_zero, sub_zero] using h

/-- **`SolvedFieldCPConvergenceStatement` holds.** -/
theorem solvedFieldCPConvergence : SolvedFieldCPConvergenceStatement.{uV} := by
  intro V _ _ _ O g gInf b X hO hgA hbA hg hb hgInf hpos hev L hLO hL p ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have h := solvedField_core O (fun k => g (k + N)) gInf (fun k => b (k + N))
    (fun k => X (k + N)) hO (fun k => hgA (k + N)) (fun k => hbA (k + N))
    (hg.comp_tendsto_atTop (tendsto_add_atTop_nat N))
    (hb.comp_tendsto_atTop (tendsto_add_atTop_nat N)) hgInf hpos
    (fun k => hN (k + N) (by omega)) L hLO hL p ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨a + N, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + N := ⟨k - N, by omega⟩
  exact ha j (by omega)

end Core

end RicciFlow.Analysis.Calculus
