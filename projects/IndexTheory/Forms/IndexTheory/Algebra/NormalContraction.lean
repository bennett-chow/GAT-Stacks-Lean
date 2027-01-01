import DifferentialGeometry.Tensor.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Contraction of a top form along a hypersurface -/

open Module Set

noncomputable section

namespace IndexTheory

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- An ambient top form vanishes on a tuple of tangent vectors to a
hypersurface. This includes the zero-dimensional hypersurface. -/
theorem topForm_curryLeft_comp_tangent [FiniteDimensional ℝ F]
    (hdim : finrank ℝ F = n) (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (L : F →L[ℝ] V) (v : F) :
    (omegaForm.curryLeft (L v)).compContinuousLinearMap L = 0 := by
  have hz (u : Fin (n + 1) → F) : omegaForm (fun i => L (u i)) = 0 := by
    apply (omegaForm.compContinuousLinearMap L).toAlternatingMap.map_linearDependent
    intro hi
    have hc := hi.fintype_card_le_finrank
    simp only [Fintype.card_fin, hdim] at hc
    exact Nat.not_succ_le_self n hc
  ext u
  have h := hz (Matrix.vecCons v u)
  change omegaForm (Matrix.vecCons (L v) (fun i => L (u i))) = 0
  convert h using 1
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

/-- Only the normal coefficient of the contracted vector contributes to a
form restricted to a hypersurface. -/
theorem topForm_curryLeft_comp_eq_smul [FiniteDimensional ℝ F]
    (hdim : finrank ℝ F = n) (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (L : F →L[ℝ] V) (ν v : V) (c : ℝ)
    (hv : v - c • ν ∈ LinearMap.range L.toLinearMap) :
    (omegaForm.curryLeft v).compContinuousLinearMap L =
      c • (omegaForm.curryLeft ν).compContinuousLinearMap L := by
  obtain ⟨w, hw⟩ := hv
  change L w = v - c • ν at hw
  have he : v = c • ν + L w := by rw [hw]; abel
  have hz := topForm_curryLeft_comp_tangent hdim omegaForm L w
  ext u
  rw [he, map_add, map_smul]
  change c • omegaForm.curryLeft ν (fun i => L (u i)) +
      omegaForm.curryLeft (L w) (fun i => L (u i)) =
    c • omegaForm.curryLeft ν (fun i => L (u i))
  have hh := congrArg (fun a : F [⋀^Fin n]→L[ℝ] ℝ => a u) hz
  change omegaForm.curryLeft (L w) (fun i => L (u i)) = 0 at hh
  rw [hh, add_zero]

/-- A transverse vector followed by an injected basis is a basis of the
ambient space. Its order pins the normal-first convention. -/
def normalFirstBasis
    (hdim : finrank ℝ V = n + 1) (L : F →L[ℝ] V) (hL : Function.Injective L)
    (b : Basis (Fin n) ℝ F) (ν : V) (hν : ν ∉ LinearMap.range L.toLinearMap) :
    Basis (Fin (n + 1)) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank
    ((b.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hL)).finCons
      (fun h => hν ((Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact ⟨b i, rfl⟩)) h))) (by simpa using hdim.symm)

@[simp]
theorem normalFirstBasis_apply
    (hdim : finrank ℝ V = n + 1) (L : F →L[ℝ] V) (hL : Function.Injective L)
    (b : Basis (Fin n) ℝ F) (ν : V) (hν : ν ∉ LinearMap.range L.toLinearMap)
    (i : Fin (n + 1)) :
    normalFirstBasis hdim L hL b ν hν i = Matrix.vecCons ν (fun j => L (b j)) i := by
  simp only [normalFirstBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Contracting a nonzero top form with a transverse normal and then
restricting to the hypersurface gives a nonzero hypersurface top form. -/
theorem topForm_curryLeft_comp_ne_zero
    (hdim : finrank ℝ V = n + 1) (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (homegaForm : omegaForm ≠ 0)
    (L : F →L[ℝ] V) (hL : Function.Injective L) (b : Basis (Fin n) ℝ F)
    (ν : V) (hν : ν ∉ LinearMap.range L.toLinearMap) :
    (omegaForm.curryLeft ν).compContinuousLinearMap L ≠ 0 := by
  intro hz
  let B := normalFirstBasis hdim L hL b ν hν
  have hn : omegaForm B ≠ 0 :=
    (omegaForm.toAlternatingMap.map_basis_ne_zero_iff B).mpr
      (fun h => homegaForm (ContinuousAlternatingMap.toAlternatingMap_injective h))
  apply hn
  have h := congrArg (fun a : F [⋀^Fin n]→L[ℝ] ℝ => a b) hz
  change omegaForm (Matrix.vecCons ν (fun j => L (b j))) = 0 at h
  have hB : (B : Fin (n + 1) → V) = Matrix.vecCons ν (fun j => L (b j)) := by
    funext i
    exact normalFirstBasis_apply hdim L hL b ν hν i
  rw [hB]
  exact h

/-- In codimension one, subtracting the normal coefficient leaves a tangent
vector. The functional is normalized on the normal and vanishes on tangents. -/
theorem sub_normal_mem_range [FiniteDimensional ℝ F]
    (hdimV : finrank ℝ V = n + 1) (hdimF : finrank ℝ F = n)
    (L : F →L[ℝ] V) (hL : Function.Injective L) (ν : V) (ℓ : V →L[ℝ] ℝ)
    (hν : ℓ ν = 1) (hℓ : ∀ w, ℓ (L w) = 0) (v : V) :
    v - ℓ v • ν ∈ LinearMap.range L.toLinearMap := by
  classical
  have hnot : ν ∉ LinearMap.range L.toLinearMap := by
    rintro ⟨w, hw⟩
    change L w = ν at hw
    have hh := hℓ w
    rw [hw, hν] at hh
    exact one_ne_zero hh
  let b := finBasisOfFinrankEq ℝ F hdimF
  let B := normalFirstBasis hdimV L hL b ν hnot
  have h0 : B 0 = ν := normalFirstBasis_apply hdimV L hL b ν hnot 0
  have hs (i : Fin n) : B i.succ = L (b i) :=
    normalFirstBasis_apply hdimV L hL b ν hnot i.succ
  have hv := B.sum_repr v
  rw [Fin.sum_univ_succ, h0] at hv
  simp only [hs] at hv
  have hc : B.repr v 0 = ℓ v := by
    have h := congrArg ℓ hv
    simpa only [map_add, map_smul, hν, smul_eq_mul, mul_one, _root_.map_sum,
      hℓ, mul_zero, Finset.sum_const_zero, add_zero] using h
  refine ⟨∑ i : Fin n, B.repr v i.succ • b i, ?_⟩
  change L (∑ i : Fin n, B.repr v i.succ • b i) = _
  rw [_root_.map_sum]
  simp only [map_smul]
  rw [hc] at hv
  exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hv))

/-- The hypersurface restriction of a contraction is the normal coefficient
 times the normal contraction. -/
theorem topForm_curryLeft_comp_eq_normal_coefficient
    [FiniteDimensional ℝ F]
    (hdimV : finrank ℝ V = n + 1) (hdimF : finrank ℝ F = n)
    (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (L : F →L[ℝ] V) (hL : Function.Injective L)
    (ν : V) (ℓ : V →L[ℝ] ℝ) (hν : ℓ ν = 1) (hℓ : ∀ w, ℓ (L w) = 0) (v : V) :
    (omegaForm.curryLeft v).compContinuousLinearMap L =
      ℓ v • (omegaForm.curryLeft ν).compContinuousLinearMap L :=
  topForm_curryLeft_comp_eq_smul hdimF omegaForm L ν v (ℓ v)
    (sub_normal_mem_range hdimV hdimF L hL ν ℓ hν hℓ v)

end IndexTheory
