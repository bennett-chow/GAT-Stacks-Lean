import IndexTheory.EllReg.FrameRep
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Raising an index along the frame

Given functions `wᵢ` smooth on an open set, the section
`dualSection g c w x = ∑ⱼ cⱼ(x) • frame c j x` with `c = adj(G) w / det G` (`G` the Gram matrix of
the frame) is smooth there and satisfies `⟨dualSection g c w x, frame c i x⟩ = wᵢ x`.
-/

noncomputable section

open Bundle Manifold Set Filter Topology DifferentialGeometry Matrix
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The determinant of a matrix with smooth entries is smooth. -/
theorem contMDiffOn_det {n : Type*} [Fintype n] [DecidableEq n] {S : Set M}
    {A : M → Matrix n n ℝ} (h : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) S) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (A x).det) S := by
  have : (fun x => (A x).det) = fun x => ∑ σ : Equiv.Perm n,
      (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply']
  rw [this]
  exact contMDiffOn_finsetSum (fun σ _ => contMDiffOn_const.mul
    (contMDiffOn_finsetProd (fun i _ => h _ _)))

/-- The adjugate of a matrix with smooth entries has smooth entries. -/
theorem contMDiffOn_adjugate {n : Type*} [Fintype n] [DecidableEq n] {S : Set M}
    {A : M → Matrix n n ℝ} (h : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) S) (i j : n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (A x).adjugate i j) S := by
  simp_rw [Matrix.adjugate_apply]
  refine contMDiffOn_det (fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ite_true]
    exact contMDiffOn_const
  · simp only [hk, ite_false]
    exact h k l

end Det

section Gram

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance grFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The Gram matrix of the frame at `c`. -/
def gramMat (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c x : M) :
    Matrix (Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)))
      (Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) ℝ :=
  fun i j => metricExteriorInnerAt g x (frame (m := m) c i x) (frame (m := m) c j x)

theorem mei_sum_left' (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {ι : Type*} (S : Finset ι)
    (a : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (b : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (∑ i ∈ S, a i) b = ∑ i ∈ S, metricExteriorInnerAt g x (a i) b := by
  rw [metricExteriorInnerAt_symm, mei_sum_right]
  exact Finset.sum_congr rfl (fun i _ => metricExteriorInnerAt_symm g x _ _)

theorem crd_sum_smul_frame (c : M) {x : M} (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet)
    (r : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → ℝ) (k) :
    crd c k (∑ j, r j • frame (m := m) c j x) = r k := by
  have h1 : ∑ j, r j • frame (m := m) c j x = (formTriv (m := m) (E := E) c).symmL ℝ x
      (∑ j, r j • fibreBasis m E j) := by
    simp only [frame, map_sum, map_smul]
  rw [h1, crd, Trivialization.symmL_apply (R := ℝ) _ hx, Trivialization.apply_mk_symm _ hx,
    Module.Basis.repr_sum_self]

theorem crd_zero (c : M) {x : M} (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) (k) :
    crd c k (0 : TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) = 0 := by
  rw [crd, ((formTriv (m := m) (E := E) c).linear ℝ hx).map_zero, map_zero, Finsupp.zero_apply]

/-- The pairing of a frame combination with itself as a quadratic form in the Gram matrix. -/
theorem mei_sum_frame_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c x : M)
    (v : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → ℝ) :
    metricExteriorInnerAt g x (∑ j, v j • frame (m := m) c j x) (∑ j, v j • frame (m := m) c j x) =
      ∑ i, v i * (gramMat (m := m) g c x *ᵥ v) i := by
  rw [mei_sum_left']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [metricExteriorInnerAt_smul_left, mei_sum_right]
  congr 1
  simp only [Matrix.mulVec, dotProduct, gramMat, mei_smul_right]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem gramMat_det_ne_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) : (gramMat (m := m) g c x).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have hu : metricExteriorInnerAt g x (∑ j, v j • frame (m := m) c j x)
      (∑ j, v j • frame (m := m) c j x) = 0 := by
    rw [mei_sum_frame_self, hGv]
    simp
  have hu0 := (metricExteriorInnerAt_self_eq_zero g x _).mp hu
  funext k
  have h := crd_sum_smul_frame c hx v k
  rw [hu0, crd_zero c hx] at h
  exact h.symm

/-- The coefficients of the raised section. -/
def dualCoef (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    (w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ) (x : M)
    (j : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) : ℝ :=
  (∑ i, (gramMat (m := m) g c x).adjugate j i * w i x) / (gramMat (m := m) g c x).det

/-- The raised section. -/
def dualSection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    (w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ j, dualCoef (m := m) g c w x j • frame (m := m) c j x

/-- **The raised section pairs with the frame to the given functions.** -/
theorem mei_dualSection_frame (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    (w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ) {x : M}
    (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) (i) :
    metricExteriorInnerAt g x (dualSection (m := m) g c w x) (frame (m := m) c i x) = w i x := by
  have hdet := gramMat_det_ne_zero (m := m) g c hx
  have hkey : gramMat (m := m) g c x *ᵥ ((gramMat (m := m) g c x).adjugate *ᵥ (fun l => w l x)) =
      (gramMat (m := m) g c x).det • (fun l => w l x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hkey i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [dualSection, mei_sum_left']
  simp only [metricExteriorInnerAt_smul_left, dualCoef]
  have hsym : ∀ j, metricExteriorInnerAt g x (frame (m := m) c j x) (frame (m := m) c i x) =
      gramMat (m := m) g c x i j :=
    fun j => metricExteriorInnerAt_symm g x _ _
  simp only [hsym]
  calc ∑ j, (∑ l, (gramMat (m := m) g c x).adjugate j l * w l x) / (gramMat (m := m) g c x).det *
        gramMat (m := m) g c x i j
      = (∑ j, gramMat (m := m) g c x i j *
          ∑ l, (gramMat (m := m) g c x).adjugate j l * w l x) / (gramMat (m := m) g c x).det := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = (gramMat (m := m) g c x).det * w i x / (gramMat (m := m) g c x).det := by rw [hi]
    _ = w i x := by field_simp

/-- The frame sections are smooth on the base set. -/
theorem contMDiffOn_frame (c : M) (j : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ))) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, frame (m := m) c j x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (formTriv (m := m) (E := E) c).baseSet := by
  have hι : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ).prod 𝓘(ℝ, E)) ∞
      (fun x : M => (fibreBasis m E j, x)) := contMDiff_const.prodMk contMDiff_id
  have h := (contMDiffOn_symmL_family (m := m) c).comp hι.contMDiffOn
    (fun x (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) =>
      (⟨mem_univ _, hx⟩ : (fibreBasis m E j, x) ∈ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ)) ×ˢ
        (formTriv (m := m) (E := E) c).baseSet))
  exact h

theorem contMDiffOn_gramMat (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M) (i j) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => gramMat (m := m) g c x i j)
      (formTriv (m := m) (E := E) c).baseSet := by
  have hi : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, frame (m := m) c i q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) :=
    (contMDiffOn_frame c i).comp contMDiffOn_snd (fun q hq => hq.2)
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, frame (m := m) c j q.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (univ ×ˢ (formTriv (m := m) (E := E) c).baseSet) :=
    (contMDiffOn_frame c j).comp contMDiffOn_snd (fun q hq => hq.2)
  have h := contMDiffOn_metricExteriorInnerAt_partial (IP := 𝓘(ℝ, ℝ)) g
    (α := fun _ x => frame (m := m) c i x) (β := fun _ x => frame (m := m) c j x) hi hj
  have hι : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x : M => ((0 : ℝ), x)) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := h.comp hι.contMDiffOn (fun x (hx : x ∈ (formTriv (m := m) (E := E) c).baseSet) =>
    (⟨mem_univ _, hx⟩ : ((0 : ℝ), x) ∈ (univ : Set ℝ) ×ˢ (formTriv (m := m) (E := E) c).baseSet))
  exact h2

/-- **The raised section is smooth where the functions are.** -/
theorem contMDiffOn_dualSection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : M)
    {w : Fin (Module.finrank ℝ (E [⋀^Fin m]→L[ℝ] ℝ)) → M → ℝ} {S : Set M}
    (hw : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (w i) S) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, dualSection (m := m) g c w x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (S ∩ (formTriv (m := m) (E := E) c).baseSet) := by
  have hG : ∀ i j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => gramMat (m := m) g c x i j)
      (S ∩ (formTriv (m := m) (E := E) c).baseSet) :=
    fun i j => (contMDiffOn_gramMat g c i j).mono inter_subset_right
  have hdet := contMDiffOn_det hG
  have hadj := contMDiffOn_adjugate hG
  have hcoef : ∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => dualCoef (m := m) g c w x j)
      (S ∩ (formTriv (m := m) (E := E) c).baseSet) := by
    intro j
    have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => ((gramMat (m := m) g c x).det)⁻¹)
        (S ∩ (formTriv (m := m) (E := E) c).baseSet) := by
      intro x hx
      have h := (contDiffAt_inv ℝ (gramMat_det_ne_zero (m := m) g c hx.2)).comp_contMDiffWithinAt
        (f := fun x => (gramMat (m := m) g c x).det) (hdet x hx)
      exact h
    have hsum : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun x => ∑ i, (gramMat (m := m) g c x).adjugate j i * w i x)
        (S ∩ (formTriv (m := m) (E := E) c).baseSet) :=
      contMDiffOn_finsetSum (t := Finset.univ)
        (f := fun i x => (gramMat (m := m) g c x).adjugate j i * w i x)
        (fun i _ => (hadj j i).mul ((hw i).mono inter_subset_left))
    refine (hsum.mul hinv).congr (fun x _ => ?_)
    simp only [dualCoef, div_eq_mul_inv]
    rfl
  refine ContMDiffOn.sum_bundle contMDiffOn_id _ (fun j _ => ?_)
  exact (hcoef j).smul_bundle ((contMDiffOn_frame c j).mono inter_subset_right)

end Gram

end EllReg

end IndexTheory
