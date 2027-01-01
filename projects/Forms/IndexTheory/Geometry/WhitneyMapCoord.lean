import IndexTheory.Geometry.WhitneyFormEmbedding
import IndexTheory.Geometry.CollarForms
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import DifferentialGeometry.Tensor.Alternating.Coordinates.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# Derivatives of maps and the neck in Whitney coordinates

Differentials of smooth maps read in Whitney coordinates, pullback of forms as precomposition,
the neck map of a collar with its space and time parts, extraction of slice and normal parts
of covectors and their reconstruction, and the trace transfer `tr(ι K ρ) = tr K`.
-/
noncomputable section
open Set Filter Function Manifold Bundle
open scoped Topology ContDiff Manifold

namespace IndexTheory

/-! ### Derivatives of smooth maps in Whitney coordinates (APS step A2.4(a))

For a Whitney embedding `(e, r)` of `M` and a map `f : M → F` into a normed space which is smooth on
an open set `O`, the derivative read through the Whitney projection,
`p ↦ df_p ∘ P_p : V → F`, is continuous on `O`: it equals `d(f ∘ r)_{e p}`, the derivative of a
smooth map between vector spaces, evaluated along the continuous map `e`. With `f = e_N ∘ g` for a
second Whitney embedding this gives the continuity of `p ↦ J^N_{g p} ∘ dg_p ∘ P^M_p : V_M → V_N`,
the coordinate form of pulling forms back along `g`. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `df_p ∘ P_p : V → F`, the derivative of `f` in Whitney coordinates. -/
def mapCoord (f : M → F) (p : M) : EuclideanSpace ℝ (Fin W.n) →L[ℝ] F :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p).comp (W.P p)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mapCoord_eq_fderiv {f : M → F} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f O) {p : M} (hp : p ∈ O) :
    W.mapCoord f p = fderiv ℝ (f ∘ W.r) (W.e p) := by
  have hrp : W.r (W.e p) ∈ O := by rw [W.r_e]; exact hp
  have hr := (W.contMDiffAt_r p).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (W.r (W.e p)) :=
    ((hf.contMDiffAt (hO.mem_nhds hrp)).mdifferentiableAt (by simp))
  have h := mfderiv_comp (W.e p) hfd hr
  have h3 : W.mapCoord f p = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, F) (f ∘ W.r) (W.e p) := by
    rw [h]
    unfold mapCoord P
    rw [W.r_e p]
    rfl
  rw [h3]
  exact mfderiv_eq_fderiv

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem continuousOn_mapCoord {f : M → F} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f O) : ContinuousOn (W.mapCoord f) O := by
  let D : Set (EuclideanSpace ℝ (Fin W.n)) := W.U ∩ W.r ⁻¹' O
  have hD : IsOpen D := W.smoothOn_r.continuousOn.isOpen_inter_preimage W.isOpen_U hO
  have hfr : ContDiffOn ℝ ∞ (f ∘ W.r) D := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp (W.smoothOn_r.mono inter_subset_left) (fun z hz => hz.2)
  have hcont : ContinuousOn (fderiv ℝ (f ∘ W.r)) D :=
    hfr.continuousOn_fderiv_of_isOpen hD (by simp)
  have heD : ∀ p ∈ O, W.e p ∈ D := fun p hp =>
    ⟨W.range_subset (mem_range_self p), by simp only [mem_preimage, W.r_e]; exact hp⟩
  refine (hcont.comp W.smooth_e.continuous.continuousOn heD).congr fun p hp => ?_
  exact W.mapCoord_eq_fderiv hO hf hp

end Data
end Whitney

/-! #### Pullback compatibility and neck derivatives

`ι^M_p (g^* α) = (ι^N_{g p} α) ∘ (J^N ∘ dg ∘ P^M)` (pullback of forms is precomposition with the
coordinate derivative), and for a map `c : Y × ℝ → M` (a neck) the derivative in Whitney coordinates
`(y, s) ↦ J^M_{c(y,s)} ∘ dc_{(y,s)} ∘ (P^Y_y × id) : V_Y × ℝ → V_M` is continuous where `c` is smooth;
its two parts give the slice and the normal component of pulled-back forms. -/

namespace Whitney

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- **Pullback in Whitney coordinates**: `ι^M_p (α ∘ dg_p) = (ι^N_{g p} α) ∘ (J^N ∘ dg ∘ P^M)_p`. -/
theorem ι_comp_mfderiv (WM : Data E M) (WN : Data E' N) {g : M → N} {p : M}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g p) {k : ℕ} (α : E' [⋀^Fin k]→L[ℝ] ℝ) :
    WM.ι k p (α.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g p)) =
      (WN.ι k (g p) α).compContinuousLinearMap (WM.mapCoord (WN.e ∘ g) p) := by
  have he : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin WN.n)) WN.e (g p) :=
    (WN.smooth_e (g p)).mdifferentiableAt (by simp)
  have h := mfderiv_comp p he hg
  ext v
  change α (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g p (WM.P p (v i))) =
    α (fun i => WN.P (g p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin WN.n)) (WN.e ∘ g) p
      (WM.P p (v i))))
  rw [h]
  congr 1
  funext i
  exact (WN.P_J_apply (g p) _).symm

end Pullback

section Neck

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace EY Y] [IsManifold 𝓘(ℝ, EY) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Data EY Y) (WM : Data EM M) (c : Y × ℝ → M)

/-- The neck in Whitney coordinates: `(z, s) ↦ e_M (c (r_Y z, s))`. -/
def neckMap (z : EuclideanSpace ℝ (Fin WY.n) × ℝ) : EuclideanSpace ℝ (Fin WM.n) :=
  WM.e (c (WY.r z.1, z.2))

/-- The derivative of the neck in Whitney coordinates at `(e_Y y, s)`. -/
def neckDeriv (p : Y × ℝ) : (EuclideanSpace ℝ (Fin WY.n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin WM.n) :=
  fderiv ℝ (neckMap WY WM c) (WY.e p.1, p.2)

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem neck_q_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n) × ℝ) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : EuclideanSpace ℝ (Fin WY.n) × ℝ => (WY.r z.1, z.2)) (WY.U ×ˢ univ) :=
  (WY.smoothOn_r.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ).contMDiff.contMDiffOn
    (fun _z hz => hz.1)).prodMk
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ).contMDiff.contMDiffOn

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem neckDeriv_eq {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) {p : Y × ℝ} (hp : p ∈ S) :
    neckDeriv WY WM c p = (WM.J (c p)).comp ((mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p).comp
      (((WY.P p.1).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ))) := by
  obtain ⟨y, s⟩ := p
  let q : EuclideanSpace ℝ (Fin WY.n) × ℝ → Y × ℝ := fun z => (WY.r z.1, z.2)
  have hq : q (WY.e y, s) = (y, s) := by simp [q, WY.r_e]
  have hr : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n)) 𝓘(ℝ, EY) WY.r (WY.e y) (WY.P y) :=
    ((WY.contMDiffAt_r y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hqd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n) × ℝ) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) q
      (WY.e y, s) (((WY.P y).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ)) :=
    (hr.comp (WY.e y, s) (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ).hasMFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin WY.n)) ℝ).hasMFDerivAt
  have hcd : MDifferentiableAt (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (y, s) :=
    (hc.contMDiffAt (hS.mem_nhds hp)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin WM.n)) WM.e (c (y, s)) :=
    (WM.smooth_e _).mdifferentiableAt (by simp)
  have hcq : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n) × ℝ) 𝓘(ℝ, EM) (c ∘ q) (WY.e y, s) :=
    MDifferentiableAt.comp_of_eq (hg := hcd) (hf := hqd.mdifferentiableAt) (hy := hq)
  have h1 := mfderiv_comp_of_eq hcd hqd.mdifferentiableAt hq
  have h2 := mfderiv_comp_of_eq hed hcq (by simp only [Function.comp_apply, hq])
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin WM.n))
      (neckMap WY WM c) (WY.e y, s) = fderiv ℝ (neckMap WY WM c) (WY.e y, s) := mfderiv_eq_fderiv
  change fderiv ℝ (neckMap WY WM c) (WY.e y, s) = _
  rw [← h3]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin WM.n))
      (WM.e ∘ (c ∘ q)) (WY.e y, s) = _
  rw [h2, h1, hqd.mfderiv, Function.comp_apply, hq]
  rw [show (c ∘ q) (WY.e y, s) = c (y, s) by simp only [Function.comp_apply, hq]]
  rfl

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_neckDeriv {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) :
    ContinuousOn (neckDeriv WY WM c) S := by
  let q : EuclideanSpace ℝ (Fin WY.n) × ℝ → Y × ℝ := fun z => (WY.r z.1, z.2)
  let D : Set (EuclideanSpace ℝ (Fin WY.n) × ℝ) := (WY.U ×ˢ univ) ∩ q ⁻¹' S
  have hD : IsOpen D := (neck_q_contMDiffOn WY).continuousOn.isOpen_inter_preimage
    (WY.isOpen_U.prod isOpen_univ) hS
  have hsm : ContDiffOn ℝ ∞ (neckMap WY WM c) D := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact WM.smooth_e.comp_contMDiffOn
      (hc.comp ((neck_q_contMDiffOn WY).mono inter_subset_left) fun z hz => hz.2)
  have hcont : ContinuousOn (fderiv ℝ (neckMap WY WM c)) D :=
    hsm.continuousOn_fderiv_of_isOpen hD (by simp)
  have hin : ∀ p ∈ S, (WY.e p.1, p.2) ∈ D := fun p hp =>
    ⟨⟨WY.range_subset (mem_range_self p.1), mem_univ _⟩, by
      simp only [mem_preimage, q, WY.r_e]; exact hp⟩
  exact hcont.comp ((WY.smooth_e.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    hin

end Neck

end Whitney

/-! #### Slice and normal parts along a neck, in Whitney coordinates

For a covector `α` at `c(y, s)`, the slice part `α ∘ dc ∘ inl` and the normal part
`ι_{dc(∂_t)} α ∘ dc ∘ inl` at `y` read in the `Y`-Whitney coordinates are obtained from `ι^M α` by
precomposition with the neck derivative (and contraction with its time column). -/

namespace Whitney

section NeckForms

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace EY Y] [IsManifold 𝓘(ℝ, EY) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Data EY Y) (WM : Data EM M) (c : Y × ℝ → M)

/-- The space part of the neck derivative: `V_Y → V_M`. -/
def neckSpace (p : Y × ℝ) : EuclideanSpace ℝ (Fin WY.n) →L[ℝ] EuclideanSpace ℝ (Fin WM.n) :=
  (neckDeriv WY WM c p).comp (ContinuousLinearMap.inl ℝ _ ℝ)

/-- The time column of the neck derivative: `dc(∂_t)` in `V_M`. -/
def neckTime (p : Y × ℝ) : EuclideanSpace ℝ (Fin WM.n) :=
  neckDeriv WY WM c p (0, 1)

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_neckSpace {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) :
    ContinuousOn (neckSpace WY WM c) S :=
  (continuousOn_neckDeriv WY WM c hS hc).clm_comp continuousOn_const

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem continuousOn_neckTime {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) :
    ContinuousOn (neckTime WY WM c) S :=
  (continuousOn_neckDeriv WY WM c hS hc).clm_apply continuousOn_const

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem P_neckSpace {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) {p : Y × ℝ} (hp : p ∈ S)
    (v : EuclideanSpace ℝ (Fin WY.n)) :
    WM.P (c p) (neckSpace WY WM c p v) =
      mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p (WY.P p.1 v, 0) := by
  rw [neckSpace, ContinuousLinearMap.comp_apply, neckDeriv_eq WY WM c hS hc hp]
  exact WM.P_J_apply (c p) _

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem P_neckTime {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) {p : Y × ℝ} (hp : p ∈ S) :
    WM.P (c p) (neckTime WY WM c p) =
      mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p ((0 : EY), (1 : ℝ)) := by
  rw [neckTime, neckDeriv_eq WY WM c hS hc hp]
  show WM.P (c p) (WM.J (c p) (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p
    (WY.P p.1 0, 1))) = _
  rw [map_zero]
  exact WM.P_J_apply (c p) _

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Slice part along the neck in Whitney coordinates.** -/
theorem ι_neckSlice {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) {p : Y × ℝ} (hp : p ∈ S)
    {k : ℕ} (α : EM [⋀^Fin k]→L[ℝ] ℝ) :
    WY.ι k p.1 ((α.compContinuousLinearMap (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p)).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ EY ℝ)) =
      (WM.ι k (c p) α).compContinuousLinearMap (neckSpace WY WM c p) := by
  ext v
  change α (fun i => mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p (WY.P p.1 (v i), 0)) =
    α (fun i => WM.P (c p) (neckSpace WY WM c p (v i)))
  congr 1
  funext i
  exact (P_neckSpace WY WM c hS hc hp (v i)).symm

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Normal part along the neck in Whitney coordinates.** -/
theorem ι_neckNormal {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S) {p : Y × ℝ} (hp : p ∈ S)
    {k : ℕ} (α : EM [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    WY.ι k p.1 (((α.compContinuousLinearMap
        (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p)).curryLeft ((0 : EY), (1 : ℝ))).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ EY ℝ)) =
      ((WM.ι (k + 1) (c p) α).curryLeft (neckTime WY WM c p)).compContinuousLinearMap
        (neckSpace WY WM c p) := by
  ext v
  change α (fun i => mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p
      (Matrix.vecCons ((0 : EY), (1 : ℝ)) (fun j => ((WY.P p.1 (v j), 0) : EY × ℝ)) i)) =
    α (fun i => WM.P (c p) (Matrix.vecCons (neckTime WY WM c p) (fun j => neckSpace WY WM c p (v j)) i))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.cons_val_zero]
    exact (P_neckTime WY WM c hS hc hp).symm
  · simp only [Matrix.cons_val_succ]
    exact (P_neckSpace WY WM c hS hc hp (v j)).symm

end NeckForms

end Whitney

/-! #### Reconstruction of a covector from its slice and normal parts along a neck

If `σ` is a smooth local inverse of the neck `c` (so `c ∘ σ = id` near `x`, `p = σ x`), then every
covector at `x` in `M`-Whitney coordinates is recovered from its slice and normal parts (read in
`Y`-Whitney coordinates through `neckSpace`, `neckTime`) by the pullback along `σ`:
`γ = (γ ∘ N_s) ∘ L + θ ∧ ((ι_{N_t} γ) ∘ N_s ∘ L)`, with `L = d(e_Y ∘ pr₁ ∘ σ) ∘ P^M`,
`θ = d(pr₂ ∘ σ) ∘ P^M` (written with `uncurryFin`). This is the identity `Φ ∘ Φ⁻¹ = id` of the
collar identification in Whitney coordinates. -/

namespace Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The contraction of an alternating form with `∂_t` does not see time components of the other
arguments. -/
theorem curryLeft_time_comp_tangentialProj {k : ℕ} (w : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (w.curryLeft ((0 : E), (1 : ℝ))).compContinuousLinearMap tangentialProj =
      w.curryLeft ((0 : E), (1 : ℝ)) := by
  cases k with
  | zero =>
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact i.elim0
  | succ m =>
    apply alternating_eq_of_split
    · intro x
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        tangentialProj_apply]
    · intro u
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have h0 : (w.curryLeft ((0 : E), (1 : ℝ)))
          (tangentialProj ∘ Fin.cons ((0 : E), (1 : ℝ)) (fun i => (u i, (0 : ℝ)))) = 0 := by
        apply ContinuousAlternatingMap.map_coord_zero _ 0
        simp
      rw [h0]
      simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
      symm
      apply w.map_eq_zero_of_eq _ (i := 0) (j := 1) _ (by simp)
      simp

end Collar

namespace Whitney

section NeckReconstruction

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace EY Y] [IsManifold 𝓘(ℝ, EY) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Data EY Y) (WM : Data EM M) (c : Y × ℝ → M) (σ : M → Y × ℝ)

omit [FiniteDimensional ℝ EY] [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem nr_P_eq {S T : Set _} (hS : IsOpen S) (hT : IsOpen T)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
    (hσ : ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) ∞ σ T)
    (hσS : ∀ x ∈ T, σ x ∈ S) (hcσ : ∀ x ∈ T, c (σ x) = x) {x : M} (hx : x ∈ T)
    (w : EuclideanSpace ℝ (Fin WM.n)) :
    WM.P x w = mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x)
      (mfderiv 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) σ x (WM.P x w)) := by
  have hcd : MDifferentiableAt (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x) :=
    (hc.contMDiffAt (hS.mem_nhds (hσS x hx))).mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) σ x :=
    (hσ.contMDiffAt (hT.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid : mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (c ∘ σ) x = ContinuousLinearMap.id ℝ _ := by
    have hev : c ∘ σ =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hT.mem_nhds hx) fun z hz => hcσ z hz
    rw [hev.mfderiv_eq, mfderiv_id]
    ext v
    rfl
  have h := mfderiv_comp x hcd hσd
  rw [hid] at h
  exact (congrArg (fun L : EM →L[ℝ] EM => L (WM.P x w)) h)

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **Reconstruction of a covector from its slice and normal parts along a neck**, in Whitney
coordinates (`Φ ∘ Φ⁻¹ = id`). -/
theorem neck_reconstruct {S T : Set _} (hS : IsOpen S) (hT : IsOpen T)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
    (hσ : ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) ∞ σ T)
    (hσS : ∀ x ∈ T, σ x ∈ S) (hcσ : ∀ x ∈ T, c (σ x) = x) {x : M} (hx : x ∈ T)
    {k : ℕ} (α : EM [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    WM.ι (k + 1) x α =
      ((WM.ι (k + 1) x α).compContinuousLinearMap (neckSpace WY WM c (σ x))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
        ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((((WM.ι (k + 1) x α).curryLeft (neckTime WY WM c (σ x))).compContinuousLinearMap
            (neckSpace WY WM c (σ x))).compContinuousLinearMap
              (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))) := by
  set p := σ x with hpdef
  have hp : p ∈ S := hσS x hx
  have hxc : c p = x := hcσ x hx
  have hσd : MDifferentiableAt 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) σ x :=
    (hσ.contMDiffAt (hT.mem_nhds hx)).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin WM.n) → EY × ℝ := fun w =>
    mfderiv 𝓘(ℝ, EM) (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) σ x (WM.P x w)
  let β : (EY × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    α.compContinuousLinearMap (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p)
  have hγ : ∀ u : Fin (k + 1) → EuclideanSpace ℝ (Fin WM.n),
      WM.ι (k + 1) x α u = β (fun i => D (u i)) := fun u => by
    change α (fun i => WM.P x (u i)) = α (fun i => mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p
      (D (u i)))
    congr 1
    funext i
    exact nr_P_eq WM c σ hS hT hc hσ hσS hcσ hx (u i)
  have hNs : ∀ w, WM.P x (neckSpace WY WM c p w) =
      mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p (WY.P p.1 w, 0) := fun w => by
    have h := P_neckSpace WY WM c hS hc hp w
    rw [hxc] at h
    exact h
  have hNt : WM.P x (neckTime WY WM c p) =
      mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p ((0 : EY), (1 : ℝ)) := by
    have h := P_neckTime WY WM c hS hc hp
    rw [hxc] at h
    exact h
  have hfst : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EY) (Prod.fst ∘ σ) x :=
    (mdifferentiableAt_fst).comp x hσd
  have hsnd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, ℝ) (Prod.snd ∘ σ) x :=
    (mdifferentiableAt_snd).comp x hσd
  have hPL : ∀ w, WY.P p.1 (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x w) = (D w).1 := fun w => by
    have he : MDifferentiableAt 𝓘(ℝ, EY) 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n)) WY.e ((Prod.fst ∘ σ) x) :=
      (WY.smooth_e _).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp x he hfst
    have h2 := mfderiv_comp x (mdifferentiableAt_fst (x := σ x)) hσd
    have k1 := DFunLike.congr_fun h1 (WM.P x w)
    have k2 := DFunLike.congr_fun h2 (WM.P x w)
    refine (congrArg (WY.P p.1) k1).trans ((WY.P_J_apply _ _).trans (k2.trans ?_))
    rw [mfderiv_fst]
    rfl
  have hθ : ∀ w, WM.mapCoord (Prod.snd ∘ σ) x w = (D w).2 := fun w => by
    have h2 := mfderiv_comp x (mdifferentiableAt_snd (x := σ x)) hσd
    have k2 := DFunLike.congr_fun h2 (WM.P x w)
    refine k2.trans ?_
    rw [mfderiv_snd]
    rfl
  have hcur := Collar.curryLeft_time_comp_tangentialProj β
  ext v
  rw [hγ v, Collar.alternating_split β, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply]
  congr 1
  · change β (fun i => Collar.tangentialProj (D (v i))) =
      α (fun i => WM.P x (neckSpace WY WM c p (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x (v i))))
    change α (fun i => mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p
      (Collar.tangentialProj (D (v i)))) = _
    congr 1
    funext i
    rw [hNs, hPL]
    rfl
  · rw [ContinuousAlternatingMap.uncurryFin_apply, ContinuousAlternatingMap.uncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply]
    rw [hθ]
    congr 1
    rw [← hcur]
    change β (Matrix.vecCons ((0 : EY), (1 : ℝ))
        (fun j => Collar.tangentialProj (D (i.removeNth v j)))) =
      α (fun l => WM.P x (Matrix.vecCons (neckTime WY WM c p)
        (fun j => neckSpace WY WM c p (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x (i.removeNth v j))) l))
    change α (fun l => mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p
      (Matrix.vecCons ((0 : EY), (1 : ℝ))
        (fun j => Collar.tangentialProj (D (i.removeNth v j))) l)) = _
    congr 1
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simp only [Matrix.cons_val_zero]
      exact hNt.symm
    · simp only [Matrix.cons_val_succ]
      rw [hNs, hPL]
      rfl

end NeckReconstruction

end Whitney

/-! #### Traces of transferred kernels

Since `ρ_x ∘ ι_x = id`, the Whitney transfer does not change diagonal traces:
`tr K̃(x, x) = tr (ι_x ∘ K(x, x) ∘ ρ_x) = tr K(x, x)`. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

private local instance wtrFinDimV (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

private local instance wtrFinDimE (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Diagonal traces are unchanged by the Whitney transfer.** -/
theorem trace_transfer (k : ℕ)
    (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (x : M) :
    LinearMap.trace ℝ _ (W.transfer k K x x).toLinearMap =
      LinearMap.trace ℝ _ (K x x).toLinearMap := by
  have hρι : ((W.ρ k x).toLinearMap.comp (W.ι k x).toLinearMap) = LinearMap.id := by
    ext1 α
    exact W.ρ_ι k x α
  have h : (W.transfer k K x x).toLinearMap =
      (W.ι k x).toLinearMap.comp ((K x x).toLinearMap.comp (W.ρ k x).toLinearMap) := rfl
  rw [h, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hρι, LinearMap.comp_id]

end Data
end Whitney

end IndexTheory
