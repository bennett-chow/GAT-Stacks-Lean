import IndexTheory.Geometry.CollarCylinderKernel4

/-!
# The diagonal trace of the carried-over cylinder kernel

Extraction after embedding is the slice projection, which the covector side of the mode kernels
cannot see; hence the trace of the four-dimensional collar kernel on the diagonal equals the sum of
the traces of the even and odd cylinder kernels. The neck hypotheses follow from a partial
diffeomorphism.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### The slice projection does not change pair covectors (APS step A2.4, traces)

`Π_y = J_y ∘ P_y : V → V` is the projection onto the tangent image. Precomposing a covector with it
does not change its restriction `ρ_y`, so the metric covectors `formCovec`, `pairCovec`,
`oddPairCovec` at `y` (and hence mode kernels with second point `y`) are unchanged by the induced
projection of the Whitney fibres. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- The projection `β ↦ β ∘ (J_y ∘ P_y)` of `Λᵏ V*`. -/
def sliceProj (k : ℕ) (y : M) :
    EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM ((W.J y).comp (W.P y))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem ρ_sliceProj (k : ℕ) (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.ρ k y (W.sliceProj k y β) = W.ρ k y β := by
  ext v
  change β (fun i => W.J y (W.P y (W.J y (v i)))) = β (fun i => W.J y (v i))
  congr 1
  funext i
  rw [W.P_J_apply]

theorem formCovec_comp_sliceProj (k : ℕ) (φ : DifferentialForm 𝓘(ℝ, E) M k) (y : M) :
    (W.formCovec g k φ y).comp (W.sliceProj k y) = W.formCovec g k φ y := by
  ext β
  rw [ContinuousLinearMap.comp_apply, formCovec_apply, formCovec_apply, ρ_sliceProj]

/-- The slice projection on the even fibre. -/
def evenProj (y : M) : EvenFibre W.n →L[ℝ] EvenFibre W.n :=
  (W.sliceProj 0 y).prodMap (W.sliceProj 2 y)

/-- The slice projection on the odd fibre. -/
def oddProj (y : M) : OddFibre W.n →L[ℝ] OddFibre W.n :=
  (W.sliceProj 1 y).prodMap (W.sliceProj 3 y)

theorem pairCovec_comp_evenProj
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    (W.pairCovec g φ y).comp (W.evenProj y) = W.pairCovec g φ y := by
  ext e
  change W.formCovec g 0 φ.1 y (W.sliceProj 0 y e.1) + W.formCovec g 2 φ.2 y (W.sliceProj 2 y e.2) =
    W.formCovec g 0 φ.1 y e.1 + W.formCovec g 2 φ.2 y e.2
  rw [← ContinuousLinearMap.comp_apply, formCovec_comp_sliceProj, ← ContinuousLinearMap.comp_apply,
    formCovec_comp_sliceProj]

theorem oddPairCovec_comp_oddProj
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    (W.oddPairCovec g φ y).comp (W.oddProj y) = W.oddPairCovec g φ y := by
  ext e
  change W.formCovec g 1 φ.1 y (W.sliceProj 1 y e.1) + W.formCovec g 3 φ.2 y (W.sliceProj 3 y e.2) =
    W.formCovec g 1 φ.1 y e.1 + W.formCovec g 3 φ.2 y e.2
  rw [← ContinuousLinearMap.comp_apply, formCovec_comp_sliceProj, ← ContinuousLinearMap.comp_apply,
    formCovec_comp_sliceProj]

theorem modeKernelTerm_comp_evenProj (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y₀ y : M) :
    (W.modeKernelTerm g k φ y₀ y).comp (W.evenProj y) = W.modeKernelTerm g k φ y₀ y := by
  ext e
  change (W.pairCovec g φ y) (W.evenProj y e) • (k • W.pairVec φ y₀) =
    (W.pairCovec g φ y) e • (k • W.pairVec φ y₀)
  rw [← ContinuousLinearMap.comp_apply, pairCovec_comp_evenProj]

theorem oddModeKernelTerm_comp_oddProj (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y₀ y : M) :
    (W.oddModeKernelTerm g k φ y₀ y).comp (W.oddProj y) = W.oddModeKernelTerm g k φ y₀ y := by
  ext e
  change (W.oddPairCovec g φ y) (W.oddProj y e) • (k • W.oddPairVec φ y₀) =
    (W.oddPairCovec g φ y) e • (k • W.oddPairVec φ y₀)
  rw [← ContinuousLinearMap.comp_apply, oddPairCovec_comp_oddProj]

theorem modeKernelSeries_comp_evenProj {ι : Type*} (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (p q : ℝ × M) :
    (W.modeKernelSeries g k φ p q).comp (W.evenProj q.2) = W.modeKernelSeries g k φ p q := by
  let Φ : (EvenFibre W.n →L[ℝ] EvenFibre W.n) →L[ℝ] (EvenFibre W.n →L[ℝ] EvenFibre W.n) :=
    (ContinuousLinearMap.compL ℝ (EvenFibre W.n) (EvenFibre W.n) (EvenFibre W.n)).flip
      (W.evenProj q.2)
  have hΦ : ∀ A, Φ A = A.comp (W.evenProj q.2) := fun A => rfl
  unfold modeKernelSeries
  by_cases hs : Summable fun i => W.modeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2
  · rw [← hΦ, Φ.map_tsum hs]
    exact tsum_congr fun i => modeKernelTerm_comp_evenProj W g _ _ _ _
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

theorem oddModeKernelSeries_comp_oddProj {ι : Type*} (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (p q : ℝ × M) :
    (W.oddModeKernelSeries g k φ p q).comp (W.oddProj q.2) = W.oddModeKernelSeries g k φ p q := by
  let Φ : (OddFibre W.n →L[ℝ] OddFibre W.n) →L[ℝ] (OddFibre W.n →L[ℝ] OddFibre W.n) :=
    (ContinuousLinearMap.compL ℝ (OddFibre W.n) (OddFibre W.n) (OddFibre W.n)).flip
      (W.oddProj q.2)
  have hΦ : ∀ A, Φ A = A.comp (W.oddProj q.2) := fun A => rfl
  unfold oddModeKernelSeries
  by_cases hs : Summable fun i => W.oddModeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2
  · rw [← hΦ, Φ.map_tsum hs]
    exact tsum_congr fun i => oddModeKernelTerm_comp_oddProj W g _ _ _ _
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

end Data
end Whitney

/-! ### `Extr⁺ ∘ Emb⁺` is the slice projection (APS step A2.4, traces)

At a neck point (with `σ ∘ c = id` near `σ x`), the slices of `Emb⁺_x (e, o)` are `(e, o) ∘ Π_y`,
`Π_y = J_y ∘ P_y`: `L ∘ N_s = Π_y` and `θ ∘ N_s = 0`, so the `θ ∧ ·` terms have no slices. -/

namespace Collar

section ExtrEmb

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)
  {S : Set (Y × ℝ)} (hS : IsOpen S) (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσc : ∀ p ∈ S, σ (c p) = p) (hcT : ∀ p ∈ S, c p ∈ T)
  {x : M} (hxS : σ x ∈ S) (hcx : c (σ x) = x)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- `dσ ∘ dc = id` along the neck, read through `P^M`. -/
private theorem ee_dσ_dc (z : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ x
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x) z) = z := by
  have hcd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x) :=
    (hc.contMDiffAt (hS.mem_nhds hxS)).mdifferentiableAt (by simp)
  have hxT : x ∈ T := hcx ▸ hcT _ hxS
  have hσd : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ (c (σ x)) := by
    rw [hcx]; exact (hσ.contMDiffAt (hT.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hid : mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (σ ∘ c) (σ x) =
      ContinuousLinearMap.id ℝ _ := by
    have hev : σ ∘ c =ᶠ[𝓝 (σ x)] id :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds hxS) fun p hp => hσc p hp
    rw [hev.mfderiv_eq, mfderiv_id]
    ext v
    rfl
  have h := mfderiv_comp (σ x) hσd hcd
  rw [hid] at h
  have h' := DFunLike.congr_fun h z
  rw [hcx] at h'
  exact h'.symm

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- `L ∘ N_s = J_y ∘ P_y`. -/
theorem mapCoord_fst_neckSpace (v : EuclideanSpace ℝ (Fin WY.n)) :
    WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x (Whitney.neckSpace WY WM c (σ x) v) =
      WY.J (σ x).1 (WY.P (σ x).1 v) := by
  have hxT : x ∈ T := hcx ▸ hcT _ hxS
  have hσd : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ x :=
    (hσ.contMDiffAt (hT.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt 𝓘(ℝ, EM) (𝓡 3) (Prod.fst ∘ σ) x :=
    (mdifferentiableAt_fst).comp x hσd
  have he : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin WY.n)) WY.e ((Prod.fst ∘ σ) x) :=
    (WY.smooth_e _).mdifferentiableAt (by simp)
  have hP := Whitney.P_neckSpace WY WM c hS hc hxS v
  rw [hcx] at hP
  have k1 := DFunLike.congr_fun (mfderiv_comp x he hfst)
    (WM.P x (Whitney.neckSpace WY WM c (σ x) v))
  have k2 := DFunLike.congr_fun (mfderiv_comp x (mdifferentiableAt_fst (x := σ x)) hσd)
    (WM.P x (Whitney.neckSpace WY WM c (σ x) v))
  have k3 := ee_dσ_dc c σ hS hc hT hσ hσc hcT hxS hcx (WY.P (σ x).1 v, 0)
  refine k1.trans ?_
  refine congrArg (WY.J (σ x).1) (k2.trans ?_)
  rw [hP, mfderiv_fst]
  change (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ x
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x) (WY.P (σ x).1 v, 0))).1 = _
  rw [k3]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- `θ ∘ N_s = 0`. -/
theorem mapCoord_snd_neckSpace (v : EuclideanSpace ℝ (Fin WY.n)) :
    WM.mapCoord (Prod.snd ∘ σ) x (Whitney.neckSpace WY WM c (σ x) v) = 0 := by
  have hxT : x ∈ T := hcx ▸ hcT _ hxS
  have hσd : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ x :=
    (hσ.contMDiffAt (hT.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hP := Whitney.P_neckSpace WY WM c hS hc hxS v
  rw [hcx] at hP
  have k2 := DFunLike.congr_fun (mfderiv_comp x (mdifferentiableAt_snd (x := σ x)) hσd)
    (WM.P x (Whitney.neckSpace WY WM c (σ x) v))
  have k3 := ee_dσ_dc c σ hS hc hT hσ hσc hcT hxS hcx (WY.P (σ x).1 v, 0)
  refine k2.trans ?_
  rw [hP, mfderiv_snd]
  change (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) σ x
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (σ x) (WY.P (σ x).1 v, 0))).2 = 0
  rw [k3]

end ExtrEmb

end Collar

/-! #### `Extr⁺ ∘ Emb⁺` and the diagonal trace of the transported kernel -/

namespace Collar

theorem uncurryFin_smulRight_comp_eq_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (θ : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] ℝ)
    (A : W →L[ℝ] V) (hA : ∀ w, θ (A w) = 0) :
    (ContinuousAlternatingMap.uncurryFin (θ.smulRight β)).compContinuousLinearMap A = 0 := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.uncurryFin_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (-1 : ℤ) ^ (i : ℕ) • (θ (A (v i)) • β (i.removeNth (fun j => A (v j)))) = 0
  rw [hA, zero_smul, smul_zero]

section ExtrEmbPlus

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)
  {S : Set (Y × ℝ)} (hS : IsOpen S) (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσc : ∀ p ∈ S, σ (c p) = p) (hcT : ∀ p ∈ S, c p ∈ T)
  {x : M} (hxS : σ x ∈ S) (hcx : c (σ x) = x)

private theorem ee_comp_comp {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {k : ℕ}
    (a : V₃ [⋀^Fin k]→L[ℝ] ℝ) (B : V₂ →L[ℝ] V₃) (A : V₁ →L[ℝ] V₂) :
    (a.compContinuousLinearMap B).compContinuousLinearMap A = a.compContinuousLinearMap (B.comp A) := by
  ext v
  rfl

private theorem ee_add_comp {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {k : ℕ}
    (a b : V₂ [⋀^Fin k]→L[ℝ] ℝ) (A : V₁ →L[ℝ] V₂) :
    (a + b).compContinuousLinearMap A = a.compContinuousLinearMap A + b.compContinuousLinearMap A := by
  ext v
  rfl

private theorem ee_neg_comp {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {k : ℕ}
    (a : V₂ [⋀^Fin k]→L[ℝ] ℝ) (A : V₁ →L[ℝ] V₂) :
    (-a).compContinuousLinearMap A = -a.compContinuousLinearMap A := by
  ext v
  rfl

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
private theorem ee_LN :
    (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x).comp (Whitney.neckSpace WY WM c (σ x)) =
      (WY.J (σ x).1).comp (WY.P (σ x).1) := by
  ext1 v
  exact mapCoord_fst_neckSpace WY WM c σ hS hc hT hσ hσc hcT hxS hcx v

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- **`Extr⁺ ∘ Emb⁺` is the slice projection**, even part. -/
theorem extrEven_embPlus (a₀ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 0]→L[ℝ] ℝ)
    (a₂ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 2]→L[ℝ] ℝ)
    (a₁ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 1]→L[ℝ] ℝ)
    (a₃ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 3]→L[ℝ] ℝ) :
    extrEven WY WM c (σ x) (embPlus WY WM h oY σ x
      (Whitney.Data.EvenFibre.mk a₀ a₂, Whitney.Data.OddFibre.mk a₁ a₃)) =
      WY.evenProj (σ x).1 (Whitney.Data.EvenFibre.mk a₀ a₂) := by
  have hθ := mapCoord_snd_neckSpace WY WM c σ hS hc hT hσ hσc hcT hxS hcx
  rw [extrEven_apply, embPlus_apply]
  simp only [Whitney.FormFibre4.pr₀_mk, Whitney.FormFibre4.pr₂_mk]
  rw [ee_comp_comp, ee_LN WY WM c σ hS hc hT hσ hσc hcT hxS hcx, ee_add_comp, ee_comp_comp,
    ee_LN WY WM c σ hS hc hT hσ hσc hcT hxS hcx,
    uncurryFin_smulRight_comp_eq_zero _ _ _ hθ, add_zero]
  rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- **`Extr⁺ ∘ Emb⁺` is the slice projection**, odd part. -/
theorem extrOdd_embPlus (a₀ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 0]→L[ℝ] ℝ)
    (a₂ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 2]→L[ℝ] ℝ)
    (a₁ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 1]→L[ℝ] ℝ)
    (a₃ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 3]→L[ℝ] ℝ) :
    extrOdd WY WM c (σ x) (embPlus WY WM h oY σ x
      (Whitney.Data.EvenFibre.mk a₀ a₂, Whitney.Data.OddFibre.mk a₁ a₃)) =
      WY.oddProj (σ x).1 (Whitney.Data.OddFibre.mk a₁ a₃) := by
  have hθ := mapCoord_snd_neckSpace WY WM c σ hS hc hT hσ hσc hcT hxS hcx
  rw [extrOdd_apply, embPlus_apply]
  simp only [Whitney.FormFibre4.pr₁_mk, Whitney.FormFibre4.pr₃_mk]
  rw [ee_add_comp, ee_comp_comp, ee_LN WY WM c σ hS hc hT hσ hσc hcT hxS hcx,
    uncurryFin_smulRight_comp_eq_zero _ _ _ hθ, add_zero, ee_add_comp, ee_neg_comp, ee_comp_comp,
    ee_LN WY WM c σ hS hc hT hσ hσc hcT hxS hcx, uncurryFin_smulRight_comp_eq_zero _ _ _ hθ,
    add_zero, neg_neg]
  rfl

end ExtrEmbPlus

end Collar

/-! #### The diagonal trace of the transported cylinder kernel

Since `Extr⁺ ∘ Emb⁺` is the slice projection and the cylinder kernels at `(q, q)` do not see it,
`tr K̃_t(x, x) = tr K^ev_t(q, q) + tr K^odd_t(q, q)` with `q = (u, y)` the cylinder point of `x`. -/

namespace Collar

section TraceCylKernel4
open SpectralEta

private local instance tcFinAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

private local instance tcFinEven (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

private local instance tcFinOdd (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

private local instance tcFinForm (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)
  {S : Set (Y × ℝ)} (hS : IsOpen S) (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {T : Set M} (hT : IsOpen T) (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσc : ∀ p ∈ S, σ (c p) = p) (hcT : ∀ p ∈ S, c p ∈ T)
  {x : M} (hxS : σ x ∈ S) (hcx : c (σ x) = x)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- `Extr⁺_{σx} ∘ Emb⁺_x` is the slice projection `evenProj ⊕ oddProj`. -/
theorem extr_comp_embPlus :
    ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x))).comp (embPlus WY WM h oY σ x) =
      (WY.evenProj (σ x).1).prodMap (WY.oddProj (σ x).1) := by
  refine ContinuousLinearMap.ext fun e => ?_
  have he : e = (Whitney.Data.EvenFibre.mk (Whitney.Data.EvenFibre.fst WY.n e.1)
      (Whitney.Data.EvenFibre.snd WY.n e.1), Whitney.Data.OddFibre.mk
        (Whitney.Data.OddFibre.fst WY.n e.2) (Whitney.Data.OddFibre.snd WY.n e.2)) := rfl
  rw [he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    extrEven_embPlus WY WM h oY c σ hS hc hT hσ hσc hcT hxS hcx,
    extrOdd_embPlus WY WM h oY c σ hS hc hT hσ hσc hcT hxS hcx]
  rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hT hσ hσc hcT hxS hcx in
/-- **Diagonal trace of the transported cylinder kernel**:
`tr K̃_t(x, x) = tr K^ev_t(q, q) + tr K^odd_t(q, q)`. -/
theorem trace_cylKernel4 (t : ℝ) :
    LinearMap.trace ℝ (Whitney.FormFibre4 WM.n) (cylKernel4 WY WM h oY c σ t x x).toLinearMap =
      LinearMap.trace ℝ (Whitney.Data.EvenFibre WY.n)
          (apsCylinderKernel WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap +
        LinearMap.trace ℝ (Whitney.Data.OddFibre WY.n)
          (apsCylinderKernelOdd WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap := by
  have hEE := extr_comp_embPlus WY WM h oY c σ hS hc hT hσ hσc hcT hxS hcx
  have hcomm := LinearMap.trace_comp_comm' (R := ℝ)
    ((cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap
    (embPlus WY WM h oY σ x).toLinearMap
  have hK : (cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((WY.evenProj (σ x).1).prodMap (WY.oddProj (σ x).1)) =
      cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x) := by
    have he : (WY.modeKernelSeries h (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
        (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x)).comp (WY.evenProj (σ x).1) =
        WY.modeKernelSeries h (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
          (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x) :=
      WY.modeKernelSeries_comp_evenProj h
        (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
        (evenSigForm h oY) (cylPoint σ x) (cylPoint σ x)
    have ho : (WY.oddModeKernelSeries h (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
        (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x)).comp
          (WY.oddProj (σ x).1) =
        WY.oddModeKernelSeries h (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
          (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x) :=
      WY.oddModeKernelSeries_comp_oddProj h
        (fun i => apsHeatKernel (evenSigEigenvalue h oY i) t)
        (fun i => evenOddStar h oY (evenSigForm h oY i)) (cylPoint σ x) (cylPoint σ x)
    refine ContinuousLinearMap.ext fun e => ?_
    change ((apsCylinderKernel WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
        (WY.evenProj (σ x).1) e.1, (apsCylinderKernelOdd WY h oY t (cylPoint σ x)
          (cylPoint σ x)).comp (WY.oddProj (σ x).1) e.2) = _
    unfold apsCylinderKernel apsCylinderKernelOdd
    rw [he, ho]
    rfl
  have h1 : (cylKernel4 WY WM h oY c σ t x x).toLinearMap =
      (embPlus WY WM h oY σ x).toLinearMap ∘ₗ ((cylBlock WY h oY t (cylPoint σ x)
        (cylPoint σ x)).comp ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap :=
    rfl
  have h2 : ((cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).toLinearMap ∘ₗ
        (embPlus WY WM h oY σ x).toLinearMap =
      (cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x)).toLinearMap := by
    change (((cylBlock WY h oY t (cylPoint σ x) (cylPoint σ x)).comp
      ((extrEven WY WM c (σ x)).prod (extrOdd WY WM c (σ x)))).comp
        (embPlus WY WM h oY σ x)).toLinearMap = _
    rw [ContinuousLinearMap.comp_assoc, hEE, hK]
  rw [h1, hcomm, h2]
  exact LinearMap.trace_prodMap' _ _

end TraceCylKernel4

end Collar

/-! #### Neck hypotheses from a partial diffeomorphism

All hypotheses on the neck `c` and its local inverse `σ` used above (open domains, smoothness, the two
inverse identities, mapping properties) hold for `c` a partial diffeomorphism `Y × ℝ ⇢ M`,
`σ = c.symm`, `S = c.source`, `T = c.target` — the product-neck data of `ProductNeckDomain`. -/

namespace Collar

theorem neckHypotheses_of_partialDiffeomorph {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞) :
    IsOpen c.source ∧ ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c c.source ∧
      IsOpen c.target ∧ ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target ∧
      (∀ p ∈ c.source, c.symm (c p) = p) ∧ (∀ p ∈ c.source, c p ∈ c.target) ∧
      (∀ x ∈ c.target, c.symm x ∈ c.source) ∧ (∀ x ∈ c.target, c (c.symm x) = x) :=
  ⟨c.open_source, c.contMDiffOn, c.open_target, c.symm.contMDiffOn,
    fun _ hp => c.toPartialEquiv.left_inv hp, fun _ hp => c.toPartialEquiv.map_source hp,
    fun _ hx => c.toPartialEquiv.map_target hx, fun _ hx => c.toPartialEquiv.right_inv hx⟩

end Collar

end IndexTheory
