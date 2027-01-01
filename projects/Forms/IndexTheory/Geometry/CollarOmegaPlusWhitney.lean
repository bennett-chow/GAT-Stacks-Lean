import IndexTheory.Geometry.CollarOmegaPlus
import IndexTheory.Geometry.WhitneyMapCoord
import IndexTheory.Geometry.WhitneyFormOperator
import IndexTheory.Geometry.WhitneyFormFibre4
import IndexTheory.Geometry.APSCylinderWhitneyKernel

/-!
# The collar identification of the positive signature complex in Whitney coordinates

Slice and normal parts along the neck in Whitney coordinates, the extraction map from the
positive part of the signature complex to the even and odd boundary fibres, the embedding back,
and the identity `Emb⁺ ∘ Extr⁺ = id` on `Ω⁺` at isometric orientation-preserving neck points.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### The collar identification on `Ω⁺` in Whitney coordinates (APS step A2.4(a))

For `φ ∈ Ω⁺(M)` and a point `x = c(y, t)` of an isometric, orientation-preserving neck with local
inverse `σ`, write `γₖ = ι^M_x φₖ(x)` and `xₖ = γₖ ∘ N_s` (its slice in `Y`-Whitney coordinates).
Then each `γₖ` is recovered from the slices by the embedding `Emb⁺`:
`γ₀ = x₀ ∘ L`, `γ₁ = x₁ ∘ L + θ ∧ ((-⋆ x₃) ∘ L)`, `γ₂ = x₂ ∘ L + θ ∧ ((⋆ x₂) ∘ L)`,
`γ₃ = x₃ ∘ L + θ ∧ ((⋆ x₁) ∘ L)`, `γ₄ = x₄ ∘ L + θ ∧ ((-⋆ x₀) ∘ L)`,
with `L = d(e_Y ∘ pr₁ ∘ σ) ∘ P^M`, `θ = d(pr₂ ∘ σ) ∘ P^M`, `θ ∧ · = uncurryFin (θ.smulRight ·)` and
`⋆ = opCoord` of the three-dimensional Hodge stars. This is `Emb⁺ ∘ Extr⁺ = id` on `ι^M(Ω⁺)`. -/

namespace Collar

section WhitneyOmegaPlus

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : Y × ℝ → M) {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {y : Y} {t : ℝ} {x : M} (hp : (y, t) ∈ S) (hx : c (y, t) = x)
  (L : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, EM) x)
  (hLc : ∀ v, L v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (y, t) v)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hp hx hLc in
/-- The slice of `ι^M α` along the neck is `ι^Y` of the tangential part of `α ∘ L`. -/
theorem neck_slice_eq {k : ℕ} (α : EM [⋀^Fin k]→L[ℝ] ℝ) :
    (WM.ι k x α).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t)) =
      WY.ι k y (tanPart (pullCov L α)) := by
  ext v
  change α (fun i => WM.P x (Whitney.neckSpace WY WM c (y, t) (v i))) =
    α (fun i => L ((WY.P y (v i), 0)))
  congr 1
  funext i
  have h := Whitney.P_neckSpace WY WM c hS hc hp (v i)
  rw [hx] at h
  exact h.trans (hLc _).symm

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] in
include hS hc hp hx hLc in
/-- The normal part of `ι^M α` along the neck is `ι^Y` of the normal part of `α ∘ L`. -/
theorem neck_normal_eq {k : ℕ} (α : EM [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    ((WM.ι (k + 1) x α).curryLeft (Whitney.neckTime WY WM c (y, t))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y, t)) =
      WY.ι k y (norPart (pullCov L α)) := by
  ext v
  change α (fun i => WM.P x (Matrix.vecCons (Whitney.neckTime WY WM c (y, t))
      (fun j => Whitney.neckSpace WY WM c (y, t) (v j)) i)) =
    α (fun i => L (Matrix.vecCons (((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 3) × ℝ) (fun j => ((WY.P y (v j), 0) : EuclideanSpace ℝ (Fin 3) × ℝ)) i))
  congr 1
  funext i
  rw [hLc]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.cons_val_zero]
    have h := Whitney.P_neckTime WY WM c hS hc hp
    rw [hx] at h
    exact h
  · simp only [Matrix.cons_val_succ]
    have h := Whitney.P_neckSpace WY WM c hS hc hp (v j)
    rw [hx] at h
    exact h

omit [T2Space Y] in
/-- A pointwise form operator applied to a Whitney vector `ι_y a` gives `ι_y` of its pointwise
action on `a`. -/
theorem opCoord_ι_of_pointwise {k l : ℕ}
    (Sop : DifferentialForm (𝓡 3) Y k →ₗ[ℝ] DifferentialForm (𝓡 3) Y l)
    (F : (EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) → (EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] ℝ))
    (hS : ∀ α : DifferentialForm (𝓡 3) Y k, Sop α y = F (α y))
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) :
    WY.opCoord Sop y (WY.ι k y a) = WY.ι l y (F a) := by
  rw [Whitney.Data.opCoord_apply]
  unfold Whitney.Data.formVec
  rw [hS, Whitney.Data.constForm_apply, Whitney.Data.ρ_ι]

variable (σ : M → Y × ℝ) {T : Set M} (hT : IsOpen T)
  (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S) (hcσ : ∀ z ∈ T, c (σ z) = z) (hxT : x ∈ T) (hσx : σ x = (y, t))
  (hL : ∀ v w, g.inner x (L v) (L w) = (productMetric h).inner ((y, t) : Y × ℝ) v w)
  (ho : Orientation.map (Fin 4) L.toLinearEquiv
    ((timeFirstOrientation h oY).orientation ((y, t) : Y × ℝ)) = o.orientation x)

include hS hc hp hx hLc hT hσ hσS hcσ hxT hσx hL ho in
/-- **`Emb⁺ ∘ Extr⁺ = id`, degree two**: `γ₂ = x₂ ∘ L + θ ∧ ((⋆ x₂) ∘ L)`. -/
theorem omegaPlus_reconstruct_two {φ₂ : DifferentialForm 𝓘(ℝ, EM) M 2}
    (hφ : metricHodgeStarTwoForm g o φ₂ = φ₂) :
    WM.ι 2 x (φ₂ x) =
      ((WM.ι 2 x (φ₂ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
        ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((WY.opCoord (metricHodgeStar3Two h oY).toLinearMap y
            ((WM.ι 2 x (φ₂ x)).compContinuousLinearMap
              (Whitney.neckSpace WY WM c (y, t)))).compContinuousLinearMap
                (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))) := by
  have hrec := Whitney.neck_reconstruct WY WM c σ hS hT hc hσ hσS hcσ hxT (k := 1) (φ₂ x)
  rw [hσx] at hrec
  have hn := neck_normal_eq WY WM c hS hc hp hx L hLc (k := 1) (φ₂ x)
  have hs := neck_slice_eq WY WM c hS hc hp hx L hLc (φ₂ x)
  have hR := norPart_two_of_plus WY h oY g o L hL ho hφ
  rw [hn, hR, ← opCoord_ι_of_pointwise WY (metricHodgeStar3Two h oY).toLinearMap
    (metricHodgeStarAt (k := 2) (l := 1) rfl h oY y) (fun α => rfl), ← hs] at hrec
  exact hrec

include hS hc hp hx hLc hT hσ hσS hcσ hxT hσx hL ho in
/-- **`Emb⁺ ∘ Extr⁺ = id`, degree three**: `γ₃ = x₃' ∘ L + θ ∧ ((⋆ x₁) ∘ L)` (`x₃' = γ₃ ∘ N_s`). -/
theorem omegaPlus_reconstruct_three {φ₁ : DifferentialForm 𝓘(ℝ, EM) M 1}
    {φ₃ : DifferentialForm 𝓘(ℝ, EM) M 3} (hφ : -metricHodgeStarOneForm g o φ₁ = φ₃) :
    WM.ι 3 x (φ₃ x) =
      ((WM.ι 3 x (φ₃ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
        ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((WY.opCoord (metricHodgeStar3One h oY).toLinearMap y
            ((WM.ι 1 x (φ₁ x)).compContinuousLinearMap
              (Whitney.neckSpace WY WM c (y, t)))).compContinuousLinearMap
                (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))) := by
  have hrec := Whitney.neck_reconstruct WY WM c σ hS hT hc hσ hσS hcσ hxT (k := 2) (φ₃ x)
  rw [hσx] at hrec
  have hn := neck_normal_eq WY WM c hS hc hp hx L hLc (k := 2) (φ₃ x)
  have hs := neck_slice_eq WY WM c hS hc hp hx L hLc (φ₁ x)
  have hR := norPart_three_of_plus WY h oY g o L hL ho hφ
  rw [hn, hR, ← opCoord_ι_of_pointwise WY (metricHodgeStar3One h oY).toLinearMap
    (metricHodgeStarAt (k := 1) (l := 2) rfl h oY y) (fun α => rfl), ← hs] at hrec
  exact hrec

include hS hc hp hx hLc hT hσ hσS hcσ hxT hσx hL ho in
/-- **`Emb⁺ ∘ Extr⁺ = id`, degree one**: `γ₁ = x₁ ∘ L + θ ∧ ((-⋆ x₃') ∘ L)` (`x₃' = γ₃ ∘ N_s`). -/
theorem omegaPlus_reconstruct_one {φ₁ : DifferentialForm 𝓘(ℝ, EM) M 1}
    {φ₃ : DifferentialForm 𝓘(ℝ, EM) M 3} (hφ : metricHodgeStarThreeForm g o φ₃ = φ₁) :
    WM.ι 1 x (φ₁ x) =
      ((WM.ι 1 x (φ₁ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
        ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((WY.opCoord (-(metricHodgeStar3Three h oY).toLinearMap) y
            ((WM.ι 3 x (φ₃ x)).compContinuousLinearMap
              (Whitney.neckSpace WY WM c (y, t)))).compContinuousLinearMap
                (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))) := by
  have hrec := Whitney.neck_reconstruct WY WM c σ hS hT hc hσ hσS hcσ hxT (k := 0) (φ₁ x)
  rw [hσx] at hrec
  have hn := neck_normal_eq WY WM c hS hc hp hx L hLc (k := 0) (φ₁ x)
  have hs := neck_slice_eq WY WM c hS hc hp hx L hLc (φ₃ x)
  have hR := norPart_one_of_plus WY h oY g o L hL ho hφ
  have hpt : ∀ α : DifferentialForm (𝓡 3) Y 3, (-(metricHodgeStar3Three h oY).toLinearMap) α y =
      -(metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (α y) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) := fun α => by
    ext v
    change (-1 : ℝ) * metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (α y) v =
      -(metricHodgeStarAt (k := 3) (l := 0) rfl h oY y (α y) v)
    ring
  rw [hn, hR, ← opCoord_ι_of_pointwise WY (-(metricHodgeStar3Three h oY).toLinearMap)
    (fun a => -(metricHodgeStarAt (k := 3) (l := 0) rfl h oY y a :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ)) hpt, ← hs] at hrec
  exact hrec

include hS hc hp hx hLc hT hσ hσS hcσ hxT hσx hL ho in
/-- **`Emb⁺ ∘ Extr⁺ = id`, degree four**: `γ₄ = x₄ ∘ L + θ ∧ ((-⋆ x₀) ∘ L)` (the slice `x₄` of a
four-form vanishes). -/
theorem omegaPlus_reconstruct_four {φ₀ : DifferentialForm 𝓘(ℝ, EM) M 0}
    {φ₄ : DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : -metricHodgeStarZeroForm4 g o φ₀ = φ₄) :
    WM.ι 4 x (φ₄ x) =
      ((WM.ι 4 x (φ₄ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
        ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((WY.opCoord (-(metricHodgeStar3Zero h oY).toLinearMap) y
            ((WM.ι 0 x (φ₀ x)).compContinuousLinearMap
              (Whitney.neckSpace WY WM c (y, t)))).compContinuousLinearMap
                (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))) := by
  have hrec := Whitney.neck_reconstruct WY WM c σ hS hT hc hσ hσS hcσ hxT (k := 3) (φ₄ x)
  rw [hσx] at hrec
  have hn := neck_normal_eq WY WM c hS hc hp hx L hLc (k := 3) (φ₄ x)
  have hs := neck_slice_eq WY WM c hS hc hp hx L hLc (φ₀ x)
  have hR := norPart_four_of_plus WY h oY g o L hL ho hφ
  have hpt : ∀ α : DifferentialForm (𝓡 3) Y 0, (-(metricHodgeStar3Zero h oY).toLinearMap) α y =
      -(metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (α y) :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) := fun α => by
    ext v
    change (-1 : ℝ) * metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (α y) v =
      -(metricHodgeStarAt (k := 0) (l := 3) rfl h oY y (α y) v)
    ring
  rw [hn, hR, ← opCoord_ι_of_pointwise WY (-(metricHodgeStar3Zero h oY).toLinearMap)
    (fun a => -(metricHodgeStarAt (k := 0) (l := 3) rfl h oY y a :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)) hpt, ← hs] at hrec
  exact hrec

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [FiniteDimensional ℝ EM] in
/-- **`Emb⁺ ∘ Extr⁺ = id`, degree zero**: `γ₀ = x₀ ∘ L`. -/
theorem omegaPlus_reconstruct_zero (φ₀ : DifferentialForm 𝓘(ℝ, EM) M 0) :
    WM.ι 0 x (φ₀ x) =
      ((WM.ι 0 x (φ₀ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact i.elim0

end WhitneyOmegaPlus

end Collar

/-! ### The collar maps `Extr⁺`, `Emb⁺` in Whitney coordinates (APS step A2.4(a))

`Extr⁺_p : Λ•V_M* → (Λ⁰ ⊕ Λ²)V_Y* × (Λ¹ ⊕ Λ³)V_Y*` takes the slices `(γ₀, γ₂ | γ₁, -γ₃) ∘ N_s(p)`,
and `Emb⁺_x` rebuilds the `Ω⁺` covector from the slices `x = (x₀, x₂ | x₁, x₃)`:
`(x₀∘L, x₁∘L + θ∧(⋆x₃∘L), x₂∘L + θ∧(⋆x₂∘L), -x₃∘L + θ∧(⋆x₁∘L), θ∧(-⋆x₀∘L))`.
On `ι^M(Ω⁺)` at a neck point, `Emb⁺_x ∘ Extr⁺_{σ x} = id`. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

theorem opCoord_neg {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l) (y : M)
    (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.opCoord (-S) y β = -W.opCoord S y β := by
  rw [opCoord_apply, opCoord_apply, LinearMap.neg_apply]
  unfold formVec
  ext v
  change (-1 : ℝ) * ((S (W.constForm k β)) y) (fun i => W.P y (v i)) =
    -(((S (W.constForm k β)) y) (fun i => W.P y (v i)))
  ring

end Data
end Whitney

namespace Collar

section CollarMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : Y × ℝ → M) (σ : M → Y × ℝ)

/-- Precomposition `β ↦ β ∘ A` on `k`-covectors. -/
abbrev pre {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] (k : ℕ) (A : V₁ →L[ℝ] V₂) :
    V₂ [⋀^Fin k]→L[ℝ] ℝ →L[ℝ] V₁ [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM A

/-- The even slices `(γ₀, γ₂) ∘ N_s(p)`. -/
def extrEven (p : Y × ℝ) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.Data.EvenFibre WY.n :=
  ((pre 0 (Whitney.neckSpace WY WM c p)).comp Whitney.FormFibre4.pr₀).prod
    ((pre 2 (Whitney.neckSpace WY WM c p)).comp Whitney.FormFibre4.pr₂)

/-- The odd slices `(γ₁, -γ₃) ∘ N_s(p)`. -/
def extrOdd (p : Y × ℝ) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.Data.OddFibre WY.n :=
  ((pre 1 (Whitney.neckSpace WY WM c p)).comp Whitney.FormFibre4.pr₁).prod
    (-((pre 3 (Whitney.neckSpace WY WM c p)).comp Whitney.FormFibre4.pr₃))

/-- The collar embedding `Emb⁺_x` of slices into four-dimensional Whitney covectors. -/
def embPlus (x : M) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  let L := WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x
  let θ := WM.mapCoord (Prod.snd ∘ σ) x
  let y := (σ x).1
  let e₀ := (Whitney.Data.EvenFibre.fst WY.n).comp (ContinuousLinearMap.fst ℝ _ _)
  let e₂ := (Whitney.Data.EvenFibre.snd WY.n).comp (ContinuousLinearMap.fst ℝ _ _)
  let o₁ := (Whitney.Data.OddFibre.fst WY.n).comp (ContinuousLinearMap.snd ℝ _ _)
  let o₃ := (Whitney.Data.OddFibre.snd WY.n).comp (ContinuousLinearMap.snd ℝ _ _)
  Whitney.FormFibre4.mkL
    ((pre 0 L).comp e₀)
    ((pre 1 L).comp o₁ + (Whitney.wedgeCoord 0 θ).comp ((pre 0 L).comp
      ((WY.opCoord (metricHodgeStar3Three h oY).toLinearMap y).comp o₃)))
    ((pre 2 L).comp e₂ + (Whitney.wedgeCoord 1 θ).comp ((pre 1 L).comp
      ((WY.opCoord (metricHodgeStar3Two h oY).toLinearMap y).comp e₂)))
    (-((pre 3 L).comp o₃) + (Whitney.wedgeCoord 2 θ).comp ((pre 2 L).comp
      ((WY.opCoord (metricHodgeStar3One h oY).toLinearMap y).comp o₁)))
    ((Whitney.wedgeCoord 3 θ).comp ((pre 3 L).comp
      ((WY.opCoord (-(metricHodgeStar3Zero h oY).toLinearMap) y).comp e₀)))

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem extrEven_apply (p : Y × ℝ) (v : Whitney.FormFibre4 WM.n) :
    extrEven WY WM c p v = Whitney.Data.EvenFibre.mk
      ((Whitney.FormFibre4.pr₀ v).compContinuousLinearMap (Whitney.neckSpace WY WM c p))
      ((Whitney.FormFibre4.pr₂ v).compContinuousLinearMap (Whitney.neckSpace WY WM c p)) := rfl

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem extrOdd_apply (p : Y × ℝ) (v : Whitney.FormFibre4 WM.n) :
    extrOdd WY WM c p v = Whitney.Data.OddFibre.mk
      ((Whitney.FormFibre4.pr₁ v).compContinuousLinearMap (Whitney.neckSpace WY WM c p))
      (-(Whitney.FormFibre4.pr₃ v).compContinuousLinearMap (Whitney.neckSpace WY WM c p)) := rfl

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem embPlus_apply (x : M) (a₀ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 0]→L[ℝ] ℝ)
    (a₂ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 2]→L[ℝ] ℝ)
    (a₁ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 1]→L[ℝ] ℝ)
    (a₃ : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 3]→L[ℝ] ℝ) :
    embPlus WY WM h oY σ x (Whitney.Data.EvenFibre.mk a₀ a₂, Whitney.Data.OddFibre.mk a₁ a₃) =
      Whitney.FormFibre4.mk
        (a₀.compContinuousLinearMap (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))
        (a₁.compContinuousLinearMap (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
          ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
            ((WY.opCoord (metricHodgeStar3Three h oY).toLinearMap (σ x).1 a₃).compContinuousLinearMap
              (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))))
        (a₂.compContinuousLinearMap (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
          ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
            ((WY.opCoord (metricHodgeStar3Two h oY).toLinearMap (σ x).1 a₂).compContinuousLinearMap
              (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))))
        (-a₃.compContinuousLinearMap (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) +
          ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
            ((WY.opCoord (metricHodgeStar3One h oY).toLinearMap (σ x).1 a₁).compContinuousLinearMap
              (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x))))
        (ContinuousAlternatingMap.uncurryFin ((WM.mapCoord (Prod.snd ∘ σ) x).smulRight
          ((WY.opCoord (-(metricHodgeStar3Zero h oY).toLinearMap) (σ x).1 a₀).compContinuousLinearMap
            (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x)))) := rfl

/-- The four-dimensional Whitney covectors of a form tuple at `z`. -/
def formVec4
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
        DifferentialForm 𝓘(ℝ, EM) M 4) (z : M) : Whitney.FormFibre4 WM.n :=
  Whitney.FormFibre4.mk (WM.ι 0 z (φ.1 z)) (WM.ι 1 z (φ.2.1 z)) (WM.ι 2 z (φ.2.2.1 z))
    (WM.ι 3 z (φ.2.2.2.1 z)) (WM.ι 4 z (φ.2.2.2.2 z))

end CollarMaps

end Collar

/-! #### `Emb⁺ ∘ Extr⁺ = id` on `Ω⁺` -/

namespace Collar

section CollarMapsInverse

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : Y × ℝ → M) {S : Set (Y × ℝ)} (hS : IsOpen S)
  (hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ c S)
  {y : Y} {t : ℝ} {x : M} (hp : (y, t) ∈ S) (hx : c (y, t) = x)
  (L : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, EM) x)
  (hLc : ∀ v, L v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (y, t) v)
  (σ : M → Y × ℝ) {T : Set M} (hT : IsOpen T)
  (hσ : ContMDiffOn 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ σ T)
  (hσS : ∀ z ∈ T, σ z ∈ S) (hcσ : ∀ z ∈ T, c (σ z) = z) (hxT : x ∈ T) (hσx : σ x = (y, t))
  (hL : ∀ v w, g.inner x (L v) (L w) = (productMetric h).inner ((y, t) : Y × ℝ) v w)
  (ho : Orientation.map (Fin 4) L.toLinearEquiv
    ((timeFirstOrientation h oY).orientation ((y, t) : Y × ℝ)) = o.orientation x)

include hS hc hp hx hLc hT hσ hσS hcσ hxT hσx hL ho in
/-- **`Emb⁺_x ∘ Extr⁺_{σ x} = id` on `ι^M(Ω⁺)`** at a point of an isometric,
orientation-preserving neck. -/
theorem embPlus_extr_formVec4
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
        DifferentialForm 𝓘(ℝ, EM) M 4}
    (hφ : φ ∈ (signatureComplex4 g o).plus) :
    embPlus WY WM h oY σ x (extrEven WY WM c (σ x) (formVec4 WM φ x),
      extrOdd WY WM c (σ x) (formVec4 WM φ x)) = formVec4 WM φ x := by
  obtain ⟨φ₀, φ₁, φ₂, φ₃, φ₄⟩ := φ
  rw [mem_signatureComplex4_plus] at hφ
  obtain ⟨-, h1, h2, h3, h4⟩ := hφ
  have r0 := omegaPlus_reconstruct_zero WY WM c (y := y) (t := t) (x := x) σ φ₀
  have r1 := omegaPlus_reconstruct_one WY WM h oY g o c hS hc hp hx L hLc σ hT hσ hσS hcσ hxT
    hσx hL ho h1
  have r2 := omegaPlus_reconstruct_two WY WM h oY g o c hS hc hp hx L hLc σ hT hσ hσS hcσ hxT
    hσx hL ho h2
  have r3 := omegaPlus_reconstruct_three WY WM h oY g o c hS hc hp hx L hLc σ hT hσ hσS hcσ hxT
    hσx hL ho h3
  have r4 := omegaPlus_reconstruct_four WY WM h oY g o c hS hc hp hx L hLc σ hT hσ hσS hcσ hxT
    hσx hL ho h4
  have hs4 := neck_slice_eq WY WM c hS hc hp hx L hLc (φ₄ x)
  rw [alternating_four_eq_zero_of_three (tanPart (pullCov L (φ₄ x))), map_zero] at hs4
  rw [hs4] at r4
  have hz : (0 : EuclideanSpace ℝ (Fin WY.n) [⋀^Fin 4]→L[ℝ] ℝ).compContinuousLinearMap
      (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) = 0 := by
    ext v
    rfl
  rw [hz, zero_add] at r4
  have hneg : WY.opCoord (-(metricHodgeStar3Three h oY).toLinearMap) y
      ((WM.ι 3 x (φ₃ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))) =
      WY.opCoord (metricHodgeStar3Three h oY).toLinearMap y
        (-(WM.ι 3 x (φ₃ x)).compContinuousLinearMap (Whitney.neckSpace WY WM c (y, t))) := by
    rw [map_neg, Whitney.Data.opCoord_neg]
  rw [hneg] at r1
  unfold formVec4
  rw [extrEven_apply, extrOdd_apply, embPlus_apply, hσx]
  simp only [Whitney.FormFibre4.pr₀_mk, Whitney.FormFibre4.pr₁_mk, Whitney.FormFibre4.pr₂_mk,
    Whitney.FormFibre4.pr₃_mk]
  congr 1
  · exact r0.symm
  · exact r1.symm
  · exact r2.symm
  · have hn3 : (-(WM.ι 3 x (φ₃ x)).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
          (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) =
        -((WM.ι 3 x (φ₃ x)).compContinuousLinearMap
          (Whitney.neckSpace WY WM c (y, t))).compContinuousLinearMap
            (WM.mapCoord (WY.e ∘ Prod.fst ∘ σ) x) := by
      ext v
      rfl
    rw [hn3, neg_neg]
    exact r3.symm
  · exact r4.symm

end CollarMapsInverse

end Collar

end IndexTheory
