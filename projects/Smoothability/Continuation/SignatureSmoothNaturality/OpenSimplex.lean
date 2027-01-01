import Continuation.SignatureSmoothNaturality.SimplexMap

/-! Restriction of the original smooth simplices to open subsets and the inverse embedding. -/
noncomputable section
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
namespace SmoothSimplex
variable {k m : ℕ}

/-- A smooth simplex whose image lies in an open subset `U` is a smooth simplex of the open
submanifold `U`. -/
def restrict (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M) (hU : ∀ x, σ.1 x ∈ U) :
    SmoothSimplex I U k := by
  classical
  let p : U := ⟨σ.1 ⟨0, zero_mem_stdSimplexAff k⟩, hU _⟩
  let σ' : (Fin k → ℝ) → U := fun y => if h : σ.extension y ∈ U then ⟨σ.extension y, h⟩ else p
  let W := σ.extensionDomain ∩ σ.extension ⁻¹' U
  have hval : ∀ y ∈ W, ((σ' y : U) : M) = σ.extension y := fun y hy => by
    change ((if h : σ.extension y ∈ U then (⟨σ.extension y, h⟩ : U) else p : U) : M) =
      σ.extension y
    split_ifs with h
    · rfl
    · exact absurd hy.2 h
  refine ⟨fun x => ⟨σ.1 x, hU x⟩, σ', W,
    σ.contMDiffOn_extension.continuousOn.isOpen_inter_preimage σ.isOpen_extensionDomain U.isOpen,
    fun x hx => ⟨σ.stdSimplexAff_subset_extensionDomain hx, ?_⟩, fun y hy => ?_, fun x => ?_⟩
  · change σ.extension (⟨x, hx⟩ : stdSimplexAff k) ∈ U
    rw [σ.extension_apply]
    exact hU _
  · rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact ((σ.contMDiffOn_extension y hy.1).mono Set.inter_subset_left).congr
      (fun z hz => hval z hz) (hval y hy)
  · apply Subtype.ext
    rw [hval x ⟨σ.stdSimplexAff_subset_extensionDomain x.2, by
      change σ.extension x ∈ U
      rw [σ.extension_apply]
      exact hU x⟩]
    exact σ.extension_apply x

theorem restrict_apply (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (x : stdSimplexAff k) : ((σ.restrict U hU).1 x : M) = σ.1 x :=
  rfl

theorem restrict_comp (σ : SmoothSimplex I M k) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) :
    (σ.comp A hA hAΔ).restrict U (fun _ => hU _) = (σ.restrict U hU).comp A hA hAΔ :=
  rfl

theorem restrict_face (σ : SmoothSimplex I M (k + 1)) (U : TopologicalSpace.Opens M)
    (hU : ∀ x, σ.1 x ∈ U) (i : Fin (k + 2)) :
    (σ.face i).restrict U (fun _ => hU _) = (σ.restrict U hU).face i :=
  rfl

end SmoothSimplex

/-- A smooth simplex of an open subset `W`, viewed in `M`. -/
def SmoothSimplex.toAmbient {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k) :
    SmoothSimplex I M k :=
  τ.pushforward Subtype.val contMDiff_subtype_val

theorem SmoothSimplex.toAmbient_apply {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k)
    (x : stdSimplexAff k) : τ.toAmbient.1 x = (τ.1 x : M) :=
  rfl

theorem SmoothSimplex.toAmbient_face {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W (k + 1))
    (i : Fin (k + 2)) : (τ.face i).toAmbient = τ.toAmbient.face i :=
  rfl

theorem SmoothSimplex.toAmbient_mem {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k)
    (x : stdSimplexAff k) : τ.toAmbient.1 x ∈ W :=
  (τ.1 x).2

theorem SmoothSimplex.toAmbient_injective {W : Opens M} {k : ℕ} :
    Function.Injective (SmoothSimplex.toAmbient : SmoothSimplex I W k → SmoothSimplex I M k) := by
  intro τ τ' h
  apply SmoothSimplex.ext
  intro x
  apply Subtype.ext
  have h' := congrArg (fun σ : SmoothSimplex I M k => σ.1 x) h
  exact h'

theorem SmoothSimplex.toAmbient_restrict {W : Opens M} {k : ℕ} (σ : SmoothSimplex I M k)
    (h : ∀ x, σ.1 x ∈ W) : (σ.restrict W h).toAmbient = σ :=
  SmoothSimplex.ext fun _ => rfl

theorem SmoothSimplex.restrict_toAmbient {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k) :
    τ.toAmbient.restrict W τ.toAmbient_mem = τ :=
  SmoothSimplex.toAmbient_injective (τ.toAmbient.toAmbient_restrict _)

/-- Push a smooth simplex of `W'` into a larger open set `W`. -/
def SmoothSimplex.toLarger {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' k) : SmoothSimplex I W k :=
  τ.pushforward (Opens.inclusion hW) (contMDiff_inclusion hW)

theorem SmoothSimplex.toLarger_face {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' (k + 1)) (i : Fin (k + 2)) :
    (τ.face i).toLarger hW = (τ.toLarger hW).face i :=
  rfl

theorem SmoothSimplex.toAmbient_toLarger {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' k) : (τ.toLarger hW).toAmbient = τ.toAmbient :=
  SmoothSimplex.ext fun _ => rfl

end IndexTheory.DeRham
