import IndexTheory.Analysis.ParametrixDiagonalStarTraceIntegral
import IndexTheory.Geometry.WhitneyFormFibre4
import IndexTheory.Geometry.SignatureComplex4

/-!
# The supertrace of a degree-block-diagonal kernel in Whitney coordinates

On the Whitney fibre `FormFibre4 n = Λ⁰ × Λ¹ × Λ² × Λ³ × Λ⁴`, the involution `τ` is block
anti-diagonal (`Λᵖ → Λ⁴⁻ᵖ`), so for a block-diagonal `G̃ = diag(K₀, …, K₄)` only the middle block
contributes: `tr(τ̃ G̃) = tr(τ̃₂ K₂)`. With `τ̃_x` the Whitney form of the signature involution
`τ(a, b, c, e, f) = (−⋆f, ⋆e, ⋆c, −⋆b, −⋆a)` and `K₂ = G̃²(x, x)`, this is `tr(⋆_x G²(x, x))`; in
particular the supertrace `tr(G̃ P̃⁺) − tr(G̃ P̃⁻)` equals `tr(⋆_x G²(x, x))`.
-/

noncomputable section

open Set

namespace IndexTheory

namespace Whitney

namespace FormFibre4

variable {n : ℕ}

/-- The top-degree projection. -/
def pr₄ : FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem pr₄_mk (a₀ a₁ a₂ a₃ a₄) : pr₄ (mk (n := n) a₀ a₁ a₂ a₃ a₄) = a₄ := rfl

/-- Inclusions of the degree components. -/
def inj₀ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] FormFibre4 n :=
  mkL (ContinuousLinearMap.id ℝ _) 0 0 0 0
def inj₁ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] FormFibre4 n :=
  mkL 0 (ContinuousLinearMap.id ℝ _) 0 0 0
def inj₂ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] FormFibre4 n :=
  mkL 0 0 (ContinuousLinearMap.id ℝ _) 0 0
def inj₃ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] FormFibre4 n :=
  mkL 0 0 0 (ContinuousLinearMap.id ℝ _) 0
def inj₄ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] FormFibre4 n :=
  mkL 0 0 0 0 (ContinuousLinearMap.id ℝ _)

@[simp] theorem pr0_inj0 (a) : pr₀ (inj₀ (n := n) a) = a := rfl
@[simp] theorem pr0_inj1 (a) : pr₀ (inj₁ (n := n) a) = 0 := rfl
@[simp] theorem pr0_inj2 (a) : pr₀ (inj₂ (n := n) a) = 0 := rfl
@[simp] theorem pr0_inj3 (a) : pr₀ (inj₃ (n := n) a) = 0 := rfl
@[simp] theorem pr0_inj4 (a) : pr₀ (inj₄ (n := n) a) = 0 := rfl
@[simp] theorem pr1_inj0 (a) : pr₁ (inj₀ (n := n) a) = 0 := rfl
@[simp] theorem pr1_inj1 (a) : pr₁ (inj₁ (n := n) a) = a := rfl
@[simp] theorem pr1_inj2 (a) : pr₁ (inj₂ (n := n) a) = 0 := rfl
@[simp] theorem pr1_inj3 (a) : pr₁ (inj₃ (n := n) a) = 0 := rfl
@[simp] theorem pr1_inj4 (a) : pr₁ (inj₄ (n := n) a) = 0 := rfl
@[simp] theorem pr2_inj0 (a) : pr₂ (inj₀ (n := n) a) = 0 := rfl
@[simp] theorem pr2_inj1 (a) : pr₂ (inj₁ (n := n) a) = 0 := rfl
@[simp] theorem pr2_inj2 (a) : pr₂ (inj₂ (n := n) a) = a := rfl
@[simp] theorem pr2_inj3 (a) : pr₂ (inj₃ (n := n) a) = 0 := rfl
@[simp] theorem pr2_inj4 (a) : pr₂ (inj₄ (n := n) a) = 0 := rfl
@[simp] theorem pr3_inj0 (a) : pr₃ (inj₀ (n := n) a) = 0 := rfl
@[simp] theorem pr3_inj1 (a) : pr₃ (inj₁ (n := n) a) = 0 := rfl
@[simp] theorem pr3_inj2 (a) : pr₃ (inj₂ (n := n) a) = 0 := rfl
@[simp] theorem pr3_inj3 (a) : pr₃ (inj₃ (n := n) a) = a := rfl
@[simp] theorem pr3_inj4 (a) : pr₃ (inj₄ (n := n) a) = 0 := rfl
@[simp] theorem pr4_inj0 (a) : pr₄ (inj₀ (n := n) a) = 0 := rfl
@[simp] theorem pr4_inj1 (a) : pr₄ (inj₁ (n := n) a) = 0 := rfl
@[simp] theorem pr4_inj2 (a) : pr₄ (inj₂ (n := n) a) = 0 := rfl
@[simp] theorem pr4_inj3 (a) : pr₄ (inj₃ (n := n) a) = 0 := rfl
@[simp] theorem pr4_inj4 (a) : pr₄ (inj₄ (n := n) a) = a := rfl

theorem ext_pr {u v : FormFibre4 n} (h0 : pr₀ u = pr₀ v) (h1 : pr₁ u = pr₁ v) (h2 : pr₂ u = pr₂ v)
    (h3 : pr₃ u = pr₃ v) (h4 : pr₄ u = pr₄ v) : u = v := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := u
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := v
  change a₀ = b₀ at h0
  change a₁ = b₁ at h1
  change a₂ = b₂ at h2
  change a₃ = b₃ at h3
  change a₄ = b₄ at h4
  subst h0 h1 h2 h3 h4
  rfl

/-- A degree-block-diagonal operator `diag(K₀, …, K₄)`. -/
def blockDiag (K₀ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ))
    (K₁ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ))
    (K₂ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ))
    (K₃ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ))
    (K₄ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)) :
    FormFibre4 n →L[ℝ] FormFibre4 n :=
  mkL (K₀.comp pr₀) (K₁.comp pr₁) (K₂.comp pr₂) (K₃.comp pr₃) (K₄.comp pr₄)

/-- A degree-reversing (block anti-diagonal) operator with blocks `Sₚ : Λᵖ → Λ⁴⁻ᵖ`. -/
def antiDiag (S₀ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ))
    (S₁ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ))
    (S₂ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ))
    (S₃ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ))
    (S₄ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)) :
    FormFibre4 n →L[ℝ] FormFibre4 n :=
  mkL (S₄.comp pr₄) (S₃.comp pr₃) (S₂.comp pr₂) (S₁.comp pr₁) (S₀.comp pr₀)

private local instance sgFin (n : ℕ) : FiniteDimensional ℝ (FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

/-- `antiDiag S ∘ blockDiag K` as a sum of single blocks. -/
theorem antiDiag_comp_blockDiag (S₀ S₁ S₂ S₃ S₄ K₀ K₁ K₂ K₃ K₄) :
    (antiDiag (n := n) S₀ S₁ S₂ S₃ S₄).comp (blockDiag K₀ K₁ K₂ K₃ K₄) =
      inj₀.comp ((S₄.comp K₄).comp pr₄) + inj₁.comp ((S₃.comp K₃).comp pr₃) +
        inj₂.comp ((S₂.comp K₂).comp pr₂) + inj₃.comp ((S₁.comp K₁).comp pr₁) +
          inj₄.comp ((S₀.comp K₀).comp pr₀) := by
  ext1 v
  refine ext_pr ?_ ?_ ?_ ?_ ?_ <;>
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add,
      pr0_inj0, pr0_inj1, pr0_inj2, pr0_inj3, pr0_inj4, pr1_inj0, pr1_inj1, pr1_inj2, pr1_inj3,
      pr1_inj4, pr2_inj0, pr2_inj1, pr2_inj2, pr2_inj3, pr2_inj4, pr3_inj0, pr3_inj1, pr3_inj2,
      pr3_inj3, pr3_inj4, pr4_inj0, pr4_inj1, pr4_inj2, pr4_inj3, pr4_inj4, add_zero, zero_add] <;>
    rfl

/-- Trace of a single block `inj_q ∘ A ∘ pr_p`. -/
theorem trace_inj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (inj : E →L[ℝ] FormFibre4 n) (B : FormFibre4 n →L[ℝ] E) :
    LinearMap.trace ℝ (FormFibre4 n) (inj.comp B).toLinearMap =
      LinearMap.trace ℝ E (B.comp inj).toLinearMap :=
  LinearMap.trace_comp_comm' B.toLinearMap inj.toLinearMap

/-- **Only the middle block of a degree-reversing ∘ block-diagonal operator has trace.** -/
theorem trace_antiDiag_comp_blockDiag (S₀ S₁ S₂ S₃ S₄ K₀ K₁ K₂ K₃ K₄) :
    LinearMap.trace ℝ (FormFibre4 n)
        ((antiDiag (n := n) S₀ S₁ S₂ S₃ S₄).comp (blockDiag K₀ K₁ K₂ K₃ K₄)).toLinearMap =
      LinearMap.trace ℝ _ (S₂.comp K₂).toLinearMap := by
  rw [antiDiag_comp_blockDiag]
  simp only [ContinuousLinearMap.toLinearMap_add, map_add]
  rw [trace_inj_comp, trace_inj_comp, trace_inj_comp, trace_inj_comp, trace_inj_comp]
  have h0 : ((S₄.comp K₄).comp pr₄).comp inj₀ = 0 := by
    ext1 v
    show S₄ (K₄ (pr₄ (mk v 0 0 0 0))) = 0
    rw [pr₄_mk, map_zero, map_zero]
  have h1 : ((S₃.comp K₃).comp pr₃).comp inj₁ = 0 := by
    ext1 v
    show S₃ (K₃ (pr₃ (mk 0 v 0 0 0))) = 0
    rw [pr₃_mk, map_zero, map_zero]
  have h2 : ((S₂.comp K₂).comp pr₂).comp (inj₂ (n := n)) = S₂.comp K₂ := by
    ext1 v; rfl
  have h3 : ((S₁.comp K₁).comp pr₁).comp inj₃ = 0 := by
    ext1 v
    show S₁ (K₁ (pr₁ (mk 0 0 0 v 0))) = 0
    rw [pr₁_mk, map_zero, map_zero]
  have h4 : ((S₀.comp K₀).comp pr₀).comp inj₄ = 0 := by
    ext1 v
    show S₀ (K₀ (pr₀ (mk 0 0 0 0 v))) = 0
    rw [pr₀_mk, map_zero, map_zero]
  rw [h0, h1, h2, h3, h4]
  simp

end FormFibre4

section Supertrace
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The Whitney form of the signature involution
`τ(a, b, c, e, f) = (−⋆f, ⋆e, ⋆c, −⋆b, −⋆a)` at `x`. -/
def Data.tauFibre (W : Data Euclidean4 M) (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    FormFibre4 W.n →L[ℝ] FormFibre4 W.n :=
  FormFibre4.antiDiag (-W.opCoord (metricHodgeStarZeroForm4 g o) x)
    (-W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
    (W.opCoord (metricHodgeStarTwoForm g o).toLinearMap x)
    (W.opCoord (metricHodgeStarThreeForm g o).toLinearMap x)
    (-W.opCoord (metricHodgeStarFourForm g o) x)

/-- The block-diagonal Whitney kernel `diag(G̃⁰, …, G̃⁴)(x, y)` of per-degree kernels. -/
def Data.blockTransfer (W : Data Euclidean4 M)
    (G₀ : M → M → (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ))
    (G₁ : M → M → (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ))
    (G₂ : M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
    (G₃ : M → M → (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ))
    (G₄ : M → M → (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ)) (x y : M) :
    FormFibre4 W.n →L[ℝ] FormFibre4 W.n :=
  FormFibre4.blockDiag (W.transfer 0 G₀ x y) (W.transfer 1 G₁ x y) (W.transfer 2 G₂ x y)
    (W.transfer 3 G₃ x y) (W.transfer 4 G₄ x y)

/-- **The `τ`-trace of a block-diagonal kernel on the diagonal is the star trace of its degree-two
block:** `tr(τ̃_x ∘ G̃(x, x)) = tr(⋆_x ∘ G²(x, x))`. -/
theorem Data.trace_tauFibre_comp_blockTransfer (W : Data Euclidean4 M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (G₀ : M → M → (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ))
    (G₁ : M → M → (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ))
    (G₂ : M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ))
    (G₃ : M → M → (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ))
    (G₄ : M → M → (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ)) (x : M) :
    LinearMap.trace ℝ (FormFibre4 W.n)
        ((W.tauFibre g o x).comp (W.blockTransfer G₀ G₁ G₂ G₃ G₄ x x)).toLinearMap =
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp (G₂ x x)).toLinearMap := by
  rw [Data.tauFibre, Data.blockTransfer, FormFibre4.trace_antiDiag_comp_blockDiag,
    starTrace_eq_trace_opCoord_transfer g o W G₂ x]

/-- The supertrace for the splitting by an operator `τ`: with `P± = (1 ± τ)/2`,
`tr(G P⁺) − tr(G P⁻) = tr(τ G)`. -/
theorem trace_comp_plus_sub_minus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G τ : E →L[ℝ] E) :
    LinearMap.trace ℝ E (G.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + τ))).toLinearMap -
      LinearMap.trace ℝ E (G.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - τ))).toLinearMap =
      LinearMap.trace ℝ E (τ.comp G).toLinearMap := by
  have h : G.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + τ)) -
      G.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - τ)) = G.comp τ := by
    rw [← ContinuousLinearMap.comp_sub, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ τ, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  rw [← map_sub, ← ContinuousLinearMap.toLinearMap_sub, h]
  exact LinearMap.trace_comp_comm' τ.toLinearMap G.toLinearMap

end Supertrace

end Whitney

end IndexTheory
