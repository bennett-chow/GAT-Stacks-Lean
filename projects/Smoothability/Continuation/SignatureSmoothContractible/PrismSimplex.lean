import Continuation.SignatureSmoothContractible.PrismCoordinates
import Continuation.SignatureSmoothNaturality.SimplexMap

/-! The prism simplices use the given extension on its open inverse-image domain. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem contMDiff_slice {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) (s : ℝ) :
    ContMDiff I I' ∞ (fun x => F (s, x)) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

/-- The `i`-th simplex of the prism over `σ`, pushed forward along the homotopy `F`:
`F ∘ (id × σ) ∘ ρᵢ`, where `ρᵢ` is the affine simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]` of
`[0, 1] × Δ^n` (`vⱼ = (0, vertex j)`, `wⱼ = (1, vertex j)`). Its smooth extension is
`F ∘ (id × σ') ∘ ρᵢ` on the preimage under `ρᵢ` of the domain of the extension `σ'` of `σ`. -/
def prismSimplex {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) {n : ℕ}
    (σ : SmoothSimplex I M n) (i : Fin (n + 1)) : SmoothSimplex I' N (n + 1) :=
  ⟨fun x => F (prismTime i x, σ.1 ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩),
    fun x => F (prismTime i x, σ.extension (prismSpace i x)),
    prismSpace i ⁻¹' σ.extensionDomain,
    σ.isOpen_extensionDomain.preimage (contDiff_prismSpace i).continuous,
    fun _ hx => σ.stdSimplexAff_subset_extensionDomain (prismSpace_mem_stdSimplexAff i hx),
    hF.comp_contMDiffOn ((contDiff_prismTime i).contMDiff.contMDiffOn.prodMk
      (σ.contMDiffOn_extension.comp (contDiff_prismSpace i).contMDiff.contMDiffOn
        fun _ hx => hx)),
    fun x => congrArg (fun z => F (prismTime i x, z))
      (σ.extension_apply ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩)⟩

theorem prismSimplex_apply {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) {n : ℕ}
    (σ : SmoothSimplex I M n) (i : Fin (n + 1)) (x : stdSimplexAff (n + 1)) :
    (prismSimplex hF σ i).1 x =
      F (prismTime i x, σ.1 ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩) :=
  rfl

private theorem homotopy_value_congr {X : Type*} (F : ℝ × M → X) {k : ℕ} (σ : SmoothSimplex I M k)
    {a b : ℝ} {x z : Fin k → ℝ} (hx : x ∈ stdSimplexAff k) (hz : z ∈ stdSimplexAff k)
    (hab : a = b) (hxz : x = z) : F (a, σ.1 ⟨x, hx⟩) = F (b, σ.1 ⟨z, hz⟩) := by
  subst hab
  subst hxz
  rfl

variable {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)

theorem prismSimplex_face_low {m : ℕ} (σ : SmoothSimplex I M (m + 1)) {j : Fin (m + 1)}
    {q : Fin (m + 2)} (h : q ≤ j.castSucc) :
    (prismSimplex hF σ j.succ).face q.castSucc = prismSimplex hF (σ.face q) j :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_low h y.1) (prismSpace_faceMap_low h y.1)

theorem prismSimplex_face_high {m : ℕ} (σ : SmoothSimplex I M (m + 1)) {j : Fin (m + 1)}
    {q : Fin (m + 2)} (h : j.castSucc < q) :
    (prismSimplex hF σ j.castSucc).face q.succ = prismSimplex hF (σ.face q) j :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_high h y.1) (prismSpace_faceMap_high h y.1)

theorem prismSimplex_face_diag {n : ℕ} (σ : SmoothSimplex I M n) (j : Fin n) :
    (prismSimplex hF σ j.castSucc).face j.castSucc.succ =
      (prismSimplex hF σ j.succ).face j.succ.castSucc :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_diag j y.1) (prismSpace_faceMap_diag j y.1)

theorem prismSimplex_face_zero {n : ℕ} (σ : SmoothSimplex I M n) :
    (prismSimplex hF σ 0).face 0 = σ.pushforward (fun x => F (1, x)) (contMDiff_slice hF 1) :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ y.2
    (prismTime_zero_faceMap_zero y.1) (prismSpace_zero_faceMap_zero y.1)

theorem prismSimplex_face_last {n : ℕ} (σ : SmoothSimplex I M n) :
    (prismSimplex hF σ (Fin.last n)).face (Fin.last (n + 1)) =
      σ.pushforward (fun x => F (0, x)) (contMDiff_slice hF 0) :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ y.2
    (prismTime_last_faceMap_last y.1) (prismSpace_last_faceMap_last y.1)

end IndexTheory.DeRham
