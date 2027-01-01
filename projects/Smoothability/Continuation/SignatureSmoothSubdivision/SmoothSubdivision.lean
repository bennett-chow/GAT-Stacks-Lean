import Continuation.SignatureSmoothSubdivision.AffineHomotopy

/-! Subdivision and its cochain homotopy on the original smooth singular simplices. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The smooth simplex `σ ∘ affVert w` for a vertex list `w` in the model simplex `Δ^k`. (For a
vertex list leaving `Δ^k` a fixed constant simplex is used; all statements below assume the
vertex lists lie in `Δ^k`.) -/
def SmoothSimplex.affComp {k m : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ) :
    SmoothSimplex I M m :=
  if hw : ∀ j, w j ∈ stdSimplexAff k then
    σ.comp (affVert w) (contDiff_affVert w) (mapsTo_affVert hw)
  else σ.comp (fun _ => 0) contDiff_const (fun _ _ => zero_mem_stdSimplexAff k)

theorem SmoothSimplex.affComp_apply {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) (x : stdSimplexAff m) :
    (σ.affComp w).1 x = σ.1 ⟨affVert w x, mapsTo_affVert hw x.2⟩ := by
  rw [SmoothSimplex.affComp, dite_eq_left hw]
  rfl

theorem SmoothSimplex.affComp_face {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 2) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) (i : Fin (m + 2)) :
    (σ.affComp w).face i = σ.affComp (w ∘ i.succAbove) := by
  have hw' : ∀ j, (w ∘ i.succAbove) j ∈ stdSimplexAff k := fun j => hw _
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.face_apply, SmoothSimplex.affComp_apply σ w hw,
    SmoothSimplex.affComp_apply σ (w ∘ i.succAbove) hw']
  exact congrArg σ.1 (Subtype.ext (affVert_faceMap w i x))

theorem SmoothSimplex.face_affComp {k m : ℕ} (σ : SmoothSimplex I M (k + 1))
    (i : Fin (k + 2)) (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) :
    (σ.face i).affComp w = σ.affComp (faceMap i ∘ w) := by
  have hw' : ∀ j, (faceMap i ∘ w) j ∈ stdSimplexAff (k + 1) :=
    fun j => faceMap_mem_stdSimplexAff i (hw j)
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply _ w hw, SmoothSimplex.face_apply,
    SmoothSimplex.affComp_apply σ _ hw']
  refine congrArg σ.1 (Subtype.ext ?_)
  change faceMap i (affVert w x) = affVert (faceMap i ∘ w) x
  rw [faceMap_eq_affVert, affVert_affVert]

theorem SmoothSimplex.affComp_stdVert {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.affComp (stdVert k) = σ := by
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply σ _ (stdVert_mem_stdSimplexAff k)]
  have h : (⟨affVert (stdVert k) x, mapsTo_affVert (stdVert_mem_stdSimplexAff k) x.2⟩ :
      stdSimplexAff k) = x := Subtype.ext (affVert_stdVert (x : Fin k → ℝ))
  rw [h]

theorem SmoothSimplex.affComp_affComp {k m n : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k)
    (u : Fin (n + 1) → Fin m → ℝ) (hu : ∀ j, u j ∈ stdSimplexAff m) :
    (σ.affComp w).affComp u = σ.affComp (affVert w ∘ u) := by
  have hwu : ∀ j, (affVert w ∘ u) j ∈ stdSimplexAff k := fun j => mapsTo_affVert hw (hu j)
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply _ u hu, SmoothSimplex.affComp_apply σ w hw,
    SmoothSimplex.affComp_apply σ _ hwu]
  exact congrArg σ.1 (Subtype.ext (affVert_affVert w u x))

/-- Evaluate a smooth cochain on the affine chain `c` in the model simplex of `σ`, pushed
forward by `σ`. -/
def chainEval {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m) :
    AffChain (Fin k → ℝ) m →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun w => f (σ.affComp w)

theorem chainEval_single {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (w : Fin (m + 1) → Fin k → ℝ) (r : ℝ) :
    chainEval σ f (Finsupp.single w r) = r * f (σ.affComp w) := by
  rw [chainEval, Finsupp.linearCombination_single, smul_eq_mul]

theorem chainEval_add {k m : ℕ} (σ : SmoothSimplex I M k) (f g : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) m) :
    chainEval σ (f + g) c = chainEval σ f c + chainEval σ g c := by
  have h : chainEval σ (f + g) = chainEval σ f + chainEval σ g :=
    affChain_ext fun w => by
      rw [LinearMap.add_apply, chainEval_single, chainEval_single, chainEval_single,
        Pi.add_apply, mul_add]
  exact LinearMap.congr_fun h c

theorem chainEval_smul {k m : ℕ} (σ : SmoothSimplex I M k) (r : ℝ) (f : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) m) :
    chainEval σ (r • f) c = r * chainEval σ f c := by
  have h : chainEval σ (r • f) = r • chainEval σ f :=
    affChain_ext fun w => by
      rw [LinearMap.smul_apply, chainEval_single, chainEval_single, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
  exact LinearMap.congr_fun h c

theorem chainEval_coboundary {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) (m + 1))
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) (stdSimplexAff k))) :
    chainEval σ (smoothCoboundary m f) c = chainEval σ f (affBoundary _ m c) := by
  have h := affChain_eq_of_supported (φ := chainEval σ (smoothCoboundary m f))
    (ψ := chainEval σ f ∘ₗ affBoundary _ m) (fun w hw => by
      rw [LinearMap.comp_apply, chainEval_single, affBoundary_single, map_sum, one_mul,
        smoothCoboundary_apply]
      simp only [map_smul, chainEval_single, SmoothSimplex.affComp_face σ w hw, one_mul,
        smul_eq_mul]) hc
  exact h

theorem chainEval_face {k m : ℕ} (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2))
    (f : SmoothCochain I M m) (c : AffChain (Fin k → ℝ) m)
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m (stdSimplexAff k))) :
    chainEval (σ.face i) f c = chainEval σ f (affMap (faceMap i) m c) := by
  have h := affChain_eq_of_supported (φ := chainEval (σ.face i) f)
    (ψ := chainEval σ f ∘ₗ affMap (faceMap i) m) (fun w hw => by
      rw [LinearMap.comp_apply, chainEval_single, affMap_single, chainEval_single,
        SmoothSimplex.face_affComp σ i w hw]) hc
  exact h

theorem chainEval_affComp {k m n : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ)
    (hw : ∀ j, w j ∈ stdSimplexAff k) (f : SmoothCochain I M n) (c : AffChain (Fin m → ℝ) n)
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet n (stdSimplexAff m))) :
    chainEval (σ.affComp w) f c = chainEval σ f (affMap (affVert w) n c) := by
  have h := affChain_eq_of_supported (φ := chainEval (σ.affComp w) f)
    (ψ := chainEval σ f ∘ₗ affMap (affVert w) n) (fun u hu => by
      rw [LinearMap.comp_apply, chainEval_single, affMap_single, chainEval_single,
        SmoothSimplex.affComp_affComp σ w hw u hu]) hc
  exact h

theorem chainEval_stdVert {k : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M k) :
    chainEval σ f (Finsupp.single (stdVert k) 1) = f σ := by
  rw [chainEval_single, one_mul, SmoothSimplex.affComp_stdVert]

/-! ### Subdivision of smooth cochains and its homotopy -/

/-- The subdivision operator on smooth cochains, dual to barycentric subdivision of smooth
simplices: `(Sd f) σ = f (Sd σ)`. -/
def smoothSd (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affSd _ k (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smoothSd_apply (k : ℕ) (f : SmoothCochain I M k) (σ : SmoothSimplex I M k) :
    smoothSd k f σ = chainEval σ f (affSd _ k (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- In degree zero subdivision is the identity. -/
theorem smoothSd_zero (f : SmoothCochain I M 0) : smoothSd 0 f = f := by
  funext σ
  rw [smoothSd_apply, affSd_zero, chainEval_stdVert]

/-- Subdivision commutes with the coboundary. -/
theorem smoothCoboundary_smoothSd (k : ℕ) (f : SmoothCochain I M k) :
    smoothCoboundary k (smoothSd k f) = smoothSd (k + 1) (smoothCoboundary k f) := by
  funext τ
  rw [smoothCoboundary_apply, smoothSd_apply, chainEval_coboundary τ f _ (affSd_stdVert_mem _),
    affBoundary_affSd, affBoundary_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothSd_apply, chainEval_face τ i f _ (affSd_stdVert_mem k),
    affMap_affSd _ (fun n v => faceMap_affBary i v), affMap_faceMap_stdVert, map_smul, map_smul,
    smul_eq_mul]

/-- The subdivision homotopy on smooth cochains, `(H f) σ = f (T σ)`. -/
def smoothHt (k : ℕ) : SmoothCochain I M (k + 1) →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affHt _ k (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smoothHt_apply (k : ℕ) (f : SmoothCochain I M (k + 1)) (σ : SmoothSimplex I M k) :
    smoothHt k f σ = chainEval σ f (affHt _ k (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- In degree zero: `H (δ f) = f - Sd f` (both sides vanish). -/
theorem smoothHt_smoothCoboundary_zero (f : SmoothCochain I M 0) :
    smoothHt 0 (smoothCoboundary 0 f) = f - smoothSd 0 f := by
  rw [smoothSd_zero, sub_self]
  funext σ
  rw [smoothHt_apply, affHt_zero, map_zero]
  rfl

/-- The cochain homotopy identity `δ H + H δ = 1 - Sd` in positive degree. -/
theorem smoothCoboundary_smoothHt_add (k : ℕ) (f : SmoothCochain I M (k + 1)) :
    smoothCoboundary k (smoothHt k f) + smoothHt (k + 1) (smoothCoboundary (k + 1) f) =
      f - smoothSd (k + 1) f := by
  funext σ
  rw [Pi.add_apply, Pi.sub_apply, smoothHt_apply,
    chainEval_coboundary σ f _ (affHt_stdVert_mem (k + 1)), affBoundary_affHt,
    map_sub, map_sub, chainEval_stdVert, ← smoothSd_apply,
    smoothCoboundary_apply, affBoundary_single, map_sum, map_sum]
  have h : ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * smoothHt k f (σ.face i) =
      ∑ i : Fin (k + 2), chainEval σ f (affHt _ k
        ((-1 : ℝ) ^ (i : ℕ) • Finsupp.single (stdVert (k + 1) ∘ i.succAbove) 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothHt_apply, chainEval_face σ i f _ (affHt_stdVert_mem k),
      affMap_affHt _ (fun n v => faceMap_affBary i v), affMap_faceMap_stdVert, map_smul,
      map_smul, smul_eq_mul]
  rw [h]
  ring

end Smooth

end IndexTheory.DeRham
