import Continuation.SignatureSmoothSubdivision.SmallSimplices

/-! The depth-dependent homotopy on cochains vanishing on small smooth simplices. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

variable {U}

/-! ### Cochains vanishing on small simplices -/

theorem chainEval_eq_zero_of_supported {k m : ℕ} (σ : SmoothSimplex I M k)
    {f : SmoothCochain I M m} (hf : ∀ τ : SmoothSimplex I M m, τ.IsSmall U → f τ = 0)
    {c : AffChain (Fin k → ℝ) m}
    (hc : c ∈ Finsupp.supported ℝ ℝ {w | (σ.affComp w).IsSmall U}) : chainEval σ f c = 0 := by
  have h := map_mem_of_mem_supported (chainEval σ f) (T := ⊥) (fun w hw => by
    rw [chainEval_single, hf _ hw, mul_zero]
    exact Submodule.zero_mem _) hc
  exact (Submodule.mem_bot ℝ).1 h

theorem chainEval_affSdIter_eq_zero {k r : ℕ} {σ : SmoothSimplex I M k} (h : σ.FineSmall U r)
    {f : SmoothCochain I M k} (hf : ∀ τ : SmoothSimplex I M k, τ.IsSmall U → f τ = 0) :
    chainEval σ f (affSdIter _ k r (Finsupp.single (stdVert k) 1)) = 0 :=
  chainEval_eq_zero_of_supported σ hf
    ((Finsupp.mem_supported ℝ _).2 fun _ hw => h.isSmall_of_mem_support (Finset.mem_coe.1 hw))

theorem chainEval_affHt_affSdIter_eq_zero {k i : ℕ} {τ : SmoothSimplex I M k}
    (h : τ.FineSmall U i) {f : SmoothCochain I M (k + 1)}
    (hf : ∀ ρ : SmoothSimplex I M (k + 1), ρ.IsSmall U → f ρ = 0) :
    chainEval τ f (affHt _ k (affSdIter _ k i (Finsupp.single (stdVert k) 1))) = 0 := by
  refine chainEval_eq_zero_of_supported τ hf ?_
  have hS : affSdIter (Fin k → ℝ) k i (Finsupp.single (stdVert k) 1) ∈ Finsupp.supported ℝ ℝ
      {u | (∀ j, u j ∈ stdSimplexAff k) ∧
        ∃ l, ∀ x ∈ convexHull ℝ (Set.range u), τ.extension x ∈ U l} :=
    (Finsupp.mem_supported ℝ _).2 fun u hu => by
      obtain ⟨hv, hd⟩ := baryCoord_mem_meshSet_of_mem_support (Finset.mem_coe.1 hu)
      exact ⟨fun j => mem_stdSimplexAff_of_baryCoord (hv j), h k u hv hd⟩
  refine map_mem_of_mem_supported (affHt _ k) (fun u hu => ?_) hS
  obtain ⟨huΔ, l, hl⟩ := hu
  have hsub : carrierSet (k + 1) (convexHull ℝ (Set.range u)) ⊆
      {w | (τ.affComp w).IsSmall U} := fun w hw =>
    τ.affComp_isSmall_of_hull w
      (fun j => convexHull_min (Set.range_subset_iff.2 huΔ) (stdSimplexAff_convex k) (hw j))
      (fun x hx => hl x (convexHull_min (Set.range_subset_iff.2 hw) (convex_convexHull ℝ _) hx))
  exact Finsupp.supported_mono hsub (affHt_single_mem_carrier k u)

/-! ### The homotopy contracting cochains that vanish on small simplices -/

open Classical in
/-- The subdivision depth of `σ`: the least `r` for which `σ` is `r`-fine. -/
noncomputable def SmoothSimplex.sdDepth (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : ℕ :=
  Nat.find (σ.exists_fineSmall hU hcov)

theorem SmoothSimplex.fineSmall_sdDepth (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : σ.FineSmall U (σ.sdDepth hU hcov) := by
  classical
  exact Nat.find_spec (σ.exists_fineSmall hU hcov)

theorem SmoothSimplex.sdDepth_le (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} {σ : SmoothSimplex I M k} {r : ℕ} (h : σ.FineSmall U r) : σ.sdDepth hU hcov ≤ r := by
  classical
  exact Nat.find_min' (σ.exists_fineSmall hU hcov) h

/-- The homotopy `Ĥ`: `(Ĥ f) σ = f (D_{depth σ} σ)`. -/
def smallHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ) :
    SmoothCochain I M (k + 1) →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smallHt_apply (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1)) (σ : SmoothSimplex I M k) :
    smallHt hU hcov k f σ =
      chainEval σ f (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- `Ĥ f` vanishes on small simplices. -/
theorem smallHt_eq_zero_of_isSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (f : SmoothCochain I M (k + 1)) {σ : SmoothSimplex I M k} (hσ : σ.IsSmall U) :
    smallHt hU hcov k f σ = 0 := by
  rw [smallHt_apply, Nat.le_zero.1 (σ.sdDepth_le hU hcov hσ.fineSmall_zero), affD_zero_right,
    map_zero]

theorem chainEval_affD_face (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {k : ℕ}
    (σ : SmoothSimplex I M (k + 1)) (j : Fin (k + 2)) (f : SmoothCochain I M (k + 1))
    (hf : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → f τ = 0) :
    chainEval σ f (affD _ k (σ.sdDepth hU hcov)
      (Finsupp.single (stdVert (k + 1) ∘ j.succAbove) 1)) = smallHt hU hcov k f (σ.face j) := by
  have hle : (σ.face j).sdDepth hU hcov ≤ σ.sdDepth hU hcov :=
    (σ.face j).sdDepth_le hU hcov ((σ.fineSmall_sdDepth hU hcov).face j)
  rw [← affMap_faceMap_stdVert, ← affMap_affD _ (fun n v => faceMap_affBary j v),
    ← chainEval_face σ j f _ (affD_stdVert_mem k _),
    smallHt_apply, ← sub_eq_zero, ← map_sub, affD_sub k hle, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : (σ.face j).sdDepth hU hcov ≤ i := (Finset.mem_Ico.1 hi).1
  exact chainEval_affHt_affSdIter_eq_zero
    (((σ.face j).fineSmall_sdDepth hU hcov).mono hi') hf

/-- The homotopy identity for cochains vanishing on small simplices: `f = Ĥ δ f + δ Ĥ f`. -/
theorem eq_smallHt_of_vanish (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1))
    (hf : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → f τ = 0) :
    f = smallHt hU hcov (k + 1) (smoothCoboundary (k + 1) f) +
      smoothCoboundary k (smallHt hU hcov k f) := by
  funext σ
  have hV := affBoundary_affD k (σ.sdDepth hU hcov) (Finsupp.single (stdVert (k + 1)) 1)
  have hV' : Finsupp.single (stdVert (k + 1)) (1 : ℝ) =
      affBoundary _ (k + 1) (affD _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1)) +
        affD _ k (σ.sdDepth hU hcov) (affBoundary _ k (Finsupp.single (stdVert (k + 1)) 1)) +
        affSdIter _ (k + 1) (σ.sdDepth hU hcov) (Finsupp.single (stdVert (k + 1)) 1) := by
    rw [hV, sub_add_cancel]
  have h1 : f σ = chainEval σ f (affBoundary _ (k + 1) (affD _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1))) +
        chainEval σ f (affD _ k (σ.sdDepth hU hcov)
          (affBoundary _ k (Finsupp.single (stdVert (k + 1)) 1))) +
        chainEval σ f (affSdIter _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1)) := by
    rw [← map_add, ← map_add, ← hV', chainEval_stdVert]
  rw [h1, chainEval_affSdIter_eq_zero (σ.fineSmall_sdDepth hU hcov) hf, add_zero, Pi.add_apply,
    smallHt_apply, chainEval_coboundary σ f _ (affD_stdVert_mem (k + 1) _), smoothCoboundary_apply,
    affBoundary_single, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, chainEval_affD_face hU hcov σ j f hf]

end IndexTheory.DeRham
